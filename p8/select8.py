"""Phase 8: the adapter as a RANKER of prover-derived lemmas (D12.1: a distribution q over candidate actions).

Why (2026-11-17 00:45): on the 32 hard laws of the benchmark `known`, only about 4 % of the adapter's SAMPLES are
equations the prover confirms.  A prover run, on the other hand, prints every rewrite rule it derives, and each of
them is a consequence of the law by construction.  So the candidates come from the prover and the adapter only has to
order them; T12.3 then applies to a finite candidate pool: the rank of the first useful lemma is at most 1 / max q.

One round, for every unsolved law L with selected lemmas S (all derived by Twee from L and earlier selections):
  1. Twee runs --t seconds on L + S (conjecture x = y) and reports the rules it derived; a proof ends the law;
  2. the pool = derived rules not yet selected (size <= --max-size);
  3. a selector orders the pool and the best --m rules join S:
       adapter  log q(rule | prompt(L, last selected lemmas)), the sum of token log-probabilities under the adapter
                with the equation alphabet as the only allowed tokens (the distribution the adapter samples from)
       first    Twee's own derivation order          small   smallest equations first
       random   a seeded shuffle                     none    no selection (S stays empty: Twee alone, restarted)
Equal budget for all arms: rounds * t seconds of Twee per law.  `first`, `small`, `random` are the symbolic controls;
the untrained model (--adapter none) is the base-model control.
  python -m p8.select8 run --set known --ids-file runs8/fast/known/hard_ids.txt --name sel_r0 --selector adapter \
         --adapter artifacts/phase8/step-4B-r0 --rounds 4 --t 5 --m 12
  python -m p8.select8 table --set known
Outputs: runs8/select/<set>/<name>/ (prov.json, round files with pools and picks BEFORE the next prover call, states).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import sys
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law, size
from p8 import arm8b as A
from p8 import common as K
from p8 import prov8
from p8 import steps8 as S
from p8 import tptp as T

OUT = K.LAB / "runs8" / "select"


def score_pool(m, cols, prompt: str, targets: list, micro: int = 48) -> list:
    """log q(target | prompt) for each target text (sum over its tokens, allowed columns only)."""
    import torch
    pe = m.encode(prompt)
    rows = [(pe, m.encode(" " + t + "\n")) for t in targets]
    order = sorted(range(len(rows)), key=lambda j: len(rows[j][1]))
    out = [0.0] * len(rows)
    with torch.no_grad():
        for s0 in range(0, len(order), micro):
            part = [rows[j] for j in order[s0:s0 + micro]]
            L = max(len(a) + len(b) for a, b in part)
            ids = torch.full((len(part), L), m.pad, dtype=torch.long, device="cuda")
            lab = torch.full((len(part), L), -100, dtype=torch.long, device="cuda")
            att = torch.zeros((len(part), L), dtype=torch.bool, device="cuda")
            for i, (a, b) in enumerate(part):
                x = a + b
                ids[i, :len(x)] = torch.tensor(x, device="cuda")
                lab[i, len(a):len(x)] = torch.tensor(b, device="cuda")
                att[i, :len(x)] = True
            pos = torch.arange(L, device="cuda")[None].expand(len(part), L)
            causal = torch.ones(L, L, dtype=torch.bool, device="cuda").tril()
            mask = (causal[None] & att[:, None, :]) | torch.eye(L, dtype=torch.bool, device="cuda")[None]
            h = m.hidden(ids, pos, mask[:, None])[:, :-1]
            tgt = lab[:, 1:]
            sel = tgt != -100
            lg = m.logits(h[sel]).float()[:, cols]
            lp = torch.log_softmax(lg, -1)
            col_of = torch.full((m.lm.shape[0],), -1, dtype=torch.long, device="cuda")
            col_of[cols] = torch.arange(len(cols), device="cuda")
            tc = col_of[tgt[sel]]
            tok_lp = torch.where(tc >= 0, lp.gather(1, tc.clamp(min=0)[:, None]).squeeze(1), torch.full_like(lp[:, 0], -50.0))
            row = sel.nonzero()[:, 0]
            tot = torch.zeros(len(part), device="cuda").index_add_(0, row, tok_lp)
            for i, j in enumerate(order[s0:s0 + micro]):
                out[j] = float(tot[i])
    return out


def cmd_run(a):
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    assert a.set == "known" or a.set.startswith(("dev", "bench", "hard", "open", "x")), a.set
    laws_all = A.load_set(a.set)
    ids = [i for i in Path(K.LAB / a.ids_file).read_text().strip().split(",") if i in laws_all] if a.ids_file else list(laws_all)
    if a.limit:
        ids = ids[:a.limit]
    d = OUT / a.set / a.name
    (d / "legs").mkdir(parents=True, exist_ok=True)
    sf = d / "states.json"
    states = json.loads(sf.read_text()) if sf.exists() else \
        {i: {"law": laws_all[i], "sel": [], "solved": None, "rounds": 0, "secs": 0.0} for i in ids}
    if not (d / "prov.json").exists():
        (d / "prov.json").write_text(json.dumps({
            "name": a.name, "set": a.set, "laws": len(states), "selector": a.selector, "model": a.model, "adapter": a.adapter,
            "adapter_sha256": K.sha_file(K.LAB / a.adapter / "lora.pt") if a.selector == "adapter" and a.adapter not in (None, "none") else None,
            "rounds": a.rounds, "t": a.t, "m": a.m, "max_size": a.max_size, "pool_cap": a.pool_cap, "norm": a.norm,
            "prompt": S.PROMPT_ID, "seed": a.seed, "started": K.now(), "code_sha256": K.sha_file(Path(__file__))}, indent=1))
    m = cols = None
    if a.selector == "adapter":
        from src import qwen5
        K.high_priority()
        m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter not in (None, "none") else None)
        allow, _ = qwen5.token_tables(m, S.ALPHABET)
        import torch
        cols = torch.nonzero(allow == 0.0).squeeze(1)
    done = max((s["rounds"] for s in states.values()), default=0)
    for rnd in range(done, a.rounds):
        t0 = time.time()
        live = [i for i, s in states.items() if s["solved"] is None]
        if not live:
            break
        jobs, key = [], {}
        for i in live:
            st = states[i]
            job = prov8.twee_job("", parse_law(st["law"]), [parse_law(w) for w in st["sel"]], None, timeout=a.t)
            job["rules"] = a.pool_cap
            job["id"] = f"{i}|r{rnd}|{hashlib.sha256(job['tptp'].encode()).hexdigest()[:10]}"
            jobs.append(job)
            key[job["id"]] = i
        rs = T.run_batch(jobs, d / "legs" / f"r{rnd}.jsonl", a.workers, K.log)
        n_sol, pools, picks = 0, {}, {}
        for jid, i in key.items():
            st, r = states[i], rs.get(jid, {})
            st["secs"] = round(st["secs"] + r.get("secs", a.t), 2)
            st["rounds"] = rnd + 1
            if r.get("status") == "Theorem":
                st["solved"], st["proof"], st["proof_secs"], st["n_sel"] = rnd, r.get("proof", ""), r.get("secs"), len(st["sel"])
                n_sol += 1
                continue
            have = {A.eq_key(parse_law(w)) for w in st["sel"]} | {A.eq_key(parse_law(st["law"]))}
            pool = []
            for e in prov8.twee_rules(r):
                if size(e[0]) + size(e[1]) <= a.max_size and A.eq_key(e) not in have:
                    have.add(A.eq_key(e))
                    pool.append(show_law(e))
            pools[i] = pool
        if a.selector != "none":
            for i, pool in pools.items():
                st = states[i]
                if not pool:
                    picks[i] = []
                    continue
                if a.selector == "first":
                    order = list(range(len(pool)))
                elif a.selector == "small":
                    order = sorted(range(len(pool)), key=lambda j: (len(pool[j]), j))
                elif a.selector == "random":
                    order = list(range(len(pool)))
                    random.Random(f"{a.seed}|{rnd}|{i}").shuffle(order)
                else:
                    sc = score_pool(m, cols, S.prompt(st["law"], st["sel"]), pool)
                    if a.norm == "mean":
                        sc = [s / max(1, len(m.encode(" " + w + "\n"))) for s, w in zip(sc, pool)]
                    order = sorted(range(len(pool)), key=lambda j: -sc[j])
                picks[i] = [pool[j] for j in order[:a.m]]
        # the pools and the picks are on disk before the next prover call uses them (A5)
        (d / f"round_r{rnd}.json").write_text(json.dumps({"round": rnd, "written": K.now(), "pool_sizes": {i: len(p) for i, p in pools.items()},
                                                          "picks": picks}))
        for i, p in picks.items():
            states[i]["sel"] += p
        tmp = sf.with_name("states.json.tmp")
        tmp.write_text(json.dumps(states))
        tmp.replace(sf)
        rec = {"round": rnd, "live": len(live), "solved_now": n_sol, "solved_total": sum(1 for s in states.values() if s["solved"] is not None),
               "mean_pool": round(sum(len(p) for p in pools.values()) / max(1, len(pools)), 1), "secs": round(time.time() - t0, 1),
               "time": K.now()}
        with (d / "log.jsonl").open("a") as fh:
            fh.write(json.dumps(rec) + "\n")
        K.log(json.dumps(rec))
        if not K.on_ac():
            K.log("on battery: stop (resumable)")
            return 2
    return 0


def cmd_table(a):
    print(f"{'run':<18}{'selector':<10}{'laws':>5}{'rounds':>7}{'t':>5}{'m':>4}{'solved':>7}  solved ids")
    for sf in sorted((OUT / a.set).glob("*/states.json"), key=lambda p: p.stat().st_mtime):
        st = json.loads(sf.read_text())
        pv = json.loads((sf.parent / "prov.json").read_text())
        sol = sorted(i for i, s in st.items() if s["solved"] is not None)
        print(f"{sf.parent.name:<18}{pv['selector']:<10}{len(st):>5}{max((s['rounds'] for s in st.values()), default=0):>7}"
              f"{pv['t']:>5}{pv['m']:>4}{len(sol):>7}  {','.join(sol)}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--set", default="known")
    ap.add_argument("--ids-file", dest="ids_file", default="")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--name", default="sel")
    ap.add_argument("--selector", default="adapter", choices=["adapter", "first", "small", "random", "none"])
    ap.add_argument("--model", default="Qwen3-4B")
    ap.add_argument("--adapter", default="artifacts/phase8/step-4B-r0")
    ap.add_argument("--rounds", type=int, default=4)
    ap.add_argument("--t", type=float, default=5)
    ap.add_argument("--m", type=int, default=12)
    ap.add_argument("--max-size", dest="max_size", type=int, default=60)
    ap.add_argument("--pool-cap", dest="pool_cap", type=int, default=600)
    ap.add_argument("--norm", default="sum", choices=["sum", "mean"])
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--workers", type=int, default=10)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
