"""Phase 8: test-time expert iteration of the lemma adapter on a batch of laws, with a deterministic prover budget.

Paper anchors: D12.1 (the adapter q proposes; it learns only from certified artifacts, here equations that Twee
PROVED from the law), T12.3 (mass => effort: what counts is the adapter's mass on useful lemmas), D12.8 (objective).
Literature: test-time training with an entropic, max-seeking objective (Yuksekgonul et al. 2026, arXiv 2601.16175),
expert iteration (Polu et al. 2022, arXiv 2202.01344), utility-labelled lemmas (Rawson et al., arXiv 2303.05854);
research/PHASE8_LIT_METHODS.md R2, R4, R5, R6.

One round, for every unsolved law of the batch:
  1. prompts: the frozen p8step-v1 prompt with several choices of 'Derived:' lines (none; the latest proved lemmas;
     random proved lemmas; the deepest proved lemmas), so that the samples cover different continuations;
  2. the adapter samples k candidates (GPU); they are written to disk before any prover call (A5);
  3. Vampire decides each new candidate from the law alone within --v-secs; the reward of a proved candidate grows
     with the length of its refutation (R_SHALLOW for a few steps, 1 from DEEP_STEPS core steps on);
  4. Twee tries x = y from the law and the proved lemmas within --collapse-cps critical pairs;
  5. (--ttt) the adapter is updated on the round's NEW proved lemmas, prompt -> lemma, sampled with probability
     proportional to exp(beta * reward) (entropic weights), mixed half and half with replay rows of the base training
     set (against forgetting and loss of diversity).  Unproved samples are never trained on (A3, I7).
Controls with the same code: --no-ttt (the same adapter, never updated) and --adapter none (the untrained model).
  python -m p8.loop8 run --set known --name ttt0 --adapter artifacts/phase8/step-4B-r0 --rounds 8 --ttt
  python -m p8.loop8 table --set known
Outputs: runs8/loop/<set>/<name>/ (prov.json, texts_r<k>.json, legs, states.json, log.jsonl, adapter_r<k>.pt).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import sys
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law, size
from p8 import arm8b as A
from p8 import chain as CH
from p8 import common as K
from p8 import prov8
from p8 import steps8 as S
from p8 import tptp as T

OUT = K.LAB / "runs8" / "loop"
R_SHALLOW = 0.2
DEEP_STEPS = 16                # refutation core steps from which a proved lemma counts as deep (reward 1)
SAFETY = 90


def _job(jid, law, cuts, goal, cps, wall=SAFETY):
    return prov8.twee_job(jid, law, cuts, goal, timeout=wall, args=("--tstp", "--no-colour", "--max-cps", str(cps)))


def _h(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()[:10]


def select_ids(a, laws: dict) -> list:
    if a.ids:
        return [i for i in a.ids.split(",") if i in laws]
    ids = list(laws)
    if a.min_class is not None:                         # laws that Twee alone does not prove below this grid level
        bs = json.loads((K.LAB / "runs8" / "fast" / a.set / "base.json").read_text())
        ids = [i for i in ids if i in bs and (bs[i]["class"] is None or bs[i]["class"] >= a.min_class)]
    return ids[:a.limit] if a.limit else ids


def prompts_for(st: dict, rng) -> list:
    """up to four prompts of one law (texts); the first is always the bare one."""
    kn = st["known"]
    out = [S.prompt(st["law"], [])]
    if kn:
        out.append(S.prompt(st["law"], kn[-3:]))
        out.append(S.prompt(st["law"], rng.sample(kn, min(3, len(kn)))))
        deep = [w for w in kn if st["reward"].get(w, 0) >= 1.0]
        out.append(S.prompt(st["law"], (deep or kn)[-3:]))
    seen, uniq = set(), []
    for p in out:
        if p not in seen:
            seen.add(p)
            uniq.append(p)
    return uniq


def load_model(a):
    import torch
    from src.qwen5 import Qwen3
    K.high_priority()
    m = Qwen3(a.model, torch.bfloat16)
    m.add_lora(a.r, 2 * a.r, 0.05)
    if a.adapter and a.adapter != "none":
        st = torch.load(K.LAB / a.adapter / "lora.pt", map_location="cuda")
        st.pop("__meta__", None)
        for i, L in enumerate(m.layers):
            for j, mod in enumerate((L.q, L.k, L.v, L.o, L.gate, L.up, L.down)):
                mod.A.data.copy_(st[f"{i}.{j}.A"].float())
                mod.B.data.copy_(st[f"{i}.{j}.B"].float())
    return m


def cmd_run(a):
    import torch
    from src import qwen5
    from p8 import lora8b
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    assert a.set == "known" or a.set.startswith(("dev", "bench", "hard", "open", "x")), a.set
    laws_all = A.load_set(a.set)
    ids = select_ids(a, laws_all)
    d = OUT / a.set / a.name
    (d / "legs").mkdir(parents=True, exist_ok=True)
    sf = d / "states.json"
    if sf.exists():
        states = json.loads(sf.read_text())
    else:
        states = {i: {"law": laws_all[i], "known": [], "reward": {}, "tried": [], "solved": None, "rounds": 0} for i in ids}
    prov = {"name": a.name, "set": a.set, "laws": len(states), "model": a.model, "adapter": a.adapter,
            "adapter_sha256": K.sha_file(K.LAB / a.adapter / "lora.pt") if a.adapter and a.adapter != "none" else None,
            "ttt": a.ttt, "k": a.k, "T": a.T, "top_p": a.top_p, "max_new": a.max_new, "seed": a.seed, "prompt": S.PROMPT_ID,
            "v_secs": a.v_secs, "deep_steps": DEEP_STEPS, "collapse_cps": a.collapse_cps, "steps": a.steps, "lr": a.lr,
            "beta": a.beta, "replay": a.replay, "max_axioms": a.max_axioms, "collapse_secs": a.collapse_secs,
            "lr_b_mult": a.lr_b_mult, "weighting": a.weighting, "gt_neg": a.gt_neg, "gt_cap": a.gt_cap,
            "min_depth": a.min_depth, "started": K.now(),
            "code_sha256": K.sha_file(Path(__file__))}
    if not (d / "prov.json").exists():
        (d / "prov.json").write_text(json.dumps(prov, indent=1))
    m = load_model(a)
    params = [p for p in m.parameters() if p.requires_grad]
    # LoRA+ (Hayou et al., arXiv 2402.12354): a larger learning rate for the B factors than for the A factors
    pa = [mod.A for mod in m.lora_modules()]
    pb = [mod.B for mod in m.lora_modules()]
    opt = torch.optim.AdamW([{"params": pa, "lr": a.lr}, {"params": pb, "lr": a.lr * a.lr_b_mult}], weight_decay=0.0)
    replay = json.loads((K.LAB / "runs8" / "data" / "step_rows.json").read_text()) if a.ttt and a.replay > 0 else []
    rng = random.Random(a.seed)
    done = max((s["rounds"] for s in states.values()), default=0)
    for rnd in range(done, a.rounds):
        t0 = time.time()
        live = [i for i, s in states.items() if s["solved"] is None]
        if not live:
            break
        # 1-2. prompts and samples
        plist, owner = [], []
        for i in live:
            ps = prompts_for(states[i], random.Random(f"{a.seed}|{rnd}|{i}"))
            for p in ps:
                plist.append(p)
                owner.append((i, max(1, a.k // len(ps))))
        m.eval()
        texts = {i: [] for i in live}
        per_prompt = []
        tg = time.time()
        groups = {}
        for idx, (i, n) in enumerate(owner):
            groups.setdefault(n, []).append(idx)
        outs_all = [None] * len(plist)
        for n, idxs in groups.items():
            for c0 in range(0, len(idxs), a.chunk):
                part = idxs[c0:c0 + a.chunk]
                outs = qwen5.generate(m, [plist[j] for j in part], n, T=a.T, top_p=a.top_p, max_new=a.max_new,
                                      seed=A.gen_seed(a.seed, rnd, c0 // a.chunk) + 7 * n, alphabet=S.ALPHABET,
                                      budget=a.tok_budget)
                for j, o in zip(part, outs):
                    outs_all[j] = [x.strip().split("\n")[0] for x in o]
        for idx, (i, n) in enumerate(owner):
            per_prompt.append({"law": i, "prompt": plist[idx], "texts": outs_all[idx]})
            texts[i] += [(idx, t) for t in outs_all[idx]]
        gen_secs = time.time() - tg
        (d / f"texts_r{rnd}.json").write_text(json.dumps({"round": rnd, "written": K.now(), "gen_secs": round(gen_secs, 1),
                                                           "samples": per_prompt}))          # before any prover call
        # 3. Twee decides the new candidates (deterministic budgets)
        jobs, key = [], {}
        n_samples = n_valid = 0
        hits = {i: [] for i in live}          # every sample of this round that is a certified lemma: (text, prompt index)
        first = {}                            # (law, eq key) -> text of a candidate first sampled in this round
        again = {i: [] for i in live}         # later samples of such a candidate: (eq key, prompt index)
        for i in live:
            st = states[i]
            st["n_samples"] = st.get("n_samples", 0) + len(texts[i])
            tried = set(st["tried"])
            known = {A.eq_key(parse_law(w)): w for w in st["known"]}
            lawk = A.eq_key(parse_law(st["law"]))
            for idx, t in texts[i]:
                n_samples += 1
                e = CH.norm_eq(t)
                if e is None or size(e[0]) + size(e[1]) > a.max_size:
                    continue
                n_valid += 1
                k = A.eq_key(e)
                if k in known:
                    hits[i].append((known[k], idx))
                    continue
                if (i, k) in first:
                    again[i].append((k, idx))
                    continue
                if k in tried or k == lawk:
                    continue
                tried.add(k)
                w = show_law(e)
                first[(i, k)] = w
                jid = f"{i}|v|{_h(w)}"
                jobs.append({"id": jid, "tptp": T.problem(parse_law(st["law"]), (), e), "args": T.CLEAN["D10"],
                             "timeout": a.v_secs})
                key[jid] = (i, w, idx)
            st["tried"] = sorted(tried)
        # (a Twee run of 300 critical pairs costs about 10 s per candidate on the hard laws, so the candidates are
        # decided by Vampire D10 within v_secs; the reward grows with the length of the refutation, a deterministic
        # measure of how far the lemma is from the law: 1 from DEEP_STEPS core steps on)
        rs = T.run_batch(jobs, d / "legs" / f"r{rnd}_v.jsonl", a.workers, K.log) if jobs else {}
        newl = {i: [] for i in live}                                   # (lemma text, reward, prompt index)
        res = {}
        n_new = n_deep = 0
        for jid, (i, w, idx) in key.items():
            r = rs.get(jid, {})
            res[(i, w)] = r.get("status") == "Theorem"
            if not res[(i, w)]:
                continue
            try:
                depth = len(T.refutation_core(T.proof_steps(r.get("proof", ""))))
            except Exception:
                depth = 1
            rew = round(max(R_SHALLOW, min(1.0, depth / DEEP_STEPS)), 3)
            st = states[i]
            if w not in st["reward"]:
                st["known"].append(w)
                st["reward"][w] = rew
                st.setdefault("depth", {})[w] = depth
                newl[i].append((w, rew, idx))
                hits[i].append((w, idx))
                n_new += 1
                n_deep += rew >= 1.0
        # sample counts of the certified lemmas (E4: Good-Turing needs how often each certified lemma was drawn)
        gt_f1 = gt_n = 0
        for i in live:
            st = states[i]
            for k, idx in again[i]:
                w = first.get((i, k))
                if w in st["reward"]:
                    hits[i].append((w, idx))
            cnt = st.setdefault("count", {})
            for w, _ in hits[i]:
                cnt[w] = cnt.get(w, 0) + 1
            gt_f1 += sum(1 for c in cnt.values() if c == 1)
            gt_n += st["n_samples"]
        # 4. x = y from the law and the proved lemmas (the deepest and smallest first, at most max_axioms)
        jobs, key = [], {}
        for i in live:
            st = states[i]
            if not st["known"]:
                continue
            ax = sorted(st["known"], key=lambda w: (-st["reward"][w], len(w)))[:a.max_axioms]
            job = _job("", parse_law(st["law"]), [parse_law(w) for w in ax], None, a.collapse_cps, a.collapse_secs)
            job["id"] = f"{i}|c|{_h(job['tptp'])}"
            if job["id"] in st.get("c_failed", []):
                continue
            jobs.append(job)
            key[job["id"]] = i
        rc = T.run_batch(jobs, d / "legs" / f"r{rnd}_c.jsonl", a.workers, K.log) if jobs else {}
        n_sol = 0
        for jid, i in key.items():
            st = states[i]
            if rc.get(jid, {}).get("status") == "Theorem":
                st["solved"] = rnd
                st["proof"] = rc[jid].get("proof", "")
                st["proof_secs"] = rc[jid].get("secs")
                n_sol += 1
            else:
                st.setdefault("c_failed", []).append(jid)
        for i in live:
            states[i]["rounds"] = rnd + 1
        # 5. test-time update on the new proved lemmas (entropic weights), half replay
        loss_v, n_rows = None, 0
        n_neg = 0
        if a.ttt:
            # which certified samples are trained on, and with which sign (research/PHASE8_LORA_MATH.md, E1 and E4):
            #   new   every lemma certified for the first time in this round, once, weight exp(beta * reward)
            #   mass  every sample of this round that is a certified lemma, with its multiplicity: the Monte-Carlo
            #         estimate of grad q(U), the exact gradient of the certified mass (E1)
            #   gt    Good-Turing gradient of the UNSEEN certified mass (E4): up on certified lemmas drawn exactly once
            #         so far, down (coefficient --gt-neg) on those drawn exactly twice so far, nothing on the rest
            rows, wts, neg = [], [], []
            for i in live:
                st = states[i]
                dep = st.get("depth", {})
                ok = lambda w: dep.get(w, 0) >= a.min_depth          # the target set: certified AND deep enough
                if a.weighting == "new":
                    for w, rew, idx in newl[i]:
                        if ok(w):
                            rows.append({"prompt": plist[idx], "target": w})
                            wts.append(math.exp(a.beta * rew))
                elif a.weighting == "mass":
                    for w, idx in hits[i]:
                        if ok(w):
                            rows.append({"prompt": plist[idx], "target": w})
                            wts.append(1.0)
                else:
                    seen = set()
                    for w, idx in hits[i]:
                        if w in seen or not ok(w):
                            continue
                        seen.add(w)
                        c = st["count"].get(w, 0)
                        if c == 1:
                            rows.append({"prompt": plist[idx], "target": w})
                            wts.append(1.0)
                        elif c == 2:
                            neg.append({"prompt": plist[idx], "target": w})
            n_rows, n_neg = len(rows), len(neg)
            if rows:
                m.train()
                enc = lora8b.encode_rows(m, rows)
                enc_neg = lora8b.encode_rows(m, neg) if neg else []
                enc_rep = lora8b.encode_rows(m, rng.sample(replay, min(len(replay), 2000))) if replay else []
                tot = 0.0
                for step in range(a.steps):
                    n_t = max(1, int(round(a.batch * (1 - a.replay)))) if enc_rep else a.batch
                    batch = rng.choices(enc, weights=wts, k=n_t) + (rng.sample(enc_rep, a.batch - n_t) if enc_rep else [])
                    batch.sort(key=lambda ab: len(ab[0]) + len(ab[1]))
                    n_tok = sum(len(b) for _, b in batch)
                    lv = 0.0
                    for s0 in range(0, len(batch), a.micro):
                        loss = lora8b.batch_loss(m, batch[s0:s0 + a.micro], n_tok)
                        loss.backward()
                        lv += float(loss.detach())
                    if enc_neg and a.gt_neg > 0:
                        nb = rng.sample(enc_neg, min(len(enc_neg), a.micro))
                        ln = lora8b.batch_loss(m, nb, sum(len(b) for _, b in nb))       # mean nats per token
                        if float(ln.detach()) < a.gt_cap:                               # do not unlearn without bound
                            (-a.gt_neg * ln).backward()
                    if not math.isfinite(lv):
                        opt.zero_grad(set_to_none=True)
                        K.log("non-finite loss in the test-time update: step skipped")
                        continue
                    torch.nn.utils.clip_grad_norm_(params, 1.0)
                    opt.step()
                    opt.zero_grad(set_to_none=True)
                    tot += lv
                loss_v = round(tot / max(1, a.steps), 4)
        rec = {"round": rnd, "live": len(live), "samples": n_samples, "parsable": n_valid, "checked": len(res),
               "new_lemmas": n_new, "new_deep": n_deep, "laws_with_new": sum(1 for i in live if newl[i]),
               "solved_now": n_sol, "solved_total": sum(1 for s in states.values() if s["solved"] is not None),
               "ttt_rows": n_rows, "ttt_neg_rows": n_neg, "ttt_loss": loss_v,
               "certified_hits": sum(len(h) for h in hits.values()),
               "gt_f1": gt_f1, "gt_unseen_mass": round(gt_f1 / max(1, gt_n), 5),
               "gen_secs": round(gen_secs, 1), "secs": round(time.time() - t0, 1), "time": K.now()}
        with (d / "log.jsonl").open("a") as fh:
            fh.write(json.dumps(rec) + "\n")
        tmp = sf.with_name("states.json.tmp")
        tmp.write_text(json.dumps(states))
        tmp.replace(sf)
        K.log(json.dumps(rec))
        if not K.on_ac():
            K.log("on battery: stop (resumable)")
            return 2
    if a.ttt:
        st = m.lora_state()
        st["__meta__"] = {"r": a.r, "alpha": 2 * a.r, "model": a.model}
        torch.save(st, d / "lora_ttt.pt")
    return 0


def cmd_table(a):
    base = K.LAB / "runs8" / "fast" / a.set / "base.json"
    bs = json.loads(base.read_text()) if base.exists() else {}
    print(f"{'run':<16}{'laws':>5}{'rounds':>7}{'samples':>9}{'lemmas':>8}{'deep':>6}{'solved':>7}  solved ids by base class")
    for sf in sorted((OUT / a.set).glob("*/states.json"), key=lambda p: p.stat().st_mtime):
        st = json.loads(sf.read_text())
        logs = [json.loads(l) for l in (sf.parent / "log.jsonl").read_text().splitlines()] if (sf.parent / "log.jsonl").exists() else []
        sol = {i: s["solved"] for i, s in st.items() if s["solved"] is not None}
        cls = {}
        for i in sol:
            c = bs.get(i, {}).get("class", "?")
            cls.setdefault("none" if c is None else str(c), []).append(i)
        print(f"{sf.parent.name:<16}{len(st):>5}{max((s['rounds'] for s in st.values()), default=0):>7}"
              f"{sum(l['samples'] for l in logs):>9}{sum(len(s['known']) for s in st.values()):>8}"
              f"{sum(1 for s in st.values() for w in s['known'] if s['reward'][w] >= 1.0):>6}{len(sol):>7}  "
              f"{ {k: len(v) for k, v in sorted(cls.items())} }")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "table"])
    ap.add_argument("--set", default="known")
    ap.add_argument("--name", default="ttt0")
    ap.add_argument("--model", default="Qwen3-4B")
    ap.add_argument("--adapter", default="artifacts/phase8/step-4B-r0")
    ap.add_argument("--r", type=int, default=32)
    ap.add_argument("--ids", default="")
    ap.add_argument("--min-class", dest="min_class", type=int, default=None)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--rounds", type=int, default=8)
    ap.add_argument("--k", type=int, default=32)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--top-p", dest="top_p", type=float, default=0.95)
    ap.add_argument("--max-new", dest="max_new", type=int, default=72)
    ap.add_argument("--max-size", dest="max_size", type=int, default=45)
    ap.add_argument("--chunk", type=int, default=48)
    ap.add_argument("--tok-budget", dest="tok_budget", type=int, default=30000)
    ap.add_argument("--collapse-cps", dest="collapse_cps", type=int, default=1000)
    ap.add_argument("--v-secs", dest="v_secs", type=float, default=0.4)
    ap.add_argument("--collapse-secs", dest="collapse_secs", type=float, default=20.0)
    ap.add_argument("--lr-b-mult", dest="lr_b_mult", type=float, default=1.0)
    ap.add_argument("--weighting", default="new", choices=["new", "mass", "gt"])
    ap.add_argument("--min-depth", dest="min_depth", type=int, default=0,
                    help="train only on certified lemmas whose refutation has at least this many core steps")
    ap.add_argument("--gt-neg", dest="gt_neg", type=float, default=2.0)
    ap.add_argument("--gt-cap", dest="gt_cap", type=float, default=2.5, help="nats per token above which a lemma is not pushed down further")
    ap.add_argument("--max-axioms", dest="max_axioms", type=int, default=40)
    ap.add_argument("--ttt", action="store_true")
    ap.add_argument("--steps", type=int, default=20)
    ap.add_argument("--batch", type=int, default=32)
    ap.add_argument("--micro", type=int, default=16)
    ap.add_argument("--lr", type=float, default=1e-4)
    ap.add_argument("--beta", type=float, default=2.0)
    ap.add_argument("--replay", type=float, default=0.5)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--workers", type=int, default=10)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
