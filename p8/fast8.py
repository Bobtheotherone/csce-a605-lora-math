"""Phase 8: the fast, deterministic LoRA evaluation ("does the adapter's mass on lemmas cut the prover's effort?").

Paper anchor: T12.3 (mass => effort).  Effort here is Twee's own deterministic budget, the number of critical pairs
(--max-cps), so a result does not depend on the machine's load.  For a law L:
  base class  the smallest budget on GRID at which Twee proves x = y from L alone (None: not within the grid)
  lemmas      the candidates of a source (an adapter's samples, or a control) that Twee proves from L within V_CPS
              critical pairs; only proved candidates are used, as extra axioms (prove, then use)
  new class   the smallest budget on GRID at which Twee proves x = y from L and the lemmas
Scores per source: share of candidates proved, laws with a lemma, laws whose class improved / got worse, laws solved
only with lemmas, and the sum of levels gained (a law unsolved alone counts from one level above the grid).

  python -m p8.fast8 base  --set known                       Twee alone (cached in runs8/fast/<set>/base.json)
  python -m p8.fast8 eval  --set known --name r0 --adapter artifacts/phase8/step-4B-r0     (GPU: sampling)
  python -m p8.fast8 eval  --set known --name rand --source rand | enum | retrieval | oracle
  python -m p8.fast8 table --set known
Non-target sets only (the set name must be 'known' or start with 'dev' or 'bench').  Proposals are written to disk
before any prover call (A5).  'oracle' = the lemmas of Twee's own stored proof of the same law: a development device
that shows the headroom, never an arm.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import sys
import time

from protected.phase5.terms5 import parse_law, show_law
from p8 import arm8b as A
from p8 import chain as CH
from p8 import common as K
from p8 import prov8
from p8 import steps8 as S
from p8 import tptp as T

OUT = K.LAB / "runs8" / "fast"
GRID = (300, 1000, 3000, 10000)
V_CPS = 300                    # budget for proving one candidate lemma
SAFETY = 90                    # seconds: wall limit of one Twee run (a run that hits it is reported, not counted)


def _job(jid, law, cuts, goal, cps):
    j = prov8.twee_job(jid, law, cuts, goal, timeout=SAFETY, args=("--tstp", "--no-colour", "--max-cps", str(cps)))
    return j


def _proved(r) -> bool:
    return r.get("status") == "Theorem"


def base(set_name: str, workers: int, laws: dict) -> dict:
    """{id: {"class": index into GRID or None, "lemmas": [text] of Twee's proof}}; ascending budgets, cached."""
    d = OUT / set_name
    d.mkdir(parents=True, exist_ok=True)
    bf = d / "base.json"
    res = json.loads(bf.read_text()) if bf.exists() else {}
    todo = [i for i in laws if i not in res]
    for g, cps in enumerate(GRID):
        if not todo:
            break
        jobs = [_job(f"{i}|base|{cps}", parse_law(laws[i]), (), None, cps) for i in todo]
        rs = T.run_batch(jobs, d / f"base_{cps}.jsonl", workers, K.log)
        nxt = []
        for i in todo:
            r = rs.get(f"{i}|base|{cps}", {})
            if _proved(r):
                res[i] = {"class": g, "secs": r.get("secs"),
                          "lemmas": [show_law(e) for e in prov8.twee_lemmas(r.get("proof", ""))]}
            else:
                nxt.append(i)
        K.log(f"base {set_name}: budget {cps}: proved {len(todo) - len(nxt)} of {len(todo)}")
        todo = nxt
    for i in todo:
        res[i] = {"class": None, "secs": None, "lemmas": []}
    bf.write_text(json.dumps(res, indent=0))
    return res


def texts_of(a, laws: dict, bs: dict) -> dict:
    """{id: [candidate text]} from the source; for an adapter this samples on the GPU."""
    ids = list(laws)
    if a.source == "rand":
        return {i: A.rand_equations(random.Random(f"fast|{a.seed}|{i}"), a.k) for i in ids}
    if a.source in ("enum", "retrieval"):
        from p8 import controls8
        return controls8.control_texts(a.source, {i: CH.new_state(laws[i]) for i in ids}, ids, a.k)
    if a.source == "oracle":
        return {i: list(bs[i]["lemmas"]) for i in ids}
    from src import qwen5
    K.high_priority()
    m = qwen5.load(a.model, str(K.LAB / a.adapter) if a.adapter else None)
    out = {}
    for c0 in range(0, len(ids), a.chunk):
        part = ids[c0:c0 + a.chunk]
        outs = qwen5.generate(m, [S.prompt(laws[i], []) for i in part], a.k, T=a.T, top_p=a.top_p, max_new=a.max_new,
                              seed=A.gen_seed(a.seed, 0, c0 // a.chunk), alphabet=S.ALPHABET, budget=a.tok_budget)
        for i, o in zip(part, outs):
            out[i] = [x.strip().split("\n")[0] for x in o]
    return out


def cmd_base(a):
    laws = A.load_set(a.set)
    bs = base(a.set, a.workers, laws)
    cls = [b["class"] for b in bs.values()]
    print(f"{a.set}: {len(bs)} laws; Twee alone by budget {GRID}: {[cls.count(g) for g in range(len(GRID))]}, "
          f"not within the grid: {cls.count(None)}")
    return 0


def cmd_eval(a):
    assert a.set == "known" or a.set.startswith(("dev", "bench")), "non-target sets only"
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    laws = A.load_set(a.set)
    bs = base(a.set, a.workers, laws)
    d = OUT / a.set / a.name
    d.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    tf = d / "texts.json"
    if tf.exists():
        texts = json.loads(tf.read_text())["texts"]
    else:
        texts = texts_of(a, laws, bs)
        prov = {"name": a.name, "source": a.source, "model": a.model if a.source == "model" else None, "adapter": a.adapter,
                "adapter_sha256": K.sha_file(K.LAB / a.adapter / "lora.pt") if a.adapter else None, "k": a.k, "T": a.T,
                "top_p": a.top_p, "max_new": a.max_new, "seed": a.seed, "prompt": S.PROMPT_ID, "grid": GRID, "v_cps": V_CPS,
                "written": K.now(), "gen_secs": round(time.time() - t0, 1)}
        tf.write_text(json.dumps({"prov": prov, "texts": texts}))                 # before any prover call (A5)
    cands = {i: A.candidates(CH.new_state(laws[i]), texts.get(i, []), a.max_size) for i in laws}
    # 1. which candidates does Twee prove within V_CPS critical pairs?
    jobs, key = [], {}
    for i, cs in cands.items():
        for c in cs:
            jid = f"{i}|v|{hashlib.sha256(show_law(c).encode()).hexdigest()[:10]}"
            jobs.append(_job(jid, parse_law(laws[i]), (), c, V_CPS))
            key[jid] = (i, c)
    rs = T.run_batch(jobs, d / "validate.jsonl", a.workers, K.log) if jobs else {}
    lem = {i: [] for i in laws}
    for jid, (i, c) in key.items():
        if _proved(rs.get(jid, {})):
            lem[i].append(c)
    # 2. Twee with the proved lemmas as axioms, at every budget up to the law's base class (all, if unsolved alone)
    jobs, key = [], {}
    for i in laws:
        if not lem[i]:
            continue
        top = bs[i]["class"] if bs[i]["class"] is not None else len(GRID) - 1
        for g in range(top + 1):
            jid = f"{i}|w|{GRID[g]}"
            jobs.append(_job(jid, parse_law(laws[i]), lem[i], None, GRID[g]))
            key[jid] = (i, g)
    rs2 = T.run_batch(jobs, d / "with.jsonl", a.workers, K.log) if jobs else {}
    new = {}
    for jid, (i, g) in key.items():
        if _proved(rs2.get(jid, {})):
            new[i] = min(new.get(i, 99), g)
    rows, gained, better, worse, fresh = {}, 0, 0, 0, 0
    for i in laws:
        b = bs[i]["class"]
        n = new.get(i)
        bl = b if b is not None else len(GRID)
        nl = n if n is not None else (len(GRID) if lem[i] else bl)
        if lem[i]:
            if nl < bl:
                better += 1
                gained += bl - nl
                fresh += b is None
            elif nl > bl:
                worse += 1
        rows[i] = {"base": b, "with": n if lem[i] else None, "candidates": len(cands[i]), "lemmas": len(lem[i])}
    n_c = sum(len(c) for c in cands.values())
    n_l = sum(len(x) for x in lem.values())
    slow = sum(1 for r in list(rs.values()) + list(rs2.values()) if r.get("secs", 0) >= SAFETY)
    summ = {"name": a.name, "source": a.source, "set": a.set, "laws": len(laws), "candidates": n_c, "proved_lemmas": n_l,
            "lemma_rate": round(n_l / max(1, n_c), 4), "laws_with_lemma": sum(1 for x in lem.values() if x),
            "improved": better, "worse": worse, "solved_only_with_lemmas": fresh, "levels_gained": gained,
            "runs_at_wall_limit": slow, "secs": round(time.time() - t0, 1), "finished": K.now()}
    (d / "result.json").write_text(json.dumps({"summary": summ, "rows": rows}, indent=0))
    print(json.dumps(summ))
    return 0


def cmd_table(a):
    d = OUT / a.set
    bs = json.loads((d / "base.json").read_text())
    cls = [b["class"] for b in bs.values()]
    print(f"{a.set}: {len(bs)} laws; Twee alone proves by budget {GRID}: {[cls.count(g) for g in range(len(GRID))]}; "
          f"not within the grid {cls.count(None)}")
    print(f"{'source':<22}{'cands':>7}{'lemmas':>8}{'rate':>7}{'laws+':>7}{'better':>8}{'worse':>7}{'new':>5}{'levels':>8}{'secs':>7}")
    for f in sorted(d.glob("*/result.json"), key=lambda p: p.stat().st_mtime):
        s = json.loads(f.read_text())["summary"]
        print(f"{s['name']:<22}{s['candidates']:>7}{s['proved_lemmas']:>8}{s['lemma_rate']:>7.2f}{s['laws_with_lemma']:>7}"
              f"{s['improved']:>8}{s['worse']:>7}{s['solved_only_with_lemmas']:>5}{s['levels_gained']:>8}{s['secs']:>7.0f}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["base", "eval", "table"])
    ap.add_argument("--set", default="known")
    ap.add_argument("--name", default="r0")
    ap.add_argument("--source", default="model", choices=["model", "rand", "enum", "retrieval", "oracle"])
    ap.add_argument("--model", default="Qwen3-4B")
    ap.add_argument("--adapter", default=None)
    ap.add_argument("--k", type=int, default=32)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--top-p", dest="top_p", type=float, default=0.95)
    ap.add_argument("--max-new", dest="max_new", type=int, default=72)
    ap.add_argument("--max-size", dest="max_size", type=int, default=45)
    ap.add_argument("--chunk", type=int, default=24)
    ap.add_argument("--tok-budget", dest="tok_budget", type=int, default=40000)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--workers", type=int, default=10)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
