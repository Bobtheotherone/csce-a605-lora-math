"""Phase 5 burst: one arm (spec) on a set of target laws, k hint proposals per law, every proposal accepted or
rejected by protected.phase5.accept5 (CPU pool), certified structures sealed into the O-ledger.

python -m tools.burst5 --spec specs5/S1.json --pool runs5/pools/dev_o7.json --split search --status HARD --k 64
       [--limit N] [--all] [--out FILE]
--all: evaluate every proposal (harvest); default: stop a law at its first certified model (outcome identical).
"""
from __future__ import annotations

import argparse
import json
import time
from multiprocessing import Pool
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law, show
from protected.phase5.accept5 import run_proposal
from protected.phase5.observe5 import append_sealed


def _has_const(t) -> bool:
    return isinstance(t, str) or (isinstance(t, tuple) and (_has_const(t[0]) or _has_const(t[1])))


def _rule_text(l, r):
    return f"{show(l)} = {show(r)}"


def accept_law(job):
    key, law_text, hints, arm, all_ = job
    law = parse_law(law_text)
    out = {"key": key, "n_hints": len(hints), "calls": 0, "status": {}, "first": None, "models": []}
    sealed = []
    for i, h in enumerate(hints):
        st, rec = run_proposal(law, [h], {"arm": arm, "law": key, "law_text": law_text, "hint": show_law(h), "i": i})
        out["calls"] += rec["calls"]
        out["status"][st] = out["status"].get(st, 0) + 1
        if st == "MODEL":
            sealed.append(rec.get("sealed"))
            rules = [_rule_text(l, r) for l, r in rec["rules"] if not (_has_const(l) or _has_const(r))]
            out["models"].append({"i": i, "hint": show_law(h), "order": rec["order"], "nrules": len(rec["rules"]),
                                  "neqs": len(rec["eqs"]), "nconst": rec["nconst"], "rules_noconst": rules})
            if out["first"] is None:
                out["first"] = i
            if not all_:
                break
    return out, sealed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spec", required=True)
    ap.add_argument("--pool", required=True)
    ap.add_argument("--split", default="search")
    ap.add_argument("--status", default="HARD")
    ap.add_argument("--k", type=int, default=64)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--procs", type=int, default=14)
    ap.add_argument("--out", default=None)
    ap.add_argument("--keys", default=None, help="optional JSON list of law keys (overrides split/status)")
    a = ap.parse_args()
    spec = json.loads(Path(a.spec).read_text())
    rows = json.loads(Path(a.pool).read_text())["laws"]
    if a.keys:
        want = set(json.loads(Path(a.keys).read_text()))
        rows = [r for r in rows if r["key"] in want]
    else:
        rows = [r for r in rows if r["split"] in a.split.split(",") and r["status"] in a.status.split(",")]
    if a.limit:
        rows = rows[:a.limit]
    laws = {r["key"]: parse_law(r["law"]) for r in rows}
    t0 = time.time()
    from src.discover5 import propose5
    props, rates = propose5(spec, laws, a.k)
    t_prop = time.time() - t0
    if spec["type"] in ("llm", "tiny"):
        import torch
        torch.cuda.empty_cache()
    jobs = [(key, show_law(laws[key]), props.get(key, []), spec["id"], a.all) for key in laws]
    res = []
    with Pool(a.procs) as p:
        for out, sealed in p.imap_unordered(accept_law, jobs, chunksize=1):
            append_sealed(sealed)
            res.append(out)
    res.sort(key=lambda r: r["key"])
    solved = sum(1 for r in res if r["first"] is not None)
    summ = {"spec": spec, "pool": a.pool, "split": a.split, "status": a.status, "k": a.k, "n_laws": len(res),
            "solved": solved, "calls": sum(r["calls"] for r in res), "secs_propose": round(t_prop, 1),
            "secs_total": round(time.time() - t0, 1), "mean_hints": sum(r["n_hints"] for r in res) / max(1, len(res)),
            "parse_rate": (sum(rates.values()) / len(rates)) if rates else None, "laws": res}
    out_path = Path(a.out or f"runs5/bursts/{spec['id']}_{Path(a.pool).stem}_{a.split}_{a.status}_k{a.k}.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(summ, indent=1))
    print(json.dumps({k: v for k, v in summ.items() if k != "laws"}, default=str))


if __name__ == "__main__":
    main()
