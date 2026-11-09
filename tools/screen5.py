"""Phase 5 development pool: generate ALPS-style laws, finite filter (sizes 2-3, exhaustive), base completion.

python -m tools.screen5 --steps 1 --out runs5/pools/dev_o6.json [--from runs5/pools/dev_o6.json --status MODEL]
Status per law: FIN (finite nontrivial model of size <= 3), TRIVIAL (completion of L alone collapses),
MODEL (completion of L alone converges: base-settled), HARD (neither within the frozen limits).
"""
from __future__ import annotations

import argparse
import json
import time
from multiprocessing import Pool
from pathlib import Path

from protected.phase5.terms5 import show_law, parse_law, order
from protected.phase5.finite5 import first_model
from protected.phase5.accept5 import run_proposal, seal_table
from protected.phase5.observe5 import append_sealed
from protected.phase5.pools5 import generate, split_of


def screen(item):
    key, law = item
    t0 = time.time()
    m = first_model(law, 3)
    if m is not None:
        return key, "FIN", {"size": len(m)}, time.time() - t0, seal_table(m, {"arm": "screen", "law": key})
    st, rec = run_proposal(law, [], {"arm": "base", "law": key})
    info = {"calls": rec.get("calls")}
    if st == "MODEL":
        info.update(order=rec["order"], nrules=len(rec["rules"]), neqs=len(rec["eqs"]), nconst=rec["nconst"])
    return key, ("HARD" if st == "NONE" else st), info, time.time() - t0, rec.get("sealed")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--steps", type=int, default=1)
    ap.add_argument("--out", required=True)
    ap.add_argument("--from_pool", default=None)
    ap.add_argument("--from_status", default="MODEL")
    ap.add_argument("--procs", type=int, default=14)
    ap.add_argument("--sample", type=int, default=0, help="keep N laws, lowest salted hash first")
    ap.add_argument("--salt", default="explore-0|")
    ap.add_argument("--split_salt", default=None, help="salt for the split column (default: dev salt)")
    a = ap.parse_args()
    base = None
    if a.from_pool:
        rows = json.loads(Path(a.from_pool).read_text())["laws"]
        keep = set(a.from_status.split(","))
        base = {r["key"]: parse_law(r["law"]) for r in rows if r["status"] in keep}
    laws = generate(a.steps, base)
    if a.sample and len(laws) > a.sample:
        import hashlib
        order_ = sorted(laws, key=lambda k: hashlib.sha256((a.salt + k).encode()).hexdigest())
        laws = {k: laws[k] for k in order_[:a.sample]}
    items = sorted(laws.items())
    print(f"{len(items)} laws to screen", flush=True)
    t0 = time.time()
    rows = []
    with Pool(a.procs) as p:
        for i, (key, st, info, dt, sealed) in enumerate(p.imap_unordered(screen, items, chunksize=4)):
            append_sealed([sealed])
            law = laws[key]
            sp = split_of(key) if a.split_salt is None else split_of(key, a.split_salt, (("explore", 1.0),))
            rows.append({"key": key, "law": show_law(law), "order": order(law[0]) + order(law[1]),
                         "status": st, "split": sp, "info": info, "secs": round(dt, 3)})
            if (i + 1) % 200 == 0:
                print(f"  {i+1}/{len(items)} {time.time()-t0:.0f}s", flush=True)
    rows.sort(key=lambda r: r["key"])
    counts = {}
    for r in rows:
        counts[(r["split"], r["status"])] = counts.get((r["split"], r["status"]), 0) + 1
    out = {"steps": a.steps, "from": a.from_pool, "n": len(rows), "secs": round(time.time() - t0, 1),
           "counts": {f"{s}/{t}": n for (s, t), n in sorted(counts.items())}, "laws": rows}
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    Path(a.out).write_text(json.dumps(out, indent=1))
    print(json.dumps(out["counts"], indent=1), f"{out['secs']}s")


if __name__ == "__main__":
    main()
