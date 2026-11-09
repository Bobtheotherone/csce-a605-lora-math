"""Phase 6 symbolic reach audit: deep completion of each open-law class ALONE (no proposer) with 10-30x the frozen
limits, under each ordering.  TRIVIAL = equational proof that the law forces x = y (a settlement); CONVERGENT with the
law joinable = a nontrivial model (a settlement).  This is a SYMBOLIC arm: anything it finds is credited to the engine,
not to the LoRA.  One fresh process per (law, ordering) with a wall-clock timeout.

python -m tools.deep6 --pool runs6/pools/olaws42.json --out runs6/deep6.json [--timeout 1200]
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import queue
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law
from protected.phase5.rewrite5 import complete, check_convergent, joinable

DEEP = dict(max_rules=200, max_steps=6000, max_size=60, max_matches=6_000_000, max_consts=6)
ORDERS = ("kbo_lr", "kbo_rl", "lpo_lr", "lpo_rl")


def _work(item, q):
    key, law_text, order = item
    law = parse_law(law_text)
    t0 = time.time()
    res = complete([law], order, **DEEP)
    out = {"key": key, "order": order, "status": res.status, "rules": len(res.rules or []), "eqs": len(res.eqs or []),
           "steps": res.steps, "secs": round(time.time() - t0, 1)}
    if res.status == "TRIVIAL":
        out["witness"] = show_law(res.witness) if not any(isinstance(t, str) for t in _atoms(res.witness)) \
            else repr(res.witness)
    if res.status == "CONVERGENT":
        ok, msg = check_convergent(res.rules, res.eqs, order)
        out["check"] = ok
        out["law_joinable"] = ok and joinable(res.rules, res.eqs, law, order)
    q.put(out)


def _atoms(t, acc=None):
    acc = [] if acc is None else acc
    if isinstance(t, tuple) and len(t) == 2 and not isinstance(t[0], str):
        for u in t:
            _atoms(u, acc)
    else:
        acc.append(t)
    return acc


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pool", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--timeout", type=float, default=1200)
    ap.add_argument("--procs", type=int, default=12)
    a = ap.parse_args()
    rows = json.loads(Path(a.pool).read_text())["laws"]
    items = [(r["key"], r["law"], o) for r in rows for o in ORDERS]
    ctx = mp.get_context("spawn")
    q = ctx.Queue()
    pending, running, res = list(items), {}, []
    while pending or running:
        while pending and len(running) < a.procs:
            it = pending.pop(0)
            p = ctx.Process(target=_work, args=(it, q), daemon=True)
            p.start()
            running[(it[0], it[2])] = (p, time.time(), it)
        try:
            while True:
                out = q.get(timeout=1.0)
                res.append(out)
                k = (out["key"], out["order"])
                if k in running:
                    running[k][0].join(timeout=5)
                    del running[k]
                if out["status"] in ("TRIVIAL", "CONVERGENT"):
                    print("FOUND", json.dumps(out), flush=True)
        except queue.Empty:
            pass
        now = time.time()
        for k, (p, ts, it) in list(running.items()):
            if now - ts > a.timeout:
                p.terminate()
                p.join(timeout=5)
                del running[k]
                res.append({"key": k[0], "order": k[1], "status": "TIMEOUT"})
            elif not p.is_alive() and not any(r["key"] == k[0] and r["order"] == k[1] for r in res):
                time.sleep(1)
                try:
                    out = q.get(timeout=2)
                    res.append(out)
                    k2 = (out["key"], out["order"])
                    running.pop(k2, None)
                except queue.Empty:
                    running.pop(k, None)
                    res.append({"key": k[0], "order": k[1], "status": "DIED"})
        Path(a.out).write_text(json.dumps({"limits": DEEP, "results": res}, indent=1))
    counts = {}
    for r in res:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    print(json.dumps(counts))


if __name__ == "__main__":
    main()
