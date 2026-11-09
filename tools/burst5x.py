"""Exploration-only variant of tools.burst5 (the frozen burst5 is unchanged and still used for every pre-registered run).

05:02: in round 2 the frozen runner's worker pool stalled -- one worker ran a single law for > 25 CPU-minutes while the
others idled, and the pooled workers' memo caches had grown to 21 GB of the 31 GB RAM.  This runner gives every law a
FRESH process (no cache growth) and a wall-clock timeout; a law that times out is recorded as "timeout" (unsettled in
the tables) and listed for a later re-run.  Acceptance itself is the frozen code path (tools.burst5.accept_law ->
protected.phase5.accept5.run_proposal); only scheduling differs.  Wall-clock timeouts make exploration results
machine-dependent, which is acceptable for the descriptive exploration loop only.
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import queue
import time
from pathlib import Path

from protected.phase5.terms5 import parse_law, show_law
from protected.phase5.observe5 import append_sealed
from tools.burst5 import accept_law


def _work(job, q):
    out, sealed = accept_law(job)
    q.put((job[0], out, sealed))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spec", required=True)
    ap.add_argument("--pool", required=True)
    ap.add_argument("--split", default="explore")
    ap.add_argument("--status", default="HARD")
    ap.add_argument("--k", type=int, default=64)
    ap.add_argument("--procs", type=int, default=14)
    ap.add_argument("--timeout", type=float, default=240.0)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    spec = json.loads(Path(a.spec).read_text())
    rows = [r for r in json.loads(Path(a.pool).read_text())["laws"]
            if r["split"] in a.split.split(",") and r["status"] in a.status.split(",")]
    laws = {r["key"]: parse_law(r["law"]) for r in rows}
    t0 = time.time()
    from src.discover5 import propose5
    props, rates = propose5(spec, laws, a.k)
    t_prop = time.time() - t0
    if spec["type"] in ("llm", "tiny"):
        import torch
        torch.cuda.empty_cache()
    jobs = [(key, show_law(laws[key]), props.get(key, []), spec["id"], False) for key in laws]
    ctx = mp.get_context("spawn")
    q = ctx.Queue()
    pending = list(jobs)
    running = {}
    res = {}
    timeouts = []
    while pending or running:
        while pending and len(running) < a.procs:
            job = pending.pop(0)
            p = ctx.Process(target=_work, args=(job, q), daemon=True)
            p.start()
            running[job[0]] = (p, time.time())
        try:
            while True:
                key, out, sealed = q.get(timeout=0.5)
                append_sealed(sealed)
                res[key] = out
                if key in running:
                    running[key][0].join(timeout=5)
                    del running[key]
        except queue.Empty:
            pass
        now = time.time()
        for key, (p, ts) in list(running.items()):
            if key in res:
                del running[key]
            elif now - ts > a.timeout:
                p.terminate()
                p.join(timeout=5)
                del running[key]
                timeouts.append(key)
                res[key] = {"key": key, "n_hints": len(props.get(key, [])), "calls": 0, "status": {"TIMEOUT": 1},
                            "first": None, "models": [], "timeout": True}
            elif not p.is_alive():
                p.join(timeout=1)
                try:   # the result may still be in the queue
                    k2, out, sealed = q.get(timeout=2)
                    append_sealed(sealed)
                    res[k2] = out
                    if k2 in running:
                        del running[k2]
                except queue.Empty:
                    del running[key]
                    res[key] = {"key": key, "n_hints": 0, "calls": 0, "status": {"DIED": 1}, "first": None,
                                "models": [], "died": True}
    out_rows = sorted(res.values(), key=lambda r: r["key"])
    summ = {"spec": spec, "pool": a.pool, "split": a.split, "status": a.status, "k": a.k, "n_laws": len(out_rows),
            "solved": sum(1 for r in out_rows if r["first"] is not None),
            "calls": sum(r["calls"] for r in out_rows), "secs_propose": round(t_prop, 1),
            "secs_total": round(time.time() - t0, 1),
            "mean_hints": sum(r["n_hints"] for r in out_rows) / max(1, len(out_rows)),
            "parse_rate": (sum(rates.values()) / len(rates)) if rates else None, "timeouts": timeouts,
            "runner": "burst5x (fresh process per law, timeout %.0f s)" % a.timeout, "laws": out_rows}
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    Path(a.out).write_text(json.dumps(summ, indent=1))
    print(json.dumps({k: v for k, v in summ.items() if k != "laws"}, default=str))


if __name__ == "__main__":
    main()
