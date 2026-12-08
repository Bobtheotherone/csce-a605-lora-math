"""order_cubes2.py (2026-12-03 06:1x): RESUMABLE, multi-instance version of order_cubes.py (E20911, p9.loopsat2 mode
P+SB, dynamic cube-and-conquer).  Same search, same cubes, same per-cube solver calls (p9.loopsat2._init_dyn /
_solve_cube_dyn, unchanged); three driver changes:

 (1) RESUME.  The cube log runs9/loopsat2/cubes_n<N>.jsonl already records every finished cube of the dyn scheduler
     (cube, status, type).  The cube tree is deterministic: level-d cubes are extend(c, cells[d], n) with
     cells = free_cells_row(n, cycles, fixed) from build(...).  So the open frontier is rebuilt exactly: start at the
     depth-DEPTH cubes; a logged UNSAT cube is closed; a logged SPLIT cube is replaced by its children; any other cube
     is pending.  Soundness: a type is reported UNSAT only when every leaf of the rebuilt tree is a logged UNSAT
     cube (old or new).  Why needed: the driver of 2026-12-02 could not be restarted without losing up to 13,000 s
     x 6 workers of a type, so its worker count could not be raised.
 (2) CLAIMS.  Before a type starts, OUT is re-read (types already UNSAT/SAT are skipped) and a claim file
     runs9/loopsat2/claims/n<N>_<type>.pid is checked; a claim by a live process is skipped.  So two instances (e.g.
     one 'small' order, one 'big' order) never run the same type.
 (3) WORKERS per instance: argument W (else the WORKERS file).

  python runs9/loopsat2/order_cubes2.py N CUBE_SECS DEPTH OUT ORDER W [TYPE ...]      (TYPE like 8,7,5)
  python runs9/loopsat2/order_cubes2.py frontier N DEPTH TYPE                           (dry run: rebuild and count)
A SAT answer is re-checked (check_model) and copied to runs9/loopsat2/FOUND.jsonl: a CANDIDATE only (rules A2/A7).
Agent-derived driver (rule A1)."""
import collections
import json
import os
import queue
import sys
import time

sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import loopsat2 as L2, loopsat as LS  # noqa: E402

D = "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/loopsat2"


def key(c):
    return tuple(tuple(x) for x in c)


def frontier(n, cycles, depth):
    """rebuild the open frontier of one type from the cube log: (pending cubes, n_unsat_logged, n_split_logged, cells)"""
    E, lam, fixed = L2.build(n, tuple(cycles), "P", sb=True)
    cells = L2.free_cells_row(n, cycles, fixed)
    del E
    log = {}
    path = f"{D}/cubes_n{n}.jsonl"
    if os.path.exists(path):
        for line in open(path):
            r = json.loads(line)
            if r.get("sched") != "dyn" or list(r.get("cycles", [])) != list(cycles):
                continue
            k = key(r["cube"])
            st = r["status"]
            if st == "SAT":
                raise RuntimeError(f"logged SAT cube for {cycles}: {r['cube']}")
            prev = log.get(k)
            if prev == "UNSAT":
                continue                                    # UNSAT is final
            log[k] = st
    cubes = [[]]
    for d in range(depth):
        cubes = [c2 for c in cubes for c2 in L2.extend(c, cells[d], n)]
    pending, nu, ns = [], 0, 0
    stack = list(cubes)
    while stack:
        c = stack.pop()
        st = log.get(key(c))
        if st == "UNSAT":
            nu += 1
        elif st == "SPLIT":
            ns += 1
            lev = len(c)
            if lev >= len(cells):
                raise RuntimeError("SPLIT logged for a full cube")
            stack.extend(L2.extend(c, cells[lev], n))
        else:
            pending.append(c)
    return pending, nu, ns, cells


def claim_path(n, cycles):
    os.makedirs(f"{D}/claims", exist_ok=True)
    return f"{D}/claims/n{n}_{'-'.join(map(str, cycles))}.pid"


def claimed_by_other(n, cycles):
    p = claim_path(n, cycles)
    if not os.path.exists(p):
        return False
    try:
        pid = int(open(p).read().strip())
    except ValueError:
        return False
    if pid == os.getpid():
        return False
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def _init_pd(*args):
    """pool initializer: die with the driver (PR_SET_PDEATHSIG = SIGKILL; 07:03 the old initializer left 9 orphans when
    the driver was stopped), then the unchanged p9.loopsat2 worker setup"""
    try:
        import ctypes
        ctypes.CDLL("libc.so.6").prctl(1, 9)
    except Exception:
        pass
    L2._init_dyn(*args)


def run_type(n, cycles, secs, depth, workers, log, split_min=10.0, memgb=3.0, progress_s=120):
    from multiprocessing import get_context
    t0 = time.time()
    pend, nu0, ns0, cells = frontier(n, cycles, depth)
    print(f"  n={n} {cycles} resume: logged UNSAT {nu0}, SPLIT {ns0}, open leaves {len(pend)}", flush=True)
    ctx = get_context("fork")
    starve = ctx.Value("i", 0, lock=False)
    pending = collections.deque(pend)
    created, finished, inflight = len(pend), 0, 0
    results = queue.Queue()
    stats = {"UNSAT": 0, "SPLIT": 0, "SAT": 0}
    why = collections.Counter()
    maxlev = max([len(c) for c in pend], default=depth)
    found = None

    def task(c):
        return (c, secs, split_min * 2 ** (len(c) - depth), len(c) < len(cells))
    with ctx.Pool(workers, initializer=_init_pd, initargs=(n, tuple(cycles), memgb, "P", True, starve)) as pool:
        last = time.time()
        while (pending or inflight) and found is None:
            while pending and inflight < workers:
                pool.apply_async(L2._solve_cube_dyn, (task(pending.pop()),), callback=results.put,
                                 error_callback=lambda e: results.put({"error": repr(e)}))
                inflight += 1
            starve.value = (workers - inflight) if not pending else 0
            try:
                r = results.get(timeout=1.0)
            except queue.Empty:
                continue
            inflight -= 1
            if "error" in r:
                pool.terminate()
                raise RuntimeError(f"worker error: {r['error']}")
            finished += 1
            stats[r["status"]] += 1
            lev = len(r["cube"])
            maxlev = max(maxlev, lev)
            log({k: r[k] for k in ("cube", "status", "secs")} | {"why": r.get("why"), "n": n, "cycles": list(cycles),
                                                                 "level": lev, "sched": "dyn", "drv": "oc2"})
            if r["status"] == "SAT":
                found = r
                pool.terminate()
                break
            if r["status"] == "SPLIT":
                why[r["why"]] += 1
                kids = L2.extend(r["cube"], cells[lev], n)
                created += len(kids)
                pending.extend(kids)
            if time.time() - last > progress_s:
                last = time.time()
                print(f"  n={n} {cycles} oc2: new {stats} pending {len(pending)} inflight {inflight} maxlevel {maxlev} "
                      f"({time.time() - t0:.0f} s, W={workers})", flush=True)
    out = {"n": n, "cycles": list(cycles), "mode": "P", "sb": True, "secs": round(time.time() - t0, 1), "stats": stats,
           "resumed": {"unsat": nu0, "split": ns0, "open": len(pend)}, "sched": "dyn", "drv": "oc2",
           "split_why": dict(why), "maxlevel": maxlev, "cubes_created": created}
    if found is not None:
        out["status"] = "SAT"
        out["table"] = found["table"]
        out["check"] = L2.check_model(found["table"], "P")
        return out
    assert not pending and inflight == 0 and finished == created, (len(pending), inflight, finished, created)
    # independent closure check: rebuild the tree from the log; every leaf must now be a logged UNSAT cube
    pend2, nu2, ns2, _ = frontier(n, cycles, depth)
    out["closure"] = {"open": len(pend2), "unsat": nu2, "split": ns2}
    out["status"] = "UNSAT" if not pend2 else "INCOMPLETE"
    return out


def main():
    if sys.argv[1] == "frontier":
        n, depth = int(sys.argv[2]), int(sys.argv[3])
        cyc = tuple(int(z) for z in sys.argv[4].split(","))
        pend, nu, ns, cells = frontier(n, cyc, depth)
        lv = collections.Counter(len(c) for c in pend)
        print(json.dumps({"n": n, "cycles": cyc, "logged_unsat": nu, "logged_split": ns, "open": len(pend),
                          "open_by_level": dict(sorted(lv.items())), "cells": len(cells)}))
        return
    n, secs, depth, out, order, W = (int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5],
                                     int(sys.argv[6]))
    only = [tuple(int(z) for z in a.split(",")) for a in sys.argv[7:]]
    cl = open(f"{D}/cubes_n{n}.jsonl", "a")

    def log(rec):
        cl.write(json.dumps(rec) + "\n")
        cl.flush()
    types = only or [tuple(c) for c in LS.partitions(n - 1, 5)]
    if not only:
        types.sort(key=lambda c: (len(c), -max(c)), reverse=(order == "small"))
    print(f"# oc2 pid {os.getpid()} n={n}: candidate types {types}", flush=True)
    for c in types:
        done = set()
        if os.path.exists(out):
            for line in open(out):
                r = json.loads(line)
                if r.get("status") in ("UNSAT", "SAT"):
                    done.add(tuple(r["cycles"]))
        if c in done or claimed_by_other(n, c):
            print(f"  skip {c} ({'done' if c in done else 'claimed'})", flush=True)
            continue
        with open(claim_path(n, c), "w") as f:
            f.write(str(os.getpid()))
        r = run_type(n, c, secs, depth, W, log)
        r["workers"] = W
        r["cube_secs"] = secs
        r["end"] = time.strftime("%H:%M:%S")
        tab = r.pop("table", None)
        with open(out, "a") as f:
            f.write(json.dumps(r) + "\n")
        print(json.dumps(r), flush=True)
        if r["status"] == "SAT":
            r["table"] = tab
            with open(f"{D}/FOUND.jsonl", "a") as f:
                f.write(json.dumps(r) + "\n")
            print("CANDIDATE", r.get("check"), flush=True)
            break
        if r["status"] != "UNSAT":
            print(f"  STOP: {c} ended {r['status']}", flush=True)
            break


if __name__ == "__main__":
    main()
