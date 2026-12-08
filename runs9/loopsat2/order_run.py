"""order_run.py: decide every λ cycle type of one order of E20911 with p9.loopsat2 mode P (+SB), one core per type.
Resumable: types already UNSAT/SAT in OUT are skipped; an OPEN (time-out) type is re-run only with a larger SECS.
  python runs9/loopsat2/order_run.py N SECS WORKERS OUT
A SAT answer is decoded, re-checked against the raw law E20911 (check_model) and copied to runs9/loopsat2/FOUND.jsonl:
a CANDIDATE only (rules A2/A7).  Agent-derived driver, 2026-12-02."""
import json, os, sys, time, resource
from multiprocessing import get_context
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import loopsat2 as L2, loopsat as LS

def job(args):
    n, cyc, secs = args
    resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))
    t0 = time.time()
    try:
        r = L2.run_one(n, cyc, secs=secs, workers=0, depth=0, quiet=True, mode="P", sb=True)
    except Exception as ex:
        r = {"n": n, "cycles": list(cyc), "status": "ERROR", "error": repr(ex)[:300], "secs": round(time.time() - t0, 1)}
    r["limit"] = secs
    r["end"] = time.strftime("%H:%M:%S")
    return r

def main():
    n, secs, W, out = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    done = {}
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            done[tuple(r["cycles"])] = r
    todo = []
    for c in LS.partitions(n - 1, 5):
        r = done.get(tuple(c))
        if r and (r["status"] in ("UNSAT", "SAT") or (r["status"] == "OPEN" and r.get("limit", 0) >= secs)):
            continue
        todo.append((n, tuple(c), secs))
    print(f"# n={n}: {len(todo)} types to run, limit {secs} s, {W} workers", flush=True)
    with get_context("fork").Pool(W, maxtasksperchild=1) as p:
        for r in p.imap_unordered(job, todo):
            tab = r.pop("table", None)
            with open(out, "a") as f:
                f.write(json.dumps(r) + "\n")
            print(json.dumps(r), flush=True)
            if r["status"] == "SAT":
                r["table"] = tab
                with open("runs9/loopsat2/FOUND.jsonl", "a") as f:
                    f.write(json.dumps(r) + "\n")
                print("CANDIDATE", r.get("check"), flush=True)

if __name__ == "__main__":
    main()
