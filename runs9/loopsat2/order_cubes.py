"""order_cubes.py: decide every λ cycle type of one order of E20911 by cube-and-conquer (p9.loopsat2 mode P+SB),
one type at a time on all workers.  Resumable per type (types UNSAT/SAT in OUT are skipped).  Cube log per type in
runs9/loopsat2/cubes_n<N>.jsonl.  Workers are read from runs9/loopsat2/WORKERS at the start of each type.
  python runs9/loopsat2/order_cubes.py N CUBE_SECS DEPTH OUT [ORDER: big|small]
A SAT answer is re-checked against the raw law (check_model) and copied to runs9/loopsat2/FOUND.jsonl: a CANDIDATE
only (rules A2/A7).  Agent-derived driver, 2026-12-02."""
import json, os, sys, time
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import loopsat2 as L2, loopsat as LS
D = "runs9/loopsat2"

def main():
    n, secs, depth, out = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    order = sys.argv[5] if len(sys.argv) > 5 else "small"
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if r.get("status") in ("UNSAT", "SAT"):
                done.add(tuple(r["cycles"]))
    types = [tuple(c) for c in LS.partitions(n - 1, 5) if tuple(c) not in done]
    # cheap types first (many cycles = large centralizer = strong symmetry breaking), the single cycle last
    types.sort(key=lambda c: (len(c), -max(c)), reverse=(order == "small"))
    cl = open(f"{D}/cubes_n{n}.jsonl", "a")
    def log(rec):
        cl.write(json.dumps(rec) + "\n"); cl.flush()
    print(f"# n={n}: {len(types)} types {types}", flush=True)
    for c in types:
        W = int(open(f"{D}/WORKERS").read().strip()) if os.path.exists(f"{D}/WORKERS") else 16
        t0 = time.time()
        # dynamic scheduler since 23:3x (2026-12-02): no level barrier, early splits when workers starve
        r = L2.run_one_dyn(n, c, secs=secs, workers=W, depth=depth, quiet=False, log=log, memgb=3.0, split_min=10.0,
                           mode="P", sb=True)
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

if __name__ == "__main__":
    main()
