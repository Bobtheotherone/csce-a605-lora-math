"""VM-side runner v2 for p9/loopsat.py: every instance is its own process under `timeout` (hard wall limit; CaDiCaL in
PySAT ignores the interrupt).  Solve only; tables are checked on the workstation.
  python3 vm_loopsat2.py OUT.jsonl NMIN NMAX SECS WORKERS            (resumable; one JSON line per instance)
  python3 vm_loopsat2.py --one N CYCLES                               (child: prints one JSON line)"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

def child(n, cyc):
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (3 * 2**30, 3 * 2**30))
    import loopsat as S
    t0 = time.time()
    lam = S.canonical_lambda(n, cyc)
    C, fixed = S.encode(n, lam)
    from pysat.solvers import Solver
    s = Solver(name="cadical153", bootstrap_with=C.clauses)
    r = s.solve()
    rec = {"n": n, "cycles": list(cyc), "status": "sat" if r else "unsat", "clauses": len(C.clauses), "secs": round(time.time() - t0, 1), "host": "vm", "runner": 2}
    if r:
        model = set(v for v in s.get_model() if v > 0)
        T = S.decode(C, model)
        rec["loop"] = T
        rec["star_violations_vm"] = S.check_loop_star(T)
    print(json.dumps(rec), flush=True)

def run_one(item, secs):
    n, cyc = item
    t0 = time.time()
    p = subprocess.run(["timeout", str(int(secs)), "nice", "-n", "10", sys.executable, __file__, "--one", str(n), ",".join(map(str, cyc))],
                       capture_output=True, text=True)
    line = p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ""
    if line.startswith("{"):
        return json.loads(line)
    st = "unknown" if p.returncode == 124 else f"error {p.returncode}"
    return {"n": n, "cycles": list(cyc), "status": st, "secs": round(time.time() - t0, 1), "host": "vm", "runner": 2, "stderr": p.stderr[-300:]}

if __name__ == "__main__":
    if sys.argv[1] == "--one":
        child(int(sys.argv[2]), tuple(int(c) for c in sys.argv[3].split(",")))
        sys.exit(0)
    out, nmin, nmax, secs, workers = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
    import loopsat as S
    done = set()
    if os.path.exists(out):
        for l in open(out):
            try:
                r = json.loads(l)
                if r["status"] in ("sat", "unsat"):
                    done.add((r["n"], tuple(r["cycles"])))
            except Exception:
                pass
    items = [(n, p) for n in range(nmin, nmax + 1) for p in S.partitions(n - 1) if (n, p) not in done]
    with ThreadPoolExecutor(workers) as ex, open(out, "a") as fh:
        for rec in ex.map(lambda it: run_one(it, secs), items):
            fh.write(json.dumps(rec) + "\n"); fh.flush()
