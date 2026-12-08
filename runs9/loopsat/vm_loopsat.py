"""VM-side runner for p9/loopsat.py (solve only; the tables are checked on the workstation by p8.finmodel).
  python3 vm_loopsat.py OUT.jsonl NMIN NMAX SECS WORKERS"""
import json, multiprocessing as mp, os, resource, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import loopsat as S

def task(item):
    n, cyc, secs = item
    resource.setrlimit(resource.RLIMIT_AS, (3 * 2**30, 3 * 2**30))
    os.nice(10)
    t0 = time.time()
    try:
        lam = S.canonical_lambda(n, cyc)
        C, fixed = S.encode(n, lam)
        st, model = S.solve(C, secs)
        rec = {"n": n, "cycles": list(cyc), "status": st, "clauses": len(C.clauses), "secs": round(time.time() - t0, 1), "host": "vm"}
        if st == "sat":
            T = S.decode(C, model)
            rec["loop"] = T
            rec["star_violations_vm"] = S.check_loop_star(T)
    except MemoryError:
        rec = {"n": n, "cycles": list(cyc), "status": "memory", "host": "vm"}
    return rec

if __name__ == "__main__":
    out, nmin, nmax, secs, workers = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
    done = set()
    if os.path.exists(out):
        for l in open(out):
            try:
                r = json.loads(l); done.add((r["n"], tuple(r["cycles"])))
            except Exception:
                pass
    items = [(n, p, secs) for n in range(nmin, nmax + 1) for p in S.partitions(n - 1) if (n, p) not in done]
    with mp.Pool(workers, maxtasksperchild=1) as pool, open(out, "a") as fh:
        for rec in pool.imap_unordered(task, items):
            fh.write(json.dumps(rec) + "\n"); fh.flush()
