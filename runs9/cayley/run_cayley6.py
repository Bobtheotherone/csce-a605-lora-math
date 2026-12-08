"""runs9/cayley/run_cayley6.py (v6: capped Aut list + symmetry chain with a node budget, depth 8): every group of order M0..M1 (p9.smallgroups, complete lists) x laws, Cayley-type models
a*b = a.f(a^-1 b) via frozen cayley_v1 (projected O(n^3) CNF, lemma units), CaDiCaL, SECS per instance, W workers,
RLIMIT_AS per worker.  SAT -> decode, check on the FULL table by two independent evaluators -> FOUND.jsonl.
  python run_cayley.py M0 M1 SECS W OUT LAW[,LAW...]"""
import json, os, resource, sys, time
from multiprocessing import Pool
HERE = "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/cayley"
sys.path.insert(0, HERE)
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")


def init():
    resource.setrlimit(resource.RLIMIT_AS, (7 * 2 ** 30, 7 * 2 ** 30))
    os.nice(19)


def task(it):
    law, m, gi, secs = it
    import cayley_v6 as C
    from p9 import smallgroups as SG
    sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/tc")
    name, MUL, INV = SG.groups(m)[gi]
    t0 = time.time()
    rec = {"law": law, "m": m, "gi": gi, "group": name}
    try:
        E, F = C.encode(C.LAWS[law], m, MUL, INV, lemmas=law in C.LEMMA_LAWS, symbreak=True, symdepth=8)
        rec["clauses"] = len(E.cl)
        st, model = C.solve(E, secs)
    except MemoryError:
        st, model = "MEM", None
    except Exception as ex:                   # any other failure is RECORDED (a dead worker would hang imap)
        st, model = "ERR:" + type(ex).__name__, None
    rec["status"] = st
    rec["secs"] = round(time.time() - t0, 1)
    if st == "SAT":
        f = C.decode(model, F, m)
        T = C.table_of(f, m, MUL, INV)
        ok1 = C.check_law(C.LAWS[law], T)
        import numpy as np
        import tcmag
        ok2, msg = tcmag.check_model(C.LAWS[law], np.array(T))
        rec.update({"f": f, "check1": ok1, "check2": msg})
        with open(os.path.join(HERE, "FOUND.jsonl"), "a") as g:
            g.write(json.dumps({**rec, "table": T, "time": time.strftime("%Y-%m-%d %H:%M:%S")}) + "\n")
    return rec


if __name__ == "__main__":
    m0, m1, secs, W, out = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    laws = sys.argv[6].split(",")
    from p9 import smallgroups as SG
    done = set()
    if os.path.exists(out):
        for l in open(out):
            try:
                d = json.loads(l)
                done.add((d["law"], d["m"], d["gi"]))
            except (json.JSONDecodeError, KeyError):
                pass
    items = []
    for law in laws:                       # v2: law-major order (the fast law first over all orders)
        for m in range(m0, m1 + 1):
            for gi in range(len(SG.groups(m))):
                if (law, m, gi) not in done:
                    items.append((law, m, gi, secs))
    print(f"# {len(items)} instances, {time.strftime('%H:%M:%S')}", flush=True)
    cnt = {}
    with Pool(W, initializer=init) as pool, open(out, "a") as f:
        for rec in pool.imap_unordered(task, items):
            f.write(json.dumps(rec) + "\n")
            f.flush()
            cnt[rec["status"]] = cnt.get(rec["status"], 0) + 1
            if rec["status"] in ("SAT", "MEM"):
                print("ALERT", json.dumps(rec)[:400], flush=True)
    print(json.dumps({"summary": cnt, "time": time.strftime("%H:%M:%S")}), flush=True)
