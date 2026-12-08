"""runs9/cayley2o/run_c2o.py (2026-12-03 12:0x): two-orbit G-invariant models (G semiregular, 2 orbits, n = 2|G|)
for E23357/E23337 on every group of order M0..M1 (p9.smallgroups, complete to 63), frozen cayley2o_v2 with the
gauge + Aut symmetry breaking (validated: isomorphism classes on |G| <= 3, SAT status on |G| = 3..6) and the
finite-model lemma units noidem/noleftfix/norightfix (E23357: gen1sat lemmas; E23337: Theorem F + G-orbits).
SAT -> full table -> check_law and tcmag.check_model -> FOUND.jsonl (CANDIDATE only; rules A2/A7).
  python run_c2o.py M0 M1 SECS W OUT LAW[,LAW...]"""
import json, os, resource, sys, time
from multiprocessing import Pool
HERE = "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/cayley2o"
sys.path.insert(0, HERE)
sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
LEM = ("noidem", "noleftfix", "norightfix")


def init():
    resource.setrlimit(resource.RLIMIT_AS, (5 * 2 ** 30, 5 * 2 ** 30))
    os.nice(19)


def task(it):
    law, m, gi, secs = it
    import cayley2o_v2_frozen as C
    from p9 import smallgroups as SG
    sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab/runs9/tc")
    name, MUL, INV = SG.groups(m)[gi]
    t0 = time.time()
    rec = {"law": law, "m": m, "n": 2 * m, "gi": gi, "group": name}
    model = lit = None
    try:
        E, F, lit, n = C.encode(C.LAWS[law], m, MUL, INV, 2, LEM, symbreak=True)
        rec["clauses"] = len(E.cl)
        st, model = C.solve(E, secs)
        del E
    except MemoryError:
        st = "MEM"
    except Exception as ex:
        st = "ERR:" + type(ex).__name__
    rec["status"] = st
    rec["secs"] = round(time.time() - t0, 1)
    if st == "SAT":
        T = C.decode_table(model, lit, 2 * m)
        ok1 = C.check_law(C.LAWS[law], T)
        import numpy as np
        import tcmag
        ok2, msg = tcmag.check_model(C.LAWS[law], np.array(T))
        rec.update({"check1": ok1, "check2": msg})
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
    items = [(law, m, gi, secs) for law in laws for m in range(m0, m1 + 1) for gi in range(len(SG.groups(m)))
             if (law, m, gi) not in done]
    print(f"# {len(items)} instances, {time.strftime('%H:%M:%S')}", flush=True)
    cnt = {}
    with Pool(W, initializer=init, maxtasksperchild=4) as pool, open(out, "a") as f:
        for rec in pool.imap_unordered(task, items):
            f.write(json.dumps(rec) + "\n")
            f.flush()
            cnt[rec["status"]] = cnt.get(rec["status"], 0) + 1
            if rec["status"] in ("SAT", "MEM") or rec["status"].startswith("ERR"):
                print("ALERT", json.dumps(rec)[:400], flush=True)
    print(json.dumps({"summary": cnt, "time": time.strftime("%H:%M:%S")}), flush=True)
