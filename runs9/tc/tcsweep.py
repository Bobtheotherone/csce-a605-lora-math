"""runs9/tc/tcsweep.py (2026-12-03): sweep single ground relations t1 = t2 (terms over one generator g, <= L leaves)
through the magma Todd-Coxeter enumerator (tcmag.TC) for one law.  Resumable (skips relations already in OUT).
Any FINITE n > 1 is re-checked on the CPU (tcmag.check_model) and written with its table to FOUND.jsonl.
  python tcsweep.py NAME LAW MAXLEAVES NMAX SECS OUT [MINLEAVES]
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tcmag  # noqa: E402

name, law, L, nmax, secs, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), \
    sys.argv[6]
minl = int(sys.argv[7]) if len(sys.argv) > 7 else 2
here = os.path.dirname(os.path.abspath(__file__))
found_path = os.path.join(here, "FOUND.jsonl")

by = tcmag.ground_terms(L)
terms = [t for n in sorted(by) for t in by[n]]
pairs = []
for i, a in enumerate(terms):
    for b in terms[i + 1:]:
        tot = tcmag.leaves(a) + tcmag.leaves(b)
        if tot >= minl:
            pairs.append((tot, tcmag.show(a), tcmag.show(b), a, b))
pairs.sort(key=lambda p: (p[0], p[1], p[2]))

done = set()
if os.path.exists(out):
    for line in open(out):
        try:
            done.add(json.loads(line)["rel"])
        except (json.JSONDecodeError, KeyError):
            pass
t_start = time.time()
cnt = {}
with open(out, "a") as f:
    for tot, sa, sb, a, b in pairs:
        rel = f"{sa} = {sb}"
        if rel in done:
            continue
        tc = tcmag.TC(law, nmax=nmax, secs=secs)
        t0 = time.time()
        try:
            st = tc.run([(a, b)])
        except MemoryError:
            st = "MEM"
        rec = {"law": name, "rel": rel, "leaves": tot, "status": st, "n": tc.n,
               "ded": tc.stats["deductions"], "coin": tc.stats["coincidences"], "scans": tc.stats["scans"],
               "secs": round(time.time() - t0, 2)}
        if st == "FINITE" and tc.n > 1:
            ok, msg = tcmag.check_model(law, tc.T)
            rec["check"] = msg
            if ok:
                with open(found_path, "a") as g:
                    g.write(json.dumps({"law": name, "lawtext": law, "rel": rel, "n": tc.n,
                                        "table": tc.T.tolist(), "check": msg,
                                        "time": time.strftime("%Y-%m-%d %H:%M:%S")}) + "\n")
                print("FOUND", json.dumps(rec), flush=True)
        f.write(json.dumps(rec) + "\n")
        f.flush()
        key = st if st != "FINITE" else ("COLLAPSE" if tc.n == 1 else "FINITE>1")
        cnt[key] = cnt.get(key, 0) + 1
print(json.dumps({"law": name, "summary": cnt, "secs": round(time.time() - t_start, 1)}), flush=True)
