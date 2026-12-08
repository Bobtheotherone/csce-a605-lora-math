"""runs9/tc/tcsub.py (2026-12-03): coset enumeration in SUBVARIETIES: law T plus a squaring-periodicity identity
E' = s^k(x) = s^j(x) (only those Prover9 did not collapse, subfin/filter_per.jsonl), plus ONE power relation
f^i(g) = f^m(g) for f in {l, r, q, p}, m <= M.  Any FINITE n > 1 is re-checked and written to FOUND.jsonl.
  python tcsub.py NAME LAW KMAX M NMAX SECS OUT"""
import json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tcmag3_v1 as tcmag


def chain(step, J):
    """slp and the node index of f^k(g) for k = 0..J (copied from tcpow.py: importing tcpow would RUN its sweep,
    because tcpow has no __main__ guard; that bug cost the first launch, 2026-12-03 10:43)"""
    assert step in "slrqp" and len(step) == 1
    slp, idx = [], [0]
    cur = 0
    for _ in range(J):
        if step == "s":
            slp.append((cur, cur))
        elif step == "l":
            slp.append((0, cur))
        elif step == "r":
            slp.append((cur, 0))
        elif step == "q":
            slp.append((cur, cur)); sq = len(slp)
            slp.append((cur, sq))
        elif step == "p":
            slp.append((cur, cur)); sq = len(slp)
            slp.append((sq, cur))
        cur = len(slp)
        idx.append(cur)
    return slp, idx


name, law, kmax, M, nmax, secs, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), \
    float(sys.argv[6]), sys.argv[7]
here = os.path.dirname(os.path.abspath(__file__))
found_path = os.environ.get("TC_FOUND", os.path.join(here, "FOUND.jsonl"))
per = [json.loads(l) for l in open(os.path.join(here, "..", "subfin", "filter_per.jsonl"))]
eps = sorted({(d["k"], d["j"], d["eprime"]) for d in per if d["law"] == name and d["f"] == "s"
              and d["status"] != "PROVED" and d["k"] <= kmax})
done = set()
if os.path.exists(out):
    for line in open(out):
        try:
            d = json.loads(line)
            done.add((d["eprime"], d["rel"]))
        except (json.JSONDecodeError, KeyError):
            pass
cnt = {}
t_start = time.time()
with open(out, "a") as f:
    for k, j, ep in eps:
        full = f"{law}; {ep}"
        for step in "lrqp":
            slp, idx = chain(step, M)
            for m in range(1, M + 1):
                for i in range(0, m):
                    rel = f"{step}^{i}(g) = {step}^{m}(g)"
                    if (ep, rel) in done:
                        continue
                    tc = tcmag.TC(full, nmax=nmax, secs=secs)
                    t0 = time.time()
                    st = tc.run_slp(slp[:idx[m]], [(idx[i], idx[m])])
                    rec = {"law": name, "eprime": ep, "rel": rel, "status": st, "n": tc.n,
                           "ded": tc.stats["deductions"], "coin": tc.stats["coincidences"], "scans": tc.stats["scans"],
                           "secs": round(time.time() - t0, 2)}
                    if st == "FINITE" and tc.n > 1:
                        ok, msg = tcmag.check_model(full, tc.T)
                        ok2, msg2 = tcmag.check_model(law, tc.T)
                        rec["check"] = msg + " | law alone: " + msg2
                        if ok and ok2:
                            with open(found_path, "a") as g:
                                g.write(json.dumps({**rec, "lawtext": law, "table": tc.T.tolist(),
                                                    "time": time.strftime("%Y-%m-%d %H:%M:%S")}) + "\n")
                            print("FOUND", json.dumps(rec), flush=True)
                    f.write(json.dumps(rec) + "\n")
                    f.flush()
                    key = st if st != "FINITE" else ("COLLAPSE" if tc.n == 1 else "FINITE>1")
                    cnt[key] = cnt.get(key, 0) + 1
print(json.dumps({"law": name, "summary": cnt, "secs": round(time.time() - t_start, 1)}), flush=True)
