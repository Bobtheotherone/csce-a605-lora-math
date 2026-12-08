"""runs9/tc/tcpow.py (2026-12-03): sweep POWER-ORBIT relations through tcmag2 (straight-line programs).
For a unary step f in {s: v -> v*v, l: v -> g*v, r: v -> v*g, q: v -> v*(v*v), p: v -> (v*v)*v}, the relation
f^i(g) = f^j(g), 0 <= i < j <= J.  Every finite 1-generated model satisfies one such relation for each f.
  python tcpow.py NAME LAW STEPS J NMAX SECS OUT"""
import json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tcmag2_v1 as tcmag

name, law, steps, J, nmax, secs, out = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), \
    float(sys.argv[6]), sys.argv[7]
here = os.path.dirname(os.path.abspath(__file__))
found_path = os.environ.get("TC_FOUND", os.path.join(here, "FOUND.jsonl"))


def chain(step, J):
    """slp and the node index of f^k(g) for k = 0..J"""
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


done = set()
if os.path.exists(out):
    for line in open(out):
        try:
            done.add(json.loads(line)["rel"])
        except (json.JSONDecodeError, KeyError):
            pass
cnt = {}
t_start = time.time()
with open(out, "a") as f:
    for step in steps:
        slp, idx = chain(step, J)
        for j in range(1, J + 1):
            for i in range(0, j):
                rel = f"{step}^{i}(g) = {step}^{j}(g)"
                if rel in done:
                    continue
                tc = tcmag.TC(law, nmax=nmax, secs=secs)
                t0 = time.time()
                st = tc.run_slp(slp[:idx[j]], [(idx[i], idx[j])])
                rec = {"law": name, "rel": rel, "status": st, "n": tc.n, "ded": tc.stats["deductions"],
                       "coin": tc.stats["coincidences"], "scans": tc.stats["scans"], "secs": round(time.time() - t0, 2)}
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
