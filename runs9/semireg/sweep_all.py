"""sweep_all.py: semiregular-automorphism model search over the open finite-side laws (agent-derived run driver,
2026-12-02).  Resumable: instances already decided (UNSAT/SAT) in the per-theory output are skipped.

  python3 runs9/semireg/sweep_all.py WORKERS TIMEOUT NMAX [KMAX | PLAN]
  PLAN = "k:mmax,k:mmax,..." (e.g. "1:100,2:25,3:10,4:6"): per number of orbits, the largest group order m.
  Instances that already TIMED OUT with a time limit >= TIMEOUT are skipped too (no blind retries).

Instances (theory, k, m) are run smallest order first.  Output: runs9/semireg/<name>.jsonl (one record per instance),
runs9/semireg/FOUND.jsonl (a SAT answer that passes the raw-law check: a CANDIDATE, rules A2/A7 apply),
runs9/semireg/ALERT.jsonl (a SAT answer that FAILS the raw-law check: an encoding defect, must be investigated).
E20911ss with k = 1 is a built-in control: excluded by hand (runs9/night/E20911deep/REPORT.md, section 6), so a SAT
answer there means a defect.
"""
import json
import multiprocessing as mp
import os
import sys

sys.path.insert(0, "/home/<user>/Documents/LoRA_project/LoRA/Project_LoRA/lab")
from p9 import semireg as S  # noqa: E402

D = "runs9/semireg"
THEORIES = [
    ("E23337_A", f"{D}/E23337_A.p", "x = ((y*x)*x)*(z*(x*z))", {}, 0),
    ("E23337_B", f"{D}/E23337_B.p", "x = ((y*x)*x)*(z*(x*z))", {"e": 0}, 1),
    ("E23357", f"{D}/E23357.p", "x = ((y*x)*y)*(x*(y*z))", {}, 0),
    ("E17260", f"{D}/E17260.p", "x = (y*x)*(z*(x*(z*z)))", {}, 0),
    ("E20911ss", f"{D}/E20911ss.p", None, {"e": 0}, 1),
]


def done_keys(name, timeout):
    p = f"{D}/{name}.jsonl"
    out = set()
    if os.path.exists(p):
        for line in open(p):
            r = json.loads(line)
            if r.get("status") in ("UNSAT", "SAT"):
                out.add((r["k"], r["m"]))
            elif r.get("status") == "TIMEOUT" and r.get("timeout_used", 600) >= timeout:
                out.add((r["k"], r["m"]))
    return out


def job(spec):
    try:
        r = S.solve_one(spec)
    except Exception as ex:  # record and continue
        r = {"k": spec["k"], "m": spec["m"], "status": "ERROR", "error": repr(ex)[:300]}
    r["name"] = spec["name"]
    r["timeout_used"] = spec["timeout"]
    if spec["name"] == "E20911ss" and r.get("status") == "SAT":
        # a starstar loop P gives the E20911 magma x*y := y \ x (runs9/night/E20911deep/REPORT.md, section 3):
        # check the RAW law E20911 on that magma
        P = r["table"]
        n = len(P)
        ld = [[next(z for z in range(n) if P[x][z] == y) for y in range(n)] for x in range(n)]
        mag = [[ld[y][x] for y in range(n)] for x in range(n)]
        r["law"] = "x = (y*y)*(((z*x)*x)*z)"
        ok, cex = S.F.check_law(mag, r["law"])          # (bool, counterexample)
        r["law_ok"] = bool(ok)
        r["law_cex"] = cex
        r["magma"] = mag
    return r


def main():
    W, TO, NMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    arg = sys.argv[4] if len(sys.argv) > 4 else "4"
    if ":" in arg:
        plan = {int(a): int(b) for a, b in (x.split(":") for x in arg.split(","))}
    else:
        plan = {k: NMAX for k in range(1, int(arg) + 1)}
    specs = []
    for name, th, law, consts, nf in THEORIES:
        dk = done_keys(name, TO)
        for k, mmax in sorted(plan.items()):
            for m in range(2, mmax + 1):
                n = nf + k * m
                if n > NMAX or (k, m) in dk:
                    continue
                specs.append({"name": name, "theory": th, "law": law, "consts": consts, "nf": nf, "k": k, "m": m,
                              "extra": [], "timeout": TO})
    specs.sort(key=lambda s: (s["nf"] + s["k"] * s["m"], s["k"], s["name"]))
    print(f"# {len(specs)} instances", flush=True)
    with mp.Pool(W, maxtasksperchild=1) as pool:
        for r in pool.imap_unordered(job, specs):
            name = r["name"]
            table = r.pop("table", None)
            with open(f"{D}/{name}.jsonl", "a") as f:
                f.write(json.dumps(r) + "\n")
            print(json.dumps({x: r.get(x) for x in ("name", "k", "m", "n", "status", "solve_s", "law_ok")}), flush=True)
            if r.get("status") == "SAT":
                r["table"] = table
                bad_control = name == "E20911ss" and r["k"] == 1
                ok = r.get("law_ok") if r.get("law") else None
                tgt = "ALERT" if (ok is False or bad_control) else "FOUND"
                with open(f"{D}/{tgt}.jsonl", "a") as f:
                    f.write(json.dumps(r) + "\n")


if __name__ == "__main__":
    main()
