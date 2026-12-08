"""onebig.py (05:2x): one-orbit regular-automorphism family (p9.regstar) for m = 43..63 with COMPLETE group lists
(p9.smallgroups, counts checked against the known numbers) and cases reduced by Aut(A):
Lemma: for phi in Aut(A), Phi = phi on A and Phi(inf) = inf transports a model with alpha_g (g in A) and
lambda(g) = g l to one with lambda(g) = g phi(l) (Phi alpha_g Phi^-1 = alpha_phi(g)); so l is needed only up to
Aut(A) (which contains the inner automorphisms used before).  Abelian A is excluded by the hand lemma (no abelian group
acts regularly on P minus e), as in p9.regstar.
Usage (from lab/): python runs9/regstar/onebig.py selftest | run SECS W OUT m1 m2 ..."""
import json
import sys
import time
from multiprocessing import get_context

from p9 import regstar as R1
from p9 import regstar2 as R2
from p9 import smallgroups as SG


def aut_reps(mul, min_order=5):
    m = len(mul)
    auts = R2.automorphisms(mul)
    seen, reps = set(), []
    for g in range(m):
        if g in seen or R2.order(mul, g) < min_order:
            continue
        orb = {phi[g] for phi in auts}
        seen |= orb
        reps.append(min(orb))
    return reps, len(auts)


def selftest():
    """control mode 'id' (it has models: Q8 acting on F_3^2 minus 0): SAT/UNSAT constant on Aut(Q8)-orbits of l"""
    from p9 import groups as GR
    mul, inv = GR.table("Dic2")
    auts = R2.automorphisms(mul)
    ok, nsat = len(auts) == 24, 0
    seen = set()
    for l in range(1, 8):
        if l in seen:
            continue
        orb = sorted({phi[l] for phi in auts})
        seen |= set(orb)
        st = [R1.solve_case("Q8", mul, inv, x, mode="id", secs=60)["status"] for x in orb]
        nsat += st.count("SAT")
        print("orbit", orb, st, flush=True)
        ok &= len(set(st)) == 1
    print(f"SELFTEST-ONEBIG {'PASS' if ok and nsat > 0 else 'FAIL'} (|Aut(Q8)| = {len(auts)}, SAT cases {nsat})",
          flush=True)
    return ok and nsat > 0


def task(t):
    name, mul, inv, l, secs = t
    try:
        return R1.solve_case(name, mul, inv, l, "star", secs)
    except MemoryError:
        return {"group": name, "m": len(mul), "n": len(mul) + 1, "l": l, "status": "MEMOUT"}


def run(secs, W, out, ms):
    tasks = []
    for m in ms:
        gs = SG.groups(m)
        assert len(gs) == SG.KNOWN[m], (m, len(gs))
        nab = [(nm, mu, iv) for nm, mu, iv in gs if not all(mu[a][b] == mu[b][a] for a in range(m) for b in range(m))]
        nc = nold = 0
        for k, (nm, mu, iv) in enumerate(nab):
            reps, na = aut_reps(mu)
            nold += len(R1.l_classes(mu, iv))
            for l in reps:
                tasks.append((f"m{m}_g{k}:{nm}", mu, iv, l, secs))
                nc += 1
        print(f"m={m}: {len(gs)} groups, {len(nab)} nonabelian, {nc} Aut-orbit cases ({nold} conjugacy cases)",
              flush=True)
    print(f"onebig: {len(tasks)} cases, {W} workers, {secs} s each", flush=True)
    t0 = time.time()
    cnt = {}
    with get_context("fork").Pool(W, initializer=R2._pdeath, initargs=(5.0,)) as pool, open(out, "a") as fo:
        for r in pool.imap_unordered(task, tasks, chunksize=1):
            T = r.pop("table", None)
            fo.write(json.dumps(r) + "\n")
            fo.flush()
            cnt[(r["m"], r["status"])] = cnt.get((r["m"], r["status"]), 0) + 1
            print(json.dumps(r), flush=True)
            if r["status"] == "SAT":
                print("CANDIDATE", json.dumps(r), flush=True)
                with open("runs9/regstar/FOUND.jsonl", "a") as ff:
                    ff.write(json.dumps(dict(r, table=T)) + "\n")
    print("done", {f"{k[0]}:{k[1]}": v for k, v in sorted(cnt.items())}, f"{time.time() - t0:.0f} s", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        selftest()
    else:
        run(float(sys.argv[2]), int(sys.argv[3]), sys.argv[4], [int(a) for a in sys.argv[5:]])
