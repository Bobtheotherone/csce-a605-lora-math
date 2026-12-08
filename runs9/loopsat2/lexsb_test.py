"""lexsb_test.py (2026-12-03 01:2x): soundness + strength of p9.loopsat2.lex_sb_clauses on the satisfiable relative family
(loops with λ canonical, no ★), exactly as selftest part 1 does for (a)-(c): every C(λ)-orbit of a random solution
must contain >= 1 member satisfying the SB (soundness); the mean number of members per orbit measures the strength.
Also the ★★ positive control (Z_3^2, mu = id) must stay SAT under the lex SB."""
import sys, random
sys.path.insert(0, ".")
from p9 import loopsat2 as L2, loopsat as LS
from pysat.solvers import Solver
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
ok = True
for n, cycles in ((8, (7,)), (9, (4, 4)), (11, (5, 5)), (13, (6, 6)), (14, (5, 4, 4)), (13, (4, 4, 4)), (12, (5, 3, 3)),
                  (17, (8, 8)), (16, (5, 5, 5)), (15, (7, 7))):
    Ef = L2.Enc(n); lam = LS.canonical_lambda(n, cycles); L2.base_clauses(Ef, lam, star=False)
    Es = L2.Enc(n); fixed = L2.base_clauses(Es, lam, star=False); L2.lex_sb_clauses(Es, cycles, fixed)
    G = L2.centralizer(n, cycles)
    sf = Solver(name="cadical195", bootstrap_with=Ef.clauses); ss = Solver(name="cadical195", bootstrap_with=Es.clauses)
    dist = []
    for t in range(10):
        for _ in range(50):
            ass = [Ef.X(rng.randrange(1, n), rng.randrange(1, n), rng.randrange(n)) for _ in range(3)]
            if sf.solve(assumptions=ass): break
        T = L2.decode(Ef, sf.get_model())
        seen = set(); cnt = 0
        for s in G:
            U = L2.relabel(T, s); key = tuple(map(tuple, U))
            if key in seen: continue
            seen.add(key)
            if ss.solve(assumptions=[Es.X(a, b, U[a][b]) for a in range(n) for b in range(n)]): cnt += 1
        dist.append(cnt)
    good = min(dist) >= 1
    ok &= good
    print(("ok " if good else "BAD"), n, cycles, "|C|", len(G), "lex-SB members per orbit:", dist, "mean", sum(dist) / len(dist), flush=True)
    sf.delete(); ss.delete()
# positive control: abelian group Z_3^2 (R_z = L_z^-2 with mu = id) must stay SAT with the lex SB
for n in (9,):
    cycles = (2,) * ((n - 1) // 2)
    E = L2.Enc(n); lam = LS.canonical_lambda(n, cycles); fixed = L2.base_clauses(E, lam, star=False)
    L2.triangle_clauses(E, list(range(n))); L2.lex_sb_clauses(E, cycles, fixed)
    s = Solver(name="cadical195", bootstrap_with=E.clauses); r = s.solve()
    ok &= bool(r)
    print(("ok " if r else "BAD"), "positive control Z3^2 mu=id with lex SB:", "SAT" if r else "UNSAT", flush=True)
print("LEXSB TEST", "PASSED" if ok else "FAILED")
