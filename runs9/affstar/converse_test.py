"""converse check of p9.affstarp's single-point encoding (01:5x): for random (or all) algebras c and points z0, the
CNF restricted to z0 with c fixed by assumptions is SAT  <=>  brute force: column z0 of the circle loop is a
permutation, and with λ = the left inverse of z0, (z0·(z0·x))·λ = x for all x."""
import sys, random, itertools
sys.path.insert(0, ".")
from p9 import affstarp as A
from pysat.solvers import Solver

def run(p, d, samples, seed=1):
    rg = random.Random(seed)
    n = p ** d
    agree = disagree = pos = 0
    cnfs = {}
    for z0 in range(1, n):
        F, c = A.build(p, d, "star", zs=[z0])
        cnfs[z0] = (F, c, Solver(name="cadical195", bootstrap_with=F.cl))
    allc = list(itertools.product(range(p), repeat=d ** 3)) if samples is None else None
    it = allc if allc is not None else (tuple(rg.randrange(p) for _ in range(d ** 3)) for _ in range(samples))
    for flat in it:
        C = [[[flat[(i * d + j) * d + k] for k in range(d)] for j in range(d)] for i in range(d)]
        T = A.loop_table(C, p, d)
        for z0 in range(1, n):
            col = [T[y][z0] for y in range(n)]
            if sorted(col) == list(range(n)):
                lam = col.index(0)
                bf = all(T[T[z0][T[z0][x]]][lam] == x for x in range(n))
            else:
                bf = False
            F, c, s = cnfs[z0]
            assum = [c[i][j][k][1][C[i][j][k]] for i in range(d) for j in range(d) for k in range(d)]
            sat = s.solve(assumptions=assum)
            pos += bf
            if sat == bf:
                agree += 1
            else:
                disagree += 1
    for F, c, s in cnfs.values():
        s.delete()
    return {"p": p, "d": d, "checks": agree + disagree, "brute_force_true": pos, "disagree(must be 0)": disagree}

if __name__ == "__main__":
    p, d = int(sys.argv[1]), int(sys.argv[2])
    smp = None if sys.argv[3] == "all" else int(sys.argv[3])
    print(run(p, d, smp))
