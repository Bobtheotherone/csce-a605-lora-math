"""tests for p9.sfstar (2026-12-03 03:0x): (1) coverage of the λ-orbit split with e_0 fixed; (2) converse equivalence
of the single-point CNF with brute force on random unital algebras over F_2."""
import sys, random, json
sys.path.insert(0, ".")
from p9 import sfstar as S
from p9.affstarp import digits
from pysat.solvers import Solver


def normalise_sf(lam, p, d, max_steps):
    basis = [1]                                   # e_0 = the identity (int 1) in original coordinates
    def comb(m):
        x = [0] * d
        for i, a in enumerate(digits(m, p, len(basis))):
            for k, b in enumerate(digits(basis[i], p, d)):
                x[k] = (x[k] + a * b) % p
        return sum(v * p ** k for k, v in enumerate(x))
    def coords(v):
        for m in range(1, p ** len(basis)):
            if comb(m) == v:
                return m
        return None
    cons = []
    nxt = next(v for v in range(2, p ** d) if coords(v) is None)
    basis.append(nxt)
    o = start = nxt
    while len(basis) < d and len(cons) < max_steps:
        w = lam[o]
        cw = coords(w)
        if cw is None:
            basis.append(w)
            cons.append((coords(o), p ** (len(basis) - 1)))
            o = w
        else:
            cons.append((coords(o), cw))
            if w == start:
                if len(basis) < d:
                    nxt = next(v for v in range(2, p ** d) if coords(v) is None)
                    basis.append(nxt)
                    o = start = nxt
            else:
                o = w
    return cons


def cover(d, ms, trials=1000, seed=3):
    p = 2
    rg = random.Random(seed)
    leaves = set(tuple(l) for l in S.cases(p, d, ms))
    els = list(range(2, p ** d))
    bad = 0
    for _ in range(trials):
        while True:
            q = els[:]
            rg.shuffle(q)
            lam = {1: 1}
            lam.update({els[i]: q[i] for i in range(len(els))})
            ok = True
            for v in els:
                x, L = lam[v], 1
                while x != v:
                    x, L = lam[x], L + 1
                if L <= 4:
                    ok = False
                    break
            if ok:
                break
        # random relabelling fixing 1 (conjugation): normalise must still land in a leaf
        perm = els[:]
        rg.shuffle(perm)
        sw = {1: 1}
        sw.update(dict(zip(els, perm)))
        inv = {v: k for k, v in sw.items()}
        lam2 = {v: sw[lam[inv[v]]] for v in lam}
        if tuple(normalise_sf(lam2, p, d, ms)) not in leaves:
            bad += 1
    return len(leaves), bad


def converse(d, samples, seed=1):
    p = 2
    rg = random.Random(seed)
    n = p ** d
    cnfs = {}
    for z0 in range(2, n):
        F, c = S.build(p, d, "star", zs=[z0])
        cnfs[z0] = (F, c, Solver(name="cadical195", bootstrap_with=F.cl))
    agree = dis = pos = 0
    for _ in range(samples):
        C = [[[(1 if j == k else 0) if i == 0 else ((1 if i == k else 0) if j == 0 else rg.randrange(2))
               for k in range(d)] for j in range(d)] for i in range(d)]
        T = S.mult_table(C, p, d)
        for z0 in range(2, n):
            Lrow = [T[z0][x] for x in range(n)]
            bf = False
            if sorted(Lrow) == list(range(n)):
                for lam in range(n):
                    if T[lam][z0] == 1 and all(T[T[z0][T[z0][x]]][lam] == x for x in range(n)):
                        bf = True
                        break
            F, c, s = cnfs[z0]
            assum = [c[i][j][k][1][C[i][j][k]] for i in range(d) for j in range(d) for k in range(d) if c[i][j][k][0] == "v"]
            sat = s.solve(assumptions=assum)
            pos += bf
            if sat == bf:
                agree += 1
            else:
                dis += 1
    return {"d": d, "checks": agree + dis, "brute_force_true": pos, "disagree(must be 0)": dis}


if __name__ == "__main__":
    for d, ms in ((4, 6), (5, 6), (5, 7)):
        print("cover", d, ms, cover(d, ms, trials=600), flush=True)
    print("converse", converse(3, 2000), flush=True)
    print("converse", converse(4, 300), flush=True)
