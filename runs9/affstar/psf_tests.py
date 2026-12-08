"""tests for p9.psfstar (2026-12-03 03:1x).
(1) EXHAUSTIVE converse test, p=3 d=3, z0 = e_1: all 3^12 unital bilinear products; numpy brute force of the exact
    vector condition [L_z0 invertible, exists w: R_w L_z0^2 = I and w∘z0 in F_p* e_0]; the single-point CNF must be
    SAT on every positive and UNSAT on a random sample of negatives.
(2) coverage of the projective λ-orbit split: random λ on exact vectors (bijection on points fixing [e_0], no cycle of
    length <= 4, λ(a z) = a^-2 λ(z)), conjugated by a random g in GL(d,p) with g e_0 = e_0, must normalise to a leaf."""
import sys, random, itertools
import numpy as np
sys.path.insert(0, ".")
from p9 import psfstar as P
from p9.affstarp import digits
from pysat.solvers import Solver


def converse_exhaustive(p=3, d=3, z0=None, neg_sample=3000, seed=2):
    z0 = p if z0 is None else z0
    free = [(i, j, k) for i in range(1, d) for j in range(1, d) for k in range(d)]
    nf = len(free)
    tot = p ** nf
    idx = np.arange(tot, dtype=np.int64)
    vals = np.stack([(idx // p ** t) % p for t in range(nf)], axis=1)          # (tot, nf)
    C = np.zeros((tot, d, d, d), dtype=np.int64)
    for i in range(d):
        C[:, 0, i, i] = 1
        C[:, i, 0, i] = 1
    for t, (i, j, k) in enumerate(free):
        C[:, i, j, k] = vals[:, t]
    zv = np.array(digits(z0, p, d))
    L = np.einsum("i,nijk->nkj", zv, C) % p                                    # L[k][j] = sum_i z_i c[i][j][k]
    L2 = np.einsum("nkm,nmj->nkj", L, L) % p
    pos = np.zeros(tot, dtype=bool)
    I = np.eye(d, dtype=np.int64)
    for w in range(1, p ** d):
        wv = np.array(digits(w, p, d))
        Rw = np.einsum("j,nijk->nki", wv, C) % p                               # R_w[k][i] = sum_j w_j c[i][j][k]
        M = np.einsum("nkm,nmj->nkj", Rw, L2) % p
        okM = (M == I).all(axis=(1, 2))
        # w∘z0 = sum_{i,j} w_i z_j c[i][j][k]
        wz = np.einsum("i,j,nijk->nk", wv, zv, C) % p
        okD2 = (wz[:, 0] != 0) & (wz[:, 1:] == 0).all(axis=1)
        pos |= okM & okD2
    # L invertible is implied by R_w L^2 = I; no separate test needed
    F, c = P.build(p, d, "star", zs=[z0])
    s = Solver(name="cadical195", bootstrap_with=F.cl)
    def assum(n):
        return [c[i][j][k][1][int(C[n, i, j, k])] for (i, j, k) in free]
    posn = np.nonzero(pos)[0]
    bad_pos = sum(1 for n in posn if not s.solve(assumptions=assum(int(n))))
    rg = random.Random(seed)
    negn = np.nonzero(~pos)[0]
    sample = [int(negn[rg.randrange(len(negn))]) for _ in range(neg_sample)]
    bad_neg = sum(1 for n in sample if s.solve(assumptions=assum(n)))
    s.delete()
    return {"p": p, "d": d, "z0": z0, "products": tot, "positives": int(pos.sum()),
            "positives_rejected_by_CNF(must be 0)": bad_pos, "negatives_checked": neg_sample,
            "negatives_accepted_by_CNF(must be 0)": bad_neg}


def normalise(lam, p, d, max_steps):
    basis = [1]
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
    def pt(v):
        return P.canon(v, p, d)[0]
    cons = []
    nxt = next(v for v in range(2, p ** d) if coords(v) is None)
    basis.append(nxt)
    cur = start = nxt
    while len(basis) < d and len(cons) < max_steps:
        w = lam(cur)
        cw = coords(w)
        if cw is None:
            basis.append(w)
            cons.append((coords(cur), p ** (len(basis) - 1)))
            cur = w
        else:
            cons.append((coords(cur), cw))
            if pt(w) == pt(start):
                if len(basis) < d:
                    nxt = next(v for v in range(2, p ** d) if coords(v) is None)
                    basis.append(nxt)
                    cur = start = nxt
            else:
                cur = w
    return cons


def vec(v, p, d):
    return np.array(digits(v, p, d), dtype=np.int64)


def num(x, p):
    return int(sum(int(x[k]) % p * p ** k for k in range(len(x))))


def coverage(p, d, ms, trials, seed=5):
    rg = random.Random(seed)
    leaves = set(tuple(map(tuple, l)) for l in P.cases(p, d, ms))
    pts = P.points(p, d)[1:]
    bad = 0
    for _ in range(trials):
        while True:
            q = pts[:]
            rg.shuffle(q)
            pi = dict(zip(pts, q))
            ok = True
            for v in pts:
                x, Lc = pi[v], 1
                while x != v:
                    x, Lc = pi[x], Lc + 1
                if Lc <= 4:
                    ok = False
                    break
            if ok:
                break
        sc = {z: rg.randrange(1, p) for z in pts}
        def lam0(v):
            z, a = P.canon(v, p, d)
            if z == 1:
                return v                                     # never queried on [e_0]
            ainv2 = pow(a * a % p, p - 2, p)
            return num(vec(pi[z], p, d) * (ainv2 * sc[z]) % p, p)
        while True:                                          # random g with g e_0 = e_0, invertible
            G = np.zeros((d, d), dtype=np.int64)
            G[0, 0] = 1
            for col in range(1, d):
                for row in range(d):
                    G[row, col] = rg.randrange(p)
            # invertibility over F_p by brute force on the column span
            span = set()
            for m in itertools.product(range(p), repeat=d):
                span.add(tuple((G @ np.array(m)) % p))
            if len(span) == p ** d:
                break
        Ginv = {}
        for v in range(p ** d):
            Ginv[num((G @ vec(v, p, d)) % p, p)] = v
        def lam(v):
            return num((G @ vec(lam0(Ginv[v]), p, d)) % p, p)
        if tuple(map(tuple, normalise(lam, p, d, ms))) not in leaves:
            bad += 1
    return {"p": p, "d": d, "max_steps": ms, "leaves": len(leaves), "trials": trials, "uncovered(must be 0)": bad}


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "cover2":
        for p, d, ms, tr in ((3, 4, 4, 300), (7, 3, 3, 200), (3, 5, 4, 100), (5, 4, 3, 100), (11, 3, 2, 100), (13, 3, 2, 60)):
            print(coverage(p, d, ms, tr), flush=True)
        sys.exit()
    print(converse_exhaustive(3, 3), flush=True)
    for p, d, ms, tr in ((3, 3, 9, 400), (5, 3, 9, 300), (3, 4, 6, 300), (7, 3, 3, 200)):
        print(coverage(p, d, ms, tr), flush=True)
