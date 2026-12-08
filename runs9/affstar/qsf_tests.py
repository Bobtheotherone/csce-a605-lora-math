"""tests for p9.qsfstar over GF(q) (2026-12-03 03:3x).
(1) sampled converse test (q=4, d=3, z0 = e_1): numpy brute force of the exact vector condition over random unital
    F_q-bilinear products [exists w: R_w L_z0^2 = I and w∘z0 in F_q* e_0]; the single-point CNF must accept every
    positive and reject every sampled negative.
(2) planted positives: SAT solutions of the single-point CNF under random partial assumptions, decoded, must satisfy
    the brute-force condition.
(3) coverage of the projective split over GF(q) (reuses psf_tests.coverage logic with GF arithmetic)."""
import sys, random, itertools
import numpy as np
sys.path.insert(0, ".")
from p9 import qsfstar as Q
from p9.affstarp import digits
from pysat.solvers import Solver


def gf_np(q):
    G = Q.field(q)
    return G, np.array(G.add, dtype=np.int64), np.array(G.mul, dtype=np.int64)


def condition_np(C, z0, q, d):
    """C: (n, d, d, d) ints in GF(q).  Returns bool array: the exact vector condition at z0."""
    G, ADD, MUL = gf_np(q)
    n = C.shape[0]
    zv = digits(z0, q, d)
    L = np.zeros((n, d, d), dtype=np.int64)                         # L[k][j] = sum_i z_i c[i][j][k]
    for k in range(d):
        for j in range(d):
            acc = np.zeros(n, dtype=np.int64)
            for i in range(d):
                acc = ADD[acc, MUL[zv[i], C[:, i, j, k]]]
            L[:, k, j] = acc
    def matmul(A, B):
        out = np.zeros_like(A)
        for k in range(d):
            for j in range(d):
                acc = np.zeros(n, dtype=np.int64)
                for m in range(d):
                    acc = ADD[acc, MUL[A[:, k, m], B[:, m, j]]]
                out[:, k, j] = acc
        return out
    L2 = matmul(L, L)
    I = np.eye(d, dtype=np.int64)
    pos = np.zeros(n, dtype=bool)
    for w in range(1, q ** d):
        wv = digits(w, q, d)
        Rw = np.zeros((n, d, d), dtype=np.int64)                    # R_w[k][i] = sum_j w_j c[i][j][k]
        for k in range(d):
            for i in range(d):
                acc = np.zeros(n, dtype=np.int64)
                for j in range(d):
                    acc = ADD[acc, MUL[wv[j], C[:, i, j, k]]]
                Rw[:, k, i] = acc
        okM = (matmul(Rw, L2) == I).all(axis=(1, 2))
        wz = np.zeros((n, d), dtype=np.int64)                       # w∘z0 = sum_{i,j} w_i z_j c[i][j][k]
        for k in range(d):
            acc = np.zeros(n, dtype=np.int64)
            for i in range(d):
                for j in range(d):
                    acc = ADD[acc, MUL[MUL[wv[i], zv[j]], C[:, i, j, k]]]
            wz[:, k] = acc
        okD2 = (wz[:, 0] != 0) & (wz[:, 1:] == 0).all(axis=1)
        pos |= okM & okD2
    return pos


def converse_sampled(q=4, d=3, n=400000, neg_check=3000, seed=4):
    rg = np.random.default_rng(seed)
    z0 = q                                                           # e_1
    C = np.zeros((n, d, d, d), dtype=np.int64)
    for i in range(d):
        C[:, 0, i, i] = 1
        C[:, i, 0, i] = 1
    free = [(i, j, k) for i in range(1, d) for j in range(1, d) for k in range(d)]
    for (i, j, k) in free:
        C[:, i, j, k] = rg.integers(0, q, n)
    pos = condition_np(C, z0, q, d)
    F, c = Q.build(q, d, "star", zs=[z0])
    s = Solver(name="cadical195", bootstrap_with=F.cl)
    def assum(t):
        return [c[i][j][k][1][int(C[t, i, j, k])] for (i, j, k) in free]
    posn = np.nonzero(pos)[0]
    bad_pos = sum(1 for t in posn if not s.solve(assumptions=assum(int(t))))
    negn = np.nonzero(~pos)[0][:neg_check]
    bad_neg = sum(1 for t in negn if s.solve(assumptions=assum(int(t))))
    # planted positives
    rr = random.Random(seed)
    planted, planted_bad = 0, 0
    for _ in range(300):
        a = [c[i][j][k][1][rr.randrange(q)] for (i, j, k) in free if rr.random() < 0.25]
        if s.solve(assumptions=a):
            m = set(v for v in s.get_model() if v > 0)
            Cd = np.array(Q.decode(F, c, s.get_model(), d))[None]
            planted += 1
            planted_bad += int(not condition_np(Cd, z0, q, d)[0])
    s.delete()
    return {"q": q, "d": d, "samples": n, "positives": int(pos.sum()), "positives_rejected(must be 0)": bad_pos,
            "negatives_checked": len(negn), "negatives_accepted(must be 0)": bad_neg,
            "planted": planted, "planted_failing_bruteforce(must be 0)": planted_bad}


def coverage(q, d, ms, trials, seed=5):
    G = Q.field(q)
    rg = random.Random(seed)
    leaves = set(tuple(map(tuple, l)) for l in Q.cases(q, d, ms))
    pts = Q.points(q, d)[1:]
    vec = lambda v: digits(v, q, d)
    num = lambda x: sum(x[k] * q ** k for k in range(d))
    def smul(a, x):
        return [G.mul[a][t] for t in x]
    def matvec(M, x):
        out = []
        for r in range(d):
            acc = 0
            for t in range(d):
                acc = G.add[acc][G.mul[M[r][t]][x[t]]]
            out.append(acc)
        return out
    bad = 0
    for _ in range(trials):
        while True:
            qq = pts[:]
            rg.shuffle(qq)
            pi = dict(zip(pts, qq))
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
        sc = {z: rg.randrange(1, q) for z in pts}
        def lam0(v):
            z, a = Q.canon(v, q, d)
            ainv2 = G.inv[G.mul[a][a]]
            return num(smul(G.mul[ainv2][sc[z]], vec(pi[z])))
        while True:
            M = [[0] * d for _ in range(d)]
            M[0][0] = 1
            for col in range(1, d):
                for row in range(d):
                    M[row][col] = rg.randrange(q)
            img = {num(matvec(M, vec(v))) for v in range(q ** d)}
            if len(img) == q ** d:
                break
        Minv = {num(matvec(M, vec(v))): v for v in range(q ** d)}
        lam = lambda v: num(matvec(M, vec(lam0(Minv[v]))))
        if tuple(map(tuple, normalise(lam, q, d, ms, G))) not in leaves:
            bad += 1
    return {"q": q, "d": d, "max_steps": ms, "leaves": len(leaves), "trials": trials, "uncovered(must be 0)": bad}


def normalise(lam, q, d, max_steps, G):
    basis = [1]
    def comb(m):
        x = [0] * d
        for i, a in enumerate(digits(m, q, len(basis))):
            for k, b in enumerate(digits(basis[i], q, d)):
                x[k] = G.add[x[k]][G.mul[a][b]]
        return sum(v * q ** k for k, v in enumerate(x))
    def coords(v):
        for m in range(1, q ** len(basis)):
            if comb(m) == v:
                return m
        return None
    pt = lambda v: Q.canon(v, q, d)[0]
    cons = []
    nxt = next(v for v in range(2, q ** d) if coords(v) is None)
    basis.append(nxt)
    cur = start = nxt
    while len(basis) < d and len(cons) < max_steps:
        w = lam(cur)
        cw = coords(w)
        if cw is None:
            basis.append(w)
            cons.append((coords(cur), q ** (len(basis) - 1)))
            cur = w
        else:
            cons.append((coords(cur), cw))
            if pt(w) == pt(start):
                if len(basis) < d:
                    nxt = next(v for v in range(2, q ** d) if coords(v) is None)
                    basis.append(nxt)
                    cur = start = nxt
            else:
                cur = w
    return cons


if __name__ == "__main__":
    if sys.argv[1] == "converse":
        print(converse_sampled(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])), flush=True)
    elif sys.argv[1] == "cover":
        q, d, ms, tr = map(int, sys.argv[2:6])
        print(coverage(q, d, ms, tr), flush=True)
    elif sys.argv[1] == "count":
        q, d, ms = map(int, sys.argv[2:5])
        try:
            print(q, d, ms, len(Q.cases(q, d, ms)))
        except Exception as e:
            print(q, d, ms, "error/too many", e)
