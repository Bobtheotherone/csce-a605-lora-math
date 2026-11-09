#!/usr/bin/env python
"""Independent test harness for magma law E21714:  x = (y*(y*x))*(x*(x*z))
in the "trace-tree magma" (free binary trees over atoms, least-fixed-point S/C).

Closed form used (derived by hand, proved equivalent in Lean):
  exc(a,b)  <=> a=<y,w>, b=<x,u>, sB(y,x,w), pB(x,u)
  sB(a,b,o) <=> o=<a,b>  or  (exc(a,b) and o=left(b))          [= S(a,b,o)]
  pB(x,u)   <=> u=<x,_>  or  (x=<y',w'> and sB(y',u,w'))        [= exists z. S(x,z,u)]
  a.b = left(b) if exc(a,b) else <a,b>
Recursive calls are on (y,x) and (y',u): size(first)+size(second) strictly drops.

The closed form is cross-checked against a *literal* Kleene least-fixed-point
computation of S and C on a finite universe (section 1).
"""
import sys, time, random
import numpy as np

sys.setrecursionlimit(1_000_000)


class Magma:
    def __init__(self, natoms):
        self.L, self.R, self.sz, self.isn = [], [], [], []
        self.idx = {}
        self.memo = {}
        self.atoms = [self._new(-1, -1, 1, False) for _ in range(natoms)]

    def _new(self, l, r, s, n):
        i = len(self.L)
        self.L.append(l); self.R.append(r); self.sz.append(s); self.isn.append(n)
        return i

    def node(self, l, r):  # free pairing <l,r>, hash-consed: equal trees <=> equal ids
        k = (l, r)
        i = self.idx.get(k)
        if i is None:
            i = self._new(l, r, self.sz[l] + self.sz[r] + 1, True)
            self.idx[k] = i
        return i

    def sB(self, a, b, o):
        if self.isn[o] and self.L[o] == a and self.R[o] == b:
            return True
        return self.isn[b] and o == self.L[b] and self.exc(a, b)

    def pB(self, x, u):
        if self.isn[u] and self.L[u] == x:
            return True
        if self.isn[x]:
            return self.sB(self.L[x], u, self.R[x])
        return False

    def exc(self, a, b):
        if not (self.isn[a] and self.isn[b]):
            return False
        k = (a, b)
        r = self.memo.get(k)
        if r is None:
            r = self.sB(self.L[a], self.L[b], self.R[a]) and self.pB(self.L[b], self.R[b])
            self.memo[k] = r
        return r

    def op(self, a, b):
        return self.L[b] if self.exc(a, b) else self.node(a, b)

    def show(self, t):
        if not self.isn[t]:
            return "pqrstuvw"[self.atoms.index(t)]
        return "<" + self.show(self.L[t]) + "," + self.show(self.R[t]) + ">"


def enumerate_trees(M, max_pairings):
    by_n = [list(M.atoms)]
    for n in range(1, max_pairings + 1):
        lst = []
        for i in range(n):
            for l in by_n[i]:
                for r in by_n[n - 1 - i]:
                    lst.append(M.node(l, r))
        by_n.append(lst)
    return [t for lst in by_n for t in lst]


def subtree_closure(M, ts):
    seen, stack = set(), list(ts)
    while stack:
        t = stack.pop()
        if t in seen:
            continue
        seen.add(t)
        if M.isn[t]:
            stack.append(M.L[t]); stack.append(M.R[t])
    return seen


# ---------------------------------------------------------------- section 1
def literal_lfp(M, U, Adom):
    """Kleene iteration of the literal definition restricted to universe U.
    S(a,b,o) iff o=<a,b> or C(a,b,o);
    C(a,b,o) iff a=<y,w>, b=<x,u>, o=x, S(y,x,w), exists z in U: S(x,z,u).
    Only a in Adom is enumerated for C (Adom subtree-closed)."""
    L, R, isn = M.L, M.R, M.isn
    nodesU = [t for t in U if isn[t]]
    nodesA = [t for t in Adom if isn[t]]
    free = {(L[o], R[o], o) for o in nodesU}
    S, C, it = set(free), set(), 0
    while True:
        it += 1
        P = {(t[0], t[2]) for t in S}
        newC = set()
        for a in nodesA:
            y, w = L[a], R[a]
            for b in nodesU:
                x, u = L[b], R[b]
                if (y, x, w) in S and (x, u) in P:
                    newC.add((a, b, x))
        if newC == C:
            return S, C, it
        C = newC
        S = free | C


def section1(out):
    M = Magma(2)
    U0 = enumerate_trees(M, 4)
    c = M.atoms[0]
    extras = []
    for u in U0:
        uc = M.node(u, c)
        extras += [uc, M.node(u, uc)]
    U = sorted(subtree_closure(M, U0 + extras))
    t0 = time.time()
    S, C, it = literal_lfp(M, U, U0)
    # functionality of literal C
    outs = {}
    for (a, b, o) in C:
        outs.setdefault((a, b), set()).add(o)
    nonfunc = sum(1 for v in outs.values() if len(v) > 1)
    agree = dis = lit_only = closed_only = n_exc = 0
    for a in U0:
        for b in U0:
            lit = (a, b) in outs
            cl = M.exc(a, b)
            n_exc += cl
            if lit == cl:
                agree += 1
            else:
                dis += 1
                if lit: lit_only += 1
                else: closed_only += 1
    # same without witness extras (shows the existential z matters)
    S0, C0, it0 = literal_lfp(M, U0, U0)
    outs0 = {(a, b) for (a, b, o) in C0}
    dis0 = sum(1 for a in U0 for b in U0 if ((a, b) in outs0) != M.exc(a, b))
    lit0_not_closed = sum(1 for (a, b) in outs0 if not M.exc(a, b))
    out["sec1"] = dict(universe=len(U), U0=len(U0), kleene_iters=it, pairs=len(U0) ** 2,
                       closed_exc_pairs=n_exc, agree=agree, disagree=dis,
                       literal_only=lit_only, closed_only=closed_only,
                       C_nonfunctional=nonfunc,
                       noextras_disagree=dis0, noextras_literal_true_closed_false=lit0_not_closed,
                       secs=round(time.time() - t0, 1))


def section1b(out):
    """The law evaluated with an operation read off the LITERAL Kleene lfp (no closed form),
    for all triples of 2-atom trees with <=2 pairings; also compares every product with the
    closed form."""
    M = Magma(2)
    U0 = enumerate_trees(M, 2)
    c = M.atoms[0]
    cand = set(U0)
    for s in U0:
        for t in U0:
            for w in [M.node(s, t)] + ([M.L[t]] if M.isn[t] else []):   # candidates for s.t
                cand.add(w)
                cand.add(M.node(s, w))                                  # candidate s.(s.t)
    Ucore = subtree_closure(M, cand)
    extras = []
    for u in list(Ucore):
        uc = M.node(u, c)
        extras += [uc, M.node(u, uc)]
    U = sorted(subtree_closure(M, list(Ucore) + extras))
    t0 = time.time()
    S, C, it = literal_lfp(M, U, sorted(Ucore))
    Cpairs = {(a, b) for (a, b, o) in C}

    def op_lit(a, b):
        assert a in Ucore
        return M.L[b] if (a, b) in Cpairs else M.node(a, b)

    cnt = new_counters(); mism = 0
    for x in U0:
        for y in U0:
            for z in U0:
                w = op_lit(y, x); A = op_lit(y, w); u = op_lit(x, z); B = op_lit(x, u)
                r = op_lit(A, B)
                mism += (w != M.op(y, x)) + (A != M.op(y, w)) + (u != M.op(x, z)) + \
                        (B != M.op(x, u)) + (r != M.op(A, B))
                e = [(y, x) in Cpairs, (y, w) in Cpairs, (x, z) in Cpairs, (x, u) in Cpairs,
                     (A, B) in Cpairs]
                cnt["triples"] += 1
                cnt["yx_exc"] += e[0]; cnt["y_yx_exc"] += e[1]; cnt["xz_exc"] += e[2]
                cnt["x_xz_exc"] += e[3]; cnt["both_inner_exc"] += e[0] and e[2]
                cnt["outer_exc"] += e[4]; cnt["fail"] += (r != x)
    out["sec1b_literal_law_le2"] = dict(cnt, universe=len(U), core=len(Ucore), kleene_iters=it,
                                        closed_form_mismatches=mism,
                                        secs=round(time.time() - t0, 1))


# ---------------------------------------------------------------- law checks
def new_counters():
    return dict(triples=0, yx_exc=0, y_yx_exc=0, xz_exc=0, x_xz_exc=0, both_inner_exc=0,
                outer_exc=0, fail=0)


def law_triple(M, x, y, z):
    w = M.op(y, x); A = M.op(y, w); u = M.op(x, z); B = M.op(x, u)
    return M.op(A, B) == x, (M.exc(y, x), M.exc(y, w), M.exc(x, z), M.exc(x, u), M.exc(A, B))


def law_scalar(M, triples, C, fails):
    for (x, y, z) in triples:
        ok, (e1, e2, e3, e4, e5) = law_triple(M, x, y, z)
        C["triples"] += 1
        C["yx_exc"] += e1; C["y_yx_exc"] += e2; C["xz_exc"] += e3; C["x_xz_exc"] += e4
        C["both_inner_exc"] += e1 and e3
        C["outer_exc"] += e5
        if not ok:
            C["fail"] += 1
            if len(fails) < 10:
                fails.append((x, y, z))


def law_block(M, X, Y, Z, C, fails):
    """All triples X*Y*Z; inner products by memoised Python, outer product vectorised."""
    L, R, isn = M.L, M.R, M.isn
    nY, nZ = len(Y), len(Z)
    for x in X:
        A = np.empty(nY, dtype=np.int64); e1 = e2 = 0
        for i, y in enumerate(Y):
            e1 += M.exc(y, x)
            w = M.op(y, x)
            e2 += M.exc(y, w)
            A[i] = M.op(y, w)
        B = np.empty(nZ, dtype=np.int64); e3 = e4 = 0
        for j, z in enumerate(Z):
            e3 += M.exc(x, z)
            u = M.op(x, z)
            e4 += M.exc(x, u)
            B[j] = M.op(x, u)
        an = np.fromiter((isn[a] for a in A), dtype=bool, count=nY)
        bn = np.fromiter((isn[b] for b in B), dtype=bool, count=nZ)
        xb = np.fromiter((L[b] for b in B), dtype=np.int64, count=nZ)
        pbv = np.fromiter((isn[b] and M.pB(L[b], R[b]) for b in B), dtype=bool, count=nZ)
        keys, kidx = {}, np.zeros(nZ, dtype=np.int64)
        for j in range(nZ):
            if bn[j]:
                v = int(xb[j])
                kidx[j] = keys.setdefault(v, len(keys))
        kvals = sorted(keys, key=keys.get)
        sbv = np.zeros((nY, max(1, len(kvals))), dtype=bool)
        for i in range(nY):
            a = int(A[i])
            if isn[a]:
                for k, v in enumerate(kvals):
                    sbv[i, k] = M.sB(L[a], v, R[a])
        excm = an[:, None] & bn[None, :] & sbv[:, kidx] & pbv[None, :]
        ok = excm & (xb == x)[None, :]          # exceptional: result = left(B)
        if isn[x]:                              # free: result = <A,B>
            ok |= (~excm) & (A == L[x])[:, None] & (B == R[x])[None, :]
        nf = int((~ok).sum())
        C["triples"] += nY * nZ
        C["yx_exc"] += e1 * nZ; C["y_yx_exc"] += e2 * nZ
        C["xz_exc"] += e3 * nY; C["x_xz_exc"] += e4 * nY
        C["both_inner_exc"] += e1 * e3
        C["outer_exc"] += int(excm.sum())
        C["fail"] += nf
        if nf and len(fails) < 10:
            ii, jj = np.nonzero(~ok)
            for i, j in list(zip(ii, jj))[:10]:
                fails.append((x, Y[i], Z[j]))


# ---------------------------------------------------------------- adversarial
def closure_from_seeds(M, seeds, rounds, cap, rng):
    """closure of seeds under <,> and * ; the last round is subsampled to keep |D|<=cap
    (all elements of earlier rounds are kept)."""
    D = list(dict.fromkeys(seeds))
    for k in range(rounds):
        cur = list(D)
        new = []
        for a in cur:
            for b in cur:
                new.append(M.node(a, b)); new.append(M.op(a, b))
        new = [t for t in dict.fromkeys(new) if t not in set(cur)]
        if k == rounds - 1 and len(cur) + len(new) > cap:
            new = rng.sample(new, cap - len(cur))
        D = cur + new
    return D


def adversarial(out, rng):
    M = Magma(3)
    p, q, r = M.atoms
    small = enumerate_trees(M, 2)  # 3 atoms, <=2 pairings
    fails = []
    res = {}

    # ADV-1: forced inner exceptions (y*x and/or x*z exceptional), all 2^3 witness modes,
    # parameters drawn from small trees and from previously built exceptional pieces.
    C1 = new_counters()
    pool = list(small)
    trip = []
    for _ in range(4000):
        y1, x1, x2, z2 = (rng.choice(pool) for _ in range(4))
        for mw in (0, 1):
            for mu in (0, 1):
                for mv in (0, 1):
                    w1 = M.node(y1, x1) if mw == 0 else M.op(y1, x1)
                    u1 = M.node(x1, x2) if mu == 0 else M.op(x1, x2)   # serves as <x1,z1> and <y2,x2>
                    u2 = M.node(x2, z2) if mv == 0 else M.op(x2, z2)
                    y = M.node(y1, w1); x = M.node(x1, u1); z = M.node(x2, u2)
                    assert M.exc(y, x) and M.exc(x, z), "construction should force exceptions"
                    trip.append((x, y, z))
                    trip.append((x, y, rng.choice(pool)))       # only y*x forced
                    trip.append((x, rng.choice(pool), z))       # only x*z forced
                    if rng.random() < 0.05:
                        pool.extend([x, y, z])                  # nest exceptional pieces
    law_scalar(M, trip, C1, fails)
    res["ADV1_forced_inner_exc"] = C1

    # ADV-2: attacks on y*(y*x) and x*(x*z): choose pieces satisfying as many of the
    # conditions for exc(y, y*x) as possible (w1 targets x2 = left(left(x)), etc.).
    C2 = new_counters()
    trip = []
    for _ in range(6000):
        y1, x2, z3, z1, t = (rng.choice(pool) for _ in range(5))
        u2s = [M.node(x2, z3), M.op(x2, z3)]
        for u2 in u2s:
            x1 = M.node(x2, u2)
            w1s = [M.node(y1, x1), M.op(y1, x1), M.node(y1, x2), M.op(y1, x2), x1, x2, t]
            u1s = [M.node(x1, z1), M.op(x1, z1), M.node(x1, x1), t]
            for w1 in w1s:
                y = M.node(y1, w1)
                for u1 in u1s:
                    x = M.node(x1, u1)
                    trip.append((x, y, rng.choice(pool)))
                    # mirrored attack on x*(x*z): x plays role of y, z of x
                    trip.append((y, rng.choice(pool), x))
    law_scalar(M, trip, C2, fails)
    res["ADV2_attack_inner"] = C2

    # ADV-3: x,y,z built from one another: all triples of closure(seeds) under <,> and *.
    C3 = new_counters()
    a1 = M.node(p, M.node(p, q)); b1 = M.node(q, M.node(q, p))          # a1*b1 exceptional
    seedsets = [(p, q), (p, p), (a1, b1), (b1, a1), (M.node(p, q), q), (a1, q),
                (M.node(p, p), M.node(p, M.node(p, p)))]
    sizes = []
    for s, t in seedsets:
        D = closure_from_seeds(M, [s, t], 3, 400, rng)
        sizes.append(len(D))
        law_block(M, D, D, D, C3, fails)
    res["ADV3_built_from_each_other"] = dict(C3, closure_sizes=sizes)

    # ADV-4: random term closure (deep, exception-rich elements), random triples + block.
    C4 = new_counters()
    pool4 = list(M.atoms)
    while len(pool4) < 3000:
        a, b = rng.choice(pool4), rng.choice(pool4)
        k = rng.random()
        if k < 0.3:
            t = M.op(a, b)
        elif k < 0.5:
            t = M.node(a, b)
        elif k < 0.7:
            t = M.op(a, M.op(a, b))
        elif k < 0.85:   # an exceptional pair built from a,b
            t = M.node(a, M.node(a, b)) if rng.random() < 0.5 else M.node(b, M.op(b, a))
        else:
            t = M.op(M.op(a, M.op(a, b)), M.op(b, M.op(b, a)))
        if M.sz[t] <= 61:
            pool4.append(t)
    pool4 = list(dict.fromkeys(pool4))
    trip = [(rng.choice(pool4), rng.choice(pool4), rng.choice(pool4)) for _ in range(300000)]
    # dependent triples: y, z derived from x
    for _ in range(100000):
        x = rng.choice(pool4); s = rng.choice(pool4)
        y = rng.choice([M.node(x, s), M.op(x, s), M.op(s, x), M.node(s, x), x, M.op(x, x)])
        z = rng.choice([M.node(y, x), M.op(y, x), M.op(x, y), y, x, M.node(x, M.node(x, y))])
        trip.append((x, y, z))
        trip.append((y, x, z)); trip.append((z, y, x))
    law_scalar(M, trip, C4, fails)
    sub = rng.sample(pool4, 300)
    law_block(M, sub, sub, sub, C4, fails)
    res["ADV4_random_term_closure"] = dict(C4, pool=len(pool4), max_size=max(M.sz[t] for t in pool4))

    out["adv"] = res
    out["adv_fails"] = [tuple(M.show(v) for v in f) for f in fails]


def main():
    out = {}
    rng = random.Random(21714)
    T0 = time.time()

    t = time.time(); section1(out); print("sec1", out["sec1"], flush=True)
    section1b(out); print("sec1b", out["sec1b_literal_law_le2"], flush=True)

    # Section 2: cross-validate vectorised vs scalar on all triples, 2 atoms, <=3 pairings
    M = Magma(2)
    T3 = enumerate_trees(M, 3)
    Cs, Cv, fs, fv = new_counters(), new_counters(), [], []
    law_scalar(M, ((x, y, z) for x in T3 for y in T3 for z in T3), Cs, fs)
    law_block(M, T3, T3, T3, Cv, fv)
    out["sec2_scalar_le3"] = Cs; out["sec2_vector_le3"] = Cv
    print("sec2", Cs, Cv, flush=True)

    # Section 3: exhaustive, 2 atoms, <=4 pairings (550 trees, 166,375,000 triples)
    t = time.time()
    M = Magma(2)
    T4 = enumerate_trees(M, 4)
    C, f = new_counters(), []
    law_block(M, T4, T4, T4, C, f)
    out["sec3_2atoms_le4"] = dict(C, trees=len(T4), secs=round(time.time() - t, 1),
                                  fails=[tuple(M.show(v) for v in x) for x in f])
    print("sec3", out["sec3_2atoms_le4"], flush=True)

    # Section 4: exhaustive, 3 atoms, <=3 pairings (471 trees)
    t = time.time()
    M = Magma(3)
    T3b = enumerate_trees(M, 3)
    C, f = new_counters(), []
    law_block(M, T3b, T3b, T3b, C, f)
    out["sec4_3atoms_le3"] = dict(C, trees=len(T3b), secs=round(time.time() - t, 1),
                                  fails=[tuple(M.show(v) for v in x) for x in f])
    print("sec4", out["sec4_3atoms_le3"], flush=True)

    # Section 5: adversarial
    t = time.time(); adversarial(out, rng)
    print("sec5", out["adv"], out["adv_fails"], round(time.time() - t, 1), flush=True)
    print("TOTAL secs", round(time.time() - T0, 1))


if __name__ == "__main__":
    main()
