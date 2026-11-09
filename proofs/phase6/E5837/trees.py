"""Trace-tree magma for E5837: x = y*(x*(y*((z*y)*y))).

Two independent evaluators of the least fixed point:
  * FastModel    -- closed-form characterisation (derived by hand, see report)
  * GenericModel -- literal goal-directed evaluation of the clauses as stated
                    (candidates found by unification with rule heads; cycles are
                    detected and raise, so a returned answer is the unique = least
                    fixed point value).
Clause-2 variants:
  'R3'     corrected clause:  S(P,Q,P) & S(P,Q,P) & S(h3,<Q,P>,Q) => C(Q,Q,h3),
           P=<h3,h4>, Q=<P,<P,h5>>
  'pasted' originally pasted premises S(<<h3,<h4,h5>>,<h4,h5>>,<h4,h5>,<h4,h5>) (x2)
           & S(h3,<Q,P>,Q) => C(Q,Q,h3)
  'none'   no clause 2 (clause 1 only)
"""
import sys
sys.setrecursionlimit(1000000)


class Store:
    """Hash-consed binary trees. id -> (L,R); atoms have L = R = -1."""

    def __init__(self, natoms=2):
        self.L, self.R, self.SZ = [], [], []
        self.pid = {}
        self.atoms = []
        for _ in range(natoms):
            self.new_atom()

    def new_atom(self):
        i = len(self.L)
        self.L.append(-1); self.R.append(-1); self.SZ.append(0)
        self.atoms.append(i)
        return i

    def mk(self, a, b):
        k = (a, b)
        i = self.pid.get(k)
        if i is None:
            i = len(self.L)
            self.L.append(a); self.R.append(b)
            self.SZ.append(self.SZ[a] + self.SZ[b] + 1)
            self.pid[k] = i
        return i

    def show(self, t):
        if self.L[t] < 0:
            return 'ab'[t] if t < 2 else 'c%d' % t
        return '<%s,%s>' % (self.show(self.L[t]), self.show(self.R[t]))

    def by_size(self, maxn):
        """All trees over the atoms with <= maxn pairings, grouped by size."""
        lev = [list(self.atoms)]
        for n in range(1, maxn + 1):
            cur = []
            for i in range(n):
                for a in lev[i]:
                    for b in lev[n - 1 - i]:
                        cur.append(self.mk(a, b))
            lev.append(cur)
        return lev


class FastModel:
    """Closed form:  h in E(y)  <=>  exists z,h1. S(z,y,h1) & S(h1,y,h)
         E(y) = { <p,y> : p in H1(y) }  u  { u : y = <u,<u,h''>>, h'' in E(u) }
         H1(y) = { <z,y> } u { left(y) : right(y) = <z,h'>, h' in E(z) }
                           u { left(left(y)) : y special }          (R3 only)
         special(y) <=> y = <<p,q>,<<p,q>,r>> with q in E(p), r in E(<p,q>)
       a*b = left(b)        if b = <o,<a,h>> with h in E(a)       (clause 1)
           = left(left(a))  if a = b and a special                (clause 2, R3)
           = <a,b>          otherwise
    """

    def __init__(self, st, clause2=True):
        self.st = st
        self.clause2 = clause2
        self.memoE = {}
        self.memoSp = {}

    def inE(self, h, y):
        key = (h, y)
        r = self.memoE.get(key)
        if r is not None:
            return r
        L, R = self.st.L, self.st.R
        res = False
        if L[h] >= 0 and R[h] == y:                       # h = <p,y>, need p in H1(y)
            p = L[h]
            if L[p] >= 0 and R[p] == y:                   # p = <z,y>
                res = True
            elif L[y] >= 0 and p == L[y] and L[R[y]] >= 0 and self.inE(R[R[y]], L[R[y]]):
                res = True                                # p = left(y), right(y)=<z,h'>, h' in E(z)
            elif (self.clause2 and L[y] >= 0 and L[L[y]] >= 0 and p == L[L[y]]
                  and self.special(y)):
                res = True                                # p = left(left(y)), y special
        if (not res and L[y] >= 0 and L[R[y]] >= 0 and L[R[y]] == L[y] and h == L[y]
                and self.inE(R[R[y]], L[y])):
            res = True                                    # y = <u,<u,h''>>, h = u
        self.memoE[key] = res
        return res

    def special(self, y):
        r = self.memoSp.get(y)
        if r is not None:
            return r
        L, R = self.st.L, self.st.R
        res = False
        if L[y] >= 0:
            P, Ry = L[y], R[y]
            if L[P] >= 0 and L[Ry] >= 0 and L[Ry] == P:
                res = self.inE(R[P], L[P]) and self.inE(R[Ry], P)
        self.memoSp[y] = res
        return res

    def op(self, a, b):
        """returns (a*b, tag) with tag 0 = free, 1 = clause 1, 2 = clause 2"""
        L, R = self.st.L, self.st.R
        if L[b] >= 0:
            rb = R[b]
            if L[rb] >= 0 and L[rb] == a and self.inE(R[rb], a):
                return L[b], 1
        if self.clause2 and a == b and self.special(a):
            return L[L[a]], 2
        return self.st.mk(a, b), 0

    def law(self, x, y, z):
        h1, t1 = self.op(z, y)
        h2, t2 = self.op(h1, y)
        h3, t3 = self.op(y, h2)
        h4, t4 = self.op(x, h3)
        r, t5 = self.op(y, h4)
        return r == x, (t1, t2, t3, t4, t5), (h1, h2, h3, h4, r)

    def E_samples(self, y, zs):
        """Elements of E(y): realised values ((z*y)*y) plus the structural ones."""
        L, R = self.st.L, self.st.R
        out = set()
        for z in zs:
            h1, _ = self.op(z, y)
            h2, _ = self.op(h1, y)
            out.add(h2)
            out.add(self.st.mk(self.st.mk(z, y), y))
        if L[y] >= 0:
            out.add(self.st.mk(L[y], y))
            if L[L[y]] >= 0:
                out.add(self.st.mk(L[L[y]], y))
            out.add(L[y])
        return [h for h in out if self.inE(h, y)]


class Cycle(Exception):
    pass


class GenericModel:
    """Literal least-fixed-point evaluation of S and C by goal-directed search."""

    def __init__(self, st, variant='R3'):
        assert variant in ('R3', 'pasted', 'none')
        self.st = st
        self.variant = variant
        self.memo = {}
        self.active = set()
        self.c2_fired = 0

    def S(self, a, b, o):
        L, R = self.st.L, self.st.R
        if L[o] >= 0 and L[o] == a and R[o] == b:
            return True
        return self.C(a, b, o)

    def C(self, a, b, o):
        key = (a, b, o)
        r = self.memo.get(key)
        if r is not None:
            return r
        if key in self.active:
            raise Cycle(key)
        self.active.add(key)
        res = self.clause1(a, b, o) or self.clause2(a, b, o)
        self.active.discard(key)
        self.memo[key] = res
        return res

    def first_cands(self, b, o):
        """every a for which some rule head can produce S(a,b,o)"""
        L, R = self.st.L, self.st.R
        c = {b}                                           # clause-2 head C(Q,Q,h3): a = b
        if L[o] >= 0 and R[o] == b:
            c.add(L[o])                                   # free:  o = <a,b>
        if L[b] >= 0 and L[b] == o and L[R[b]] >= 0:
            c.add(L[R[b]])                                # clause-1 head C(y,<x,<y,h2>>,x)
        return c

    def clause1(self, a, b, o):
        # head C(y, <x,<y,h2>>, x)  with  S(z,y,h1) & S(h1,y,h2)
        L, R = self.st.L, self.st.R
        if L[b] < 0 or L[b] != o:
            return False
        rb = R[b]
        if L[rb] < 0 or L[rb] != a:
            return False
        y, h2 = a, R[rb]
        for h1 in self.first_cands(y, h2):
            if not self.S(h1, y, h2):
                continue
            for z in self.first_cands(y, h1):
                if self.S(z, y, h1):
                    return True
        return False

    def clause2(self, a, b, o):
        if self.variant == 'none' or a != b:
            return False
        L, R, mk = self.st.L, self.st.R, self.st.mk
        Q = a
        if L[Q] < 0:
            return False
        P, RQ = L[Q], R[Q]
        if L[P] < 0 or L[RQ] < 0 or L[RQ] != P:
            return False
        h3, h4, h5 = L[P], R[P], R[RQ]
        if o != h3:
            return False
        if self.variant == 'R3':
            prem12 = self.S(P, Q, P)
        else:   # 'pasted'
            B = mk(h4, h5)
            D = mk(mk(h3, B), B)
            prem12 = self.S(D, B, B)
        ok = prem12 and prem12 and self.S(h3, mk(Q, P), Q)
        if ok:
            self.c2_fired += 1
        return ok

    def op(self, a, b):
        L = self.st.L
        cands = set()
        if L[b] >= 0:
            cands.add(L[b])                               # clause-1 output = left(b)
        if a == b and L[a] >= 0 and L[L[a]] >= 0:
            cands.add(L[L[a]])                            # clause-2 output = left(left(a))
        outs = [o for o in cands if self.C(a, b, o)]
        if len(outs) > 1:
            raise RuntimeError('C not functional at %r' % ((a, b),))
        if outs:
            return outs[0]
        return self.st.mk(a, b)

    def law(self, x, y, z):
        h1 = self.op(z, y); h2 = self.op(h1, y); h3 = self.op(y, h2)
        h4 = self.op(x, h3); r = self.op(y, h4)
        return r == x, (h1, h2, h3, h4, r)
