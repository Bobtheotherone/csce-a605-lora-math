"""Independent verification of the trace-tree magma for E11280:  x = y*((y*(z*y))*(x*y)).

Trees are hash-consed integers.  Atoms are ids 0..natoms-1; L[t] = R[t] = -1 for atoms.
Three implementations of the relations:
  * Cr/Sr/Er   : recursive decision procedure (well-founded on size of the 2nd argument)
  * numpy_lfp  : brute-force Kleene iteration of the S/C rules over a finite subtree-closed set U
                 (witness z ranges over ALL of U, outputs o over ALL of U)
  * lfp_C      : set-based Kleene iteration over the subtree closure of the operands (per product)
"""
import sys, os, time, random
from collections import Counter

L = []; R = []; NP = []; IDX = {}


def init_store(natoms):
    del L[:]; del R[:]; del NP[:]; IDX.clear()
    L.extend([-1] * natoms); R.extend([-1] * natoms); NP.extend([0] * natoms)


def pair(a, b):
    t = IDX.get((a, b))
    if t is None:
        t = len(L); L.append(a); R.append(b); NP.append(NP[a] + NP[b] + 1); IDX[(a, b)] = t
    return t


def show(t):
    if L[t] < 0:
        return "abcdefgh"[t]
    return "<" + show(L[t]) + "," + show(R[t]) + ">"


# ---------------------------------------------------------------- recursive decision procedure
def Cr(a, b, o):
    """C(a,b,o) <=> b = <<a,w>,u>  and  (exists z. S(z,a,w))  and  S(o,a,u)."""
    Lb = L[b]
    if Lb < 0 or L[Lb] != a:
        return False
    return Er(a, R[Lb]) and Sr(o, a, R[b])


def Sr(p, q, r):
    """S(p,q,r) <=> r = <p,q>  or  C(p,q,r)."""
    if L[r] == p and R[r] == q:
        return True
    return Cr(p, q, r)


def Er(a, w):
    """exists z. S(z,a,w).  w=<z,a> for z=L[w]; or C(z,a,w), which forces z = left-left child of a."""
    if L[w] >= 0 and R[w] == a:
        return True
    La = L[a]
    if La < 0:
        return False
    z0 = L[La]
    if z0 < 0:
        return False
    return Cr(z0, a, w)


def cands_split(a, bl, u):
    """All o with C(a, <bl,u>, o) (the pair <bl,u> need not be interned)."""
    if L[bl] != a:
        return ()
    if not Er(a, R[bl]):
        return ()
    res = []
    if L[u] >= 0 and R[u] == a:          # S(o,a,u) via u = <o,a>
        res.append(L[u])
    La = L[a]                              # S(o,a,u) via C(o,a,u) forces o = left-left of a
    if La >= 0:
        o2 = L[La]
        if o2 >= 0 and o2 not in res and Cr(o2, a, u):
            res.append(o2)
    return res


def cands(a, b):
    Lb = L[b]
    if Lb < 0:
        return ()
    return cands_split(a, Lb, R[b])


class FunctionalityViolation(Exception):
    pass


def mul(a, b):
    c = cands(a, b)
    if c:
        if len(c) > 1:
            raise FunctionalityViolation((a, b, c))
        return c[0], True
    return pair(a, b), False


def depthC(a, b, o):
    """Nesting depth of the C-derivation of C(a,b,o) (assumed true)."""
    Lb = L[b]; w = R[Lb]; u = R[b]
    dS = 0 if (L[u] == o and R[u] == a) else depthC(o, a, u)
    if L[w] >= 0 and R[w] == a:
        dE = 0
    else:
        dE = depthC(L[L[a]], a, w)
    return 1 + max(dS, dE)


# ---------------------------------------------------------------- set-based Kleene LFP on a closure
def closure(roots):
    seen = set(); st = list(roots)
    while st:
        t = st.pop()
        if t in seen:
            continue
        seen.add(t)
        if L[t] >= 0:
            st.append(L[t]); st.append(R[t])
    return seen


def lfp_C(cl):
    """Least fixed point of the rules restricted to the subtree-closed set cl.
    Rule: C(y,<<y,w>,u>,x) if S(z,y,w) for some z and S(x,y,u);  S(a,b,o) if o=<a,b> or C(a,b,o).
    Any witness z for S(z,y,w) with w in cl lies in cl (z=L[w] or z=left-left of y), so the
    restriction is exact.  Returns the set of C-triples."""
    shapes = []
    for b in cl:
        Lb = L[b]
        if Lb >= 0 and L[Lb] >= 0:
            shapes.append((L[Lb], b, R[Lb], R[b]))
    C = set(); by23 = {}
    changed = True
    while changed:
        changed = False
        for (a, b, w, u) in shapes:
            Ew = (L[w] >= 0 and R[w] == a) or bool(by23.get((a, w)))
            if not Ew:
                continue
            os_ = set(by23.get((a, u), ()))
            if L[u] >= 0 and R[u] == a:
                os_.add(L[u])
            for o in os_:
                if (a, b, o) not in C:
                    C.add((a, b, o)); by23.setdefault((b, o), set()).add(a); changed = True
    return C


def mul_lfp(a, b):
    C = lfp_C(closure((a, b)))
    os_ = [o for (a2, b2, o) in C if a2 == a and b2 == b]
    if len(os_) > 1:
        raise FunctionalityViolation(("lfp", a, b, os_))
    if os_:
        return os_[0], True
    return pair(a, b), False


# ---------------------------------------------------------------- universes
def build_U(natoms, maxp):
    by = [list(range(natoms))]
    for n in range(1, maxp + 1):
        cur = []
        for i in range(n):
            for l in by[i]:
                for r in by[n - 1 - i]:
                    cur.append(pair(l, r))
        by.append(cur)
    return [t for lst in by for t in lst]


# ---------------------------------------------------------------- numpy brute-force LFP over U
def numpy_lfp(U):
    import numpy as np
    n = len(U); pos = {t: i for i, t in enumerate(U)}
    FP = np.full((n, n), -1, dtype=np.int32)   # FP[i,j] = index of <U[i],U[j]> if in U
    for i, a in enumerate(U):
        for j, b in enumerate(U):
            t = IDX.get((a, b))
            if t is not None and t in pos:
                FP[i, j] = pos[t]
    A = []; B = []; W = []; UU = []
    for j, b in enumerate(U):
        Lb = L[b]
        if Lb >= 0 and L[Lb] >= 0:
            A.append(pos[L[Lb]]); B.append(j); W.append(pos[R[Lb]]); UU.append(pos[R[b]])
    A = np.array(A); B = np.array(B); W = np.array(W); UU = np.array(UU)
    Efree = np.zeros((n, n), bool)               # exists z in U: <z,a> = w
    zz, aa = np.nonzero(FP >= 0)
    Efree[aa, FP[zz, aa]] = True
    C = np.zeros((n, n, n), bool)                # C[a,b,o]
    it = 0
    while True:
        it += 1
        E = Efree | C.any(axis=0)                # E[a,w] = exists z in U. S(z,a,w)
        Sm = (FP[:, A] == UU[None, :]) | C[:, A, UU]   # Sm[o,m] = S(o, A[m], UU[m])
        newC = np.zeros_like(C)
        newC[A, B, :] = E[A, W][:, None] & Sm.T
        if np.array_equal(newC, C):
            break
        C = newC
    return C, it, (A, B, W, UU), pos


# ---------------------------------------------------------------- law evaluation for one triple
def law_eval(x, y, z, mulf=mul):
    w, e1 = mulf(z, y)
    u, e2 = mulf(x, y)
    p, e3 = mulf(y, w)
    q, e4 = mulf(p, u)
    r, e5 = mulf(y, q)
    return r == x, (e1, e2, e3, e4, e5), (w, u, p, q, r)
