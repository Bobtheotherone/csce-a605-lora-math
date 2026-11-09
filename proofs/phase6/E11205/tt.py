"""Trace-tree magma for E11205:  x = y*((y*(x*y))*(z*y)).

Trees: atoms are small ints (0,1,2,...); a pair <l,r> is the Python 2-tuple (l, r).

Least fixed point (spec):
  S(a,b,o) iff o = <a,b> or C(a,b,o)
  C(a,b,o) iff exists x,y,z,w,u: a=y, b=<<y,w>,u>, o=x, S(x,y,w), S(z,y,u)
  a.b = the unique o with C(a,b,o) if one exists, else <a,b>.

Two independent evaluators of the least fixed point:
  (R) recursive decision procedure, recursion on the SECOND argument (C(a,b,.) only
      queries S(.,a,.) and a is a proper subtree of b = <<a,w>,u>), so it terminates
      and, by well-founded induction on |b|, decides exactly the least fixed point.
  (F) naive Kleene / forward chaining of the inductive rules on a finite
      subtree-closed universe U (no candidate reasoning at all).
"""
import sys
from functools import lru_cache
from collections import defaultdict

sys.setrecursionlimit(1 << 16)

ATOM_NAMES = "abcdefgh"


def show(t):
    if type(t) is not tuple:
        return ATOM_NAMES[t] if t < len(ATOM_NAMES) else "a%d" % t
    return "<" + show(t[0]) + "," + show(t[1]) + ">"


def npairs(t):
    n, st = 0, [t]
    while st:
        s = st.pop()
        if type(s) is tuple:
            n += 1
            st.append(s[0])
            st.append(s[1])
    return n


def subtrees(t):
    """all subtrees including t itself (as a list, unique by equality)"""
    out, seen, st = [], set(), [t]
    while st:
        s = st.pop()
        if s in seen:
            continue
        seen.add(s)
        out.append(s)
        if type(s) is tuple:
            st.append(s[0])
            st.append(s[1])
    return out


def proper_subtree(s, t):
    return type(t) is tuple and any(s == v for v in subtrees(t[0]) + subtrees(t[1]))


# ---------------------------------------------------------------- (R) recursive procedure
@lru_cache(maxsize=None)
def C(a, b, o):
    """C(a,b,o) iff b=<<a,w>,u> and S(o,a,w) and exists z S(z,a,u)."""
    if type(b) is not tuple:
        return False
    bl = b[0]
    if type(bl) is not tuple or bl[0] != a:
        return False
    w, u = bl[1], b[1]
    return S(o, a, w) and exS(a, u)


def S(x, y, w):
    return (type(w) is tuple and w[0] == x and w[1] == y) or C(x, y, w)


@lru_cache(maxsize=None)
def exS(y, u):
    """exists z with S(z,y,u).  Free: u=<z,y> (z=u.left).  C(z,y,u) needs y=<<z,_>,_> (z=y.left.left)."""
    if type(u) is tuple and u[1] == y:
        return True
    if type(y) is tuple and type(y[0]) is tuple:
        return C(y[0][0], y, u)
    return False


@lru_cache(maxsize=None)
def findO(a, w):
    """tuple of all o with S(o,a,w): o=w.left if w=<o,a>; o=a.left.left if C(o,a,w)."""
    outs = []
    if type(w) is tuple and w[1] == a:
        outs.append(w[0])
    if type(a) is tuple and type(a[0]) is tuple and C(a[0][0], a, w):
        if not any(a[0][0] == v for v in outs):
            outs.append(a[0][0])
    return tuple(outs)


class FunctionalityViolation(Exception):
    pass


def c_outputs(a, b):
    """set of all o with C(a,b,o) (complete by the candidate argument in findO)."""
    if type(b) is not tuple:
        return ()
    bl = b[0]
    if type(bl) is not tuple or bl[0] != a:
        return ()
    if not exS(a, b[1]):
        return ()
    return findO(a, bl[1])


def op(a, b):
    if type(b) is tuple:
        bl = b[0]
        if type(bl) is tuple and bl[0] == a and exS(a, b[1]):
            outs = findO(a, bl[1])
            if len(outs) > 1:
                raise FunctionalityViolation((a, b, outs))
            if outs:
                return outs[0]
    return (a, b)


def is_exc(a, b, r):
    """r = op(a,b); exceptional iff r is not the free pair (a,b)."""
    return not (type(r) is tuple and r[0] == a and r[1] == b)


def clear_caches():
    C.cache_clear()
    exS.cache_clear()
    findO.cache_clear()


# ---------------------------------------------------------------- enumeration
def levels_by_pairs(N, k):
    levels = [list(range(k))]
    for n in range(1, N + 1):
        lev = []
        for i in range(n):
            for l in levels[i]:
                for r in levels[n - 1 - i]:
                    lev.append((l, r))
        levels.append(lev)
    return levels


def trees_upto(N, k):
    out = []
    for lev in levels_by_pairs(N, k):
        out.extend(lev)
    return out


# ---------------------------------------------------------------- (F) forward chaining
def fc_lfp(U):
    """Kleene iteration of the rules restricted to a subtree-closed universe U.
    Returns Cfacts[(a,b)] = set of o, number of rounds, and phantom info."""
    Sidx = defaultdict(set)  # (second, output) -> set(first)   i.e. S(first, second, output)
    for t in U:
        if type(t) is tuple:
            Sidx[(t[1], t)].add(t[0])  # free S(x,y,<x,y>)
    shapes = [b for b in U if type(b) is tuple and type(b[0]) is tuple]
    Cf = defaultdict(set)
    rounds = 0
    while True:
        rounds += 1
        new = []
        for b in shapes:
            (y, w), u = b
            if Sidx.get((y, u)):  # some z with S(z,y,u)
                for x in Sidx.get((y, w), ()):
                    if x not in Cf[(y, b)]:
                        new.append((y, b, x))
        if not new:
            break
        for (y, b, x) in new:
            Cf[(y, b)].add(x)
        for (y, b, x) in new:
            Sidx[(b, x)].add(y)  # C(y,b,x) gives S(y,b,x)
    return {k: v for k, v in Cf.items() if v}, rounds, Sidx
