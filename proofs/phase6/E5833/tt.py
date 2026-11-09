"""Trace-tree magma for E5833:  x = y*(x*(y*((z*x)*y))).

Independent implementation from the spec.
Trees: atoms are Python ints >= 0, pairs are 2-tuples (l, r).

LFP spec:
  S(a,b,o)  iff  o = <a,b>  or  C(a,b,o)
  C(a,b,o)  iff  exists x,y,z,w,u: a=y, b=<x,<y,u>>, o=x, S(z,x,w), S(w,y,u)
Operation: a.b = o if C(a,b,o), else <a,b>.

Algorithm (recursion on size of the second argument b):
  C(a,b,o) forces b = <o,<a,u>>, so o = left(b) is unique.
  exc(a,b) := C(a, b, left(b)).
  The witnesses are forced:  S(w,a,u)  ->  u=<w,a> (w=left(u))  or  a=<u,<w,_>> (w=left(right(a)))
                             S(z,o,w)  ->  w=<z,o> (z=left(w))  or  o=<w,<z,_>> (z=left(right(o)))
  and the recursive calls exc(w,a), exc(z,o) have second argument a or o, proper subtrees of b.
"""
import sys

sys.setrecursionlimit(100000)


def is_pair(t):
    return type(t) is tuple


def npairs(t):
    """number of pairings (internal nodes)"""
    if type(t) is tuple:
        return 1 + npairs(t[0]) + npairs(t[1])
    return 0


_memo = {}


def exc(a, b):
    """True iff C(a, b, left(b)) holds in the least fixed point."""
    if type(b) is not tuple:
        return False
    o, rb = b
    if type(rb) is not tuple:
        return False
    a2, u = rb
    if a2 != a:
        return False
    key = b  # a is determined by b (a = left(right(b)))
    r = _memo.get(key)
    if r is not None:
        return r
    res = False
    # candidate 1: S(w,a,u) via free product u = <w,a>
    if type(u) is tuple and u[1] == a and V(o, u[0]):
        res = True
    # candidate 2: S(w,a,u) via C(w,a,u): a = <u,<w,_>>
    if not res and type(a) is tuple and type(a[1]) is tuple and a[0] == u:
        w = a[1][0]
        if exc(w, a) and V(o, w):
            res = True
    _memo[key] = res
    return res


def V(o, w):
    """exists z: S(z, o, w)"""
    if type(w) is tuple and w[1] == o:  # w = <z,o>
        return True
    if type(o) is tuple and type(o[1]) is tuple and o[0] == w:  # C(z,o,w) with z = left(right(o))
        if exc(o[1][0], o):
            return True
    return False


def op(a, b):
    if type(b) is tuple:
        rb = b[1]
        if type(rb) is tuple and rb[0] == a and exc(a, b):
            return b[0]
    return (a, b)


def svals(a, b):
    """all o with S(a,b,o)"""
    out = [(a, b)]
    if exc(a, b):
        out.append(b[0])
    return out


def trees_by_n(atoms, max_pairs):
    by = {0: list(atoms)}
    for n in range(1, max_pairs + 1):
        lst = []
        for k in range(n):
            for l in by[k]:
                for r in by[n - 1 - k]:
                    lst.append((l, r))
        by[n] = lst
    return by


def all_trees(atoms, max_pairs):
    by = trees_by_n(atoms, max_pairs)
    out = []
    for n in range(max_pairs + 1):
        out.extend(by[n])
    return out


def law_eval(x, y, z):
    """returns (t == x, flags) where flags = 5-bit mask of which products were exceptional"""
    p = op(z, x)
    q = op(p, y)
    r = op(y, q)
    s = op(x, r)
    t = op(y, s)
    f = 0
    if not (type(p) is tuple and p[0] is z and p[1] is x):
        f |= 1
    if not (type(q) is tuple and q[0] is p and q[1] is y):
        f |= 2
    if not (type(r) is tuple and r[0] is y and r[1] is q):
        f |= 4
    if not (type(s) is tuple and s[0] is x and s[1] is r):
        f |= 8
    if not (type(t) is tuple and t[0] is y and t[1] is s):
        f |= 16
    return t == x, f
