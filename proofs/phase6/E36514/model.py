"""Independent implementation of the 'trace-tree magma' for law E36514.

Trees are hash-consed integers.  Atom ids have L[t] == -1 and R[t] == atom label.
Pair ids have L[t], R[t] = child ids.

S(a,b,o) iff o = <a,b> or C(a,b,o)
C(a,b,o) iff a = <<w,y>,u>, b = y, o = x, S(y,x,w), S(x,z,u) for some z.
a.b = the unique o with C(a,b,o), else <a,b>.
"""
import sys

sys.setrecursionlimit(1_000_000)

NONE = -1
L = []        # left child id, -1 for atoms
R = []        # right child id, or atom label for atoms
SZ = []       # number of nodes
PAIRS = {}
ATOMS = {}
MEMO = {}
STATS = {"mixed_candidates": 0}


def atom(i):
    t = ATOMS.get(i)
    if t is None:
        t = len(L)
        L.append(-1); R.append(i); SZ.append(1)
        ATOMS[i] = t
    return t


def mk(l, r):
    key = (l, r)
    t = PAIRS.get(key)
    if t is None:
        t = len(L)
        L.append(l); R.append(r); SZ.append(SZ[l] + SZ[r] + 1)
        PAIRS[key] = t
    return t


def is_atom(t):
    return L[t] < 0


def show(t):
    if L[t] < 0:
        return "abcdefghijklmnop"[R[t]] if R[t] < 16 else "a%d" % R[t]
    return "<" + show(L[t]) + "," + show(R[t]) + ">"


def subtrees(t, acc=None):
    if acc is None:
        acc = set()
    stack = [t]
    while stack:
        s = stack.pop()
        if s in acc:
            continue
        acc.add(s)
        if L[s] >= 0:
            stack.append(L[s]); stack.append(R[s])
    return acc


# ---------------------------------------------------------------- fast algorithm
def prod(a, b):
    """Unique o with C(a,b,o), or NONE.  Memoised; recursion only on proper subtrees of a."""
    key = (a, b)
    r = MEMO.get(key)
    if r is not None:
        return r
    r = prod_core(L[a], R[a], b) if L[a] >= 0 else NONE
    MEMO[key] = r
    return r


def prod_core(la, u, b):
    """prod(<la,u>, b) without needing the pair <la,u> to exist."""
    if L[la] < 0:
        return NONE
    w = L[la]
    y = R[la]
    if y != b:
        return NONE
    x = NONE
    # free branch of S(y,x,w):  w = <y,x>
    if L[w] == y:
        x = R[w]
    # exceptional branch of S(y,x,w):  C(y,x,w) needs y = <<W,x>,U>
    ly = L[y]
    if ly >= 0 and L[ly] >= 0:
        q = R[ly]
        if prod(y, q) == w:
            if x != NONE:
                STATS["mixed_candidates"] += 1
                raise AssertionError("both free and exceptional candidates for S(y,.,w): y=%s w=%s"
                                     % (show(y), show(w)))
            x = q
    if x == NONE:
        return NONE
    # exists z with S(x,z,u): free u = <x,z>
    if L[u] == x:
        return x
    # exceptional: C(x,z,u) needs x = <<W,z>,U>
    lx = L[x]
    if lx >= 0 and L[lx] >= 0:
        if prod(x, R[lx]) == u:
            return x
    return NONE


def op(a, b):
    r = prod(a, b)
    return r if r != NONE else mk(a, b)


# ---------------------------------------------------------------- naive independent decider
NMEMO = {}


def C_naive_set(a, b):
    """All o with C(a,b,o), by brute-force search of witnesses over subtrees(a).
    (Witnesses x,z always lie in subtrees(a); w,y,u are read off a.)"""
    key = (a, b)
    if key in NMEMO:
        return NMEMO[key]
    res = set()
    if L[a] >= 0 and L[L[a]] >= 0:
        w, y, u = L[L[a]], R[L[a]], R[a]
        if y == b:
            subs = subtrees(a)
            for x in subs:
                if S_naive(y, x, w):
                    if any(S_naive(x, z, u) for z in subs):
                        res.add(x)
    NMEMO[key] = frozenset(res)
    return NMEMO[key]


def S_naive(p, q, r):
    if L[r] == p and R[r] == q:
        return True
    return r in C_naive_set(p, q)


def op_naive(a, b):
    s = C_naive_set(a, b)
    if len(s) > 1:
        raise AssertionError("C not functional at a=%s b=%s: %s" % (show(a), show(b), [show(o) for o in s]))
    if s:
        return next(iter(s))
    return mk(a, b)


# ---------------------------------------------------------------- least fixed point by saturation
def lfp(U):
    """Least fixed point of the S/C rules restricted to a subtree-closed universe U.
    Returns the set of C facts (a,b,o) with a in U."""
    Uset = set(U)
    Sr = {r: set() for r in Uset}
    for r in Uset:
        if L[r] >= 0:
            Sr[r].add((L[r], R[r]))
    Cf = set()
    cands = [a for a in Uset if L[a] >= 0 and L[L[a]] >= 0]
    changed = True
    rounds = 0
    while changed:
        changed = False
        rounds += 1
        for a in cands:
            w, y, u = L[L[a]], R[L[a]], R[a]
            for (p, x) in list(Sr[w]):
                if p != y:
                    continue
                if any(p2 == x for (p2, _z) in Sr[u]):
                    if (a, y, x) not in Cf:
                        assert x in Uset
                        Cf.add((a, y, x))
                        Sr[x].add((a, y))
                        changed = True
    return Cf, rounds


def all_trees(n_atoms, max_pairs):
    by_n = [[atom(i) for i in range(n_atoms)]]
    for n in range(1, max_pairs + 1):
        cur = []
        for i in range(n):
            j = n - 1 - i
            for l in by_n[i]:
                for r in by_n[j]:
                    cur.append(mk(l, r))
        by_n.append(cur)
    return by_n
