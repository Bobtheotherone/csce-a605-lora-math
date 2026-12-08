"""F1 (swarm 2026-11-20): the mathematics of the mask construction -- decision procedures and a theory-guided order.

Theorems and full proofs: research/swarm_20261120/F1.md.  This module implements them.  It has its own unifier, its
own pattern construction (cross-checked against protected.phase6.clause6.mask_clause by program text) and never calls
clause6 for a verdict (clause6 is only the object of comparison).

Setting (clause6 docstring).  Carrier T: finite binary trees over >= 2 atoms, free pairing <a,b>.  One clause
    K_M :  AND_{u in M} S(r(u0), r(u1), h_u)  =>  C(r(t0), r(t1), x)          (law L: x = t, t = t0*t1)
where M (the mask) is a set of non-root inner nodes of t, numbered 0..n-1 in post-order (clause6.internal_nodes order),
and r(u) is u's term with every active node v replaced by its output variable h_v.  C is the least relation closed
under K_M, S(a,b,o) <=> o = <a,b> or C(a,b,o), and a.b = o if C(a,b,o) else <a,b>.

Verdicts on (L, M):
  canfire_k(M)  sound over-approximation of the nodes that fire for some assignment (Theorem 3 of F1.md);
  VALID         K_M is functional (Lemma 2: x visible in the head; else the search of Theorem 5) and canfire_k(M)
                contains no inactive node  ==>  (T, .) is a nontrivial model of L (Theorem 4: covering);
  FATAL         an exposed inactive node whose raw overlap collapses to a non-instance of the head (Theorem 6)
                ==>  K_M is not a model of L; an explicit counterexample assignment is returned.
Every "unknown" (search budget spent) counts against VALID and against FATAL: both verdicts stay sound.

  python -m p8.masktheory selftest
  python -m p8.masktheory explain                    accepted candidate masks (targets): run8s/swarm/F1/explain_*.jsonl
  python -m p8.masktheory dev --split train ...      dev-law confusion matrix vs clause6.check_law (resumable)
  python -m p8.masktheory order ...                  theory-guided mask order vs the Trace-Tree order on dev laws
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

sys.setrecursionlimit(20000)

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "F1"
SUBJ_H = 100          # subject-side output variables h_v = SUBJ_H + v
COPY = 1000           # clause copy j uses variables COPY*j + v (base clause variables are < 100)
WILD = 10_000_000     # wildcard variables (Theorem 7)


# ====================================================================== terms (own code)
def is_var(t):
    return type(t) is int


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if type(t) is int:
        acc.add(t)
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


def walk(t, s):
    while type(t) is int and t in s:
        t = s[t]
    return t


def resolve(t, s):
    t = walk(t, s)
    if type(t) is int:
        return t
    return (resolve(t[0], s), resolve(t[1], s))


def occurs(v, t, s):
    stack = [t]
    while stack:
        u = walk(stack.pop(), s)
        if type(u) is int:
            if u == v:
                return True
        else:
            stack.append(u[0])
            stack.append(u[1])
    return False


def unify(a, b, s):
    """Most general extension of the triangular substitution s with a = b over finite trees (occurs check), or None.
    s is not modified (new bindings go to an overlay; s is copied only on success)."""
    new = {}

    def w(t):
        while type(t) is int:
            if t in new:
                t = new[t]
            elif t in s:
                t = s[t]
            else:
                break
        return t

    def occ(v, t):
        st = [t]
        while st:
            u = w(st.pop())
            if type(u) is int:
                if u == v:
                    return True
            else:
                st.append(u[0])
                st.append(u[1])
        return False
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        x, y = w(x), w(y)
        if x is y or x == y:
            continue
        if type(x) is int:
            if occ(x, y):
                return None
            new[x] = y
        elif type(y) is int:
            if occ(y, x):
                return None
            new[y] = x
        else:
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))
    if not new:
        return s
    out = dict(s)
    out.update(new)
    return out


def match(p, t, th):
    """One-way matching of pattern p against ground-or-symbolic t (variables of t are constants); extends th or None."""
    if type(p) is int:
        if p in th:
            return th if th[p] == t else None
        th[p] = t
        return th
    if type(t) is int or type(t) is str:
        return None
    if match(p[0], t[0], th) is None:
        return None
    return match(p[1], t[1], th)


def shift(t, k):
    return t + k if type(t) is int else (shift(t[0], k), shift(t[1], k))


def size(t):
    return 1 if type(t) is not tuple else 1 + size(t[0]) + size(t[1])


# ====================================================================== the law's shape and the mask clause
class Shape:
    """Inner nodes of t in post-order (children before parents; root last): kids[i] = (lref, rref), a ref being
    ('v', var) or ('n', node).  Non-root nodes are 0..n-1 (n = root)."""

    def __init__(self, law):
        x, t = law
        assert is_var(x) and not is_var(t), "law must have the shape x = T"
        self.law, self.x, self.t = law, x, t
        self.kids, self.term = [], []

        def post(u):
            if type(u) is int:
                return ("v", u)
            a = post(u[0])
            b = post(u[1])
            self.kids.append((a, b))
            self.term.append(u)
            return ("n", len(self.kids) - 1)
        post(t)
        self.root = len(self.kids) - 1
        self.n = self.root
        self.nv = 1 + max(tvars(t) | {x})
        assert self.nv + self.n < SUBJ_H, "law too large for the variable layout"
        self.parent = {}
        self.below = []
        for i, (a, b) in enumerate(self.kids):
            bl = set()
            for c in (a, b):
                if c[0] == "n":
                    self.parent[c[1]] = i
                    bl.add(c[1])
                    bl |= self.below[c[1]]
            self.below.append(bl)

    def ancestors(self, i):
        """strict ancestors of node i, root excluded"""
        out = []
        while i in self.parent and self.parent[i] != self.root:
            i = self.parent[i]
            out.append(i)
        return out

    def exposed(self, i, M):
        return not any(a in M for a in self.ancestors(i))


class MaskClause:
    """K_M with base variables: law variables 0..nv-1, h_u = nv + rank of u in M (post-order), as clause6.mask_clause."""

    def __init__(self, shape: Shape, M):
        self.shape, self.M = shape, frozenset(M)
        hv, nxt = {}, shape.nv
        for i in sorted(self.M):
            hv[i] = nxt
            nxt += 1
        self.hv = hv

        def r(ref):
            kind, i = ref
            if kind == "v":
                return i
            if i in self.M:
                return hv[i]
            a, b = shape.kids[i]
            return (r(a), r(b))
        self.r = r
        self.prem = [(r(shape.kids[i][0]), r(shape.kids[i][1]), hv[i]) for i in sorted(self.M)]
        a, b = shape.kids[shape.root]
        self.head = (r(a), r(b), shape.x)
        self.x_visible = shape.x in tvars((self.head[0], self.head[1]))

    def copy(self, j):
        k = COPY * j
        return ((shift(self.head[0], k), shift(self.head[1], k), shift(self.head[2], k)),
                [(shift(p, k), shift(q, k), shift(h, k)) for p, q, h in self.prem])

    def show(self):
        names = "xyzwuv"
        nv = self.shape.nv
        hn = {}

        def nm(v):
            if v < nv:
                return names[v]
            if v not in hn:
                hn[v] = f"h{len(hn) + 1}"
            return hn[v]

        def s(u):
            return nm(u) if type(u) is int else f"<{s(u[0])},{s(u[1])}>"
        prem = " & ".join(f"S({s(p)},{s(q)},{s(h)})" for p, q, h in self.prem)
        return (prem + " => " if prem else "=> ") + f"C({s(self.head[0])},{s(self.head[1])},{s(self.head[2])})"


def bits_of(M, n):
    return "".join("1" if i in M else "0" for i in range(n))


def set_of(bits):
    return frozenset(i for i, c in enumerate(bits) if c == "1")


# ====================================================================== bounded search over S-atoms (Theorems 3, 5)
class Budget(Exception):
    pass


class Searcher:
    """Case analysis of S-atoms: S(p,q,h) holds iff h = <p,q> (raw) or C(p,q,h); C(p,q,h) holds iff some copy of K_M
    has head (p,q,h) and its premises hold (exceptional; premises kept down to depth d, dropped below: an
    over-approximation).  Unification is exact over finite trees."""

    EMBED_CAP = 300       # back-link match attempts per search node (giving up = no back-link: sound)

    def __init__(self, mc: MaskClause, budget=400000, backlinks=True):
        self.mc, self.budget, self.backlinks = mc, budget, backlinks
        self.steps = 0        # work units: search nodes + option evaluations + back-link match attempts
        self.j = 1
        self.closed_by_backlink = 0

    def fresh_copy(self):
        self.j += 1
        return self.mc.copy(self.j)

    def _tick(self, n=1):
        self.steps += n
        if self.steps > self.budget:
            raise Budget()

    def _reduce(self, goals, s, keep=()):
        """resolve goals; drop pure outputs (an S-atom whose output is a variable occurring nowhere else is satisfied
        by the raw choice without constraining anything else)."""
        R = [(resolve(p, s), resolve(q, s), resolve(h, s), d) for p, q, h, d in goals]
        cnt = Counter()
        for p, q, h, _ in R:
            for t in (p, q, h):
                for v in _vlist(t):
                    cnt[v] += 1
        for t in keep:
            for v in _vlist(resolve(t, s)):
                cnt[v] += 2
        return [g for g in R if not (type(g[2]) is int and cnt[g[2]] == 1)]

    def _options(self, g, s):
        self._tick()
        p, q, h, d = g
        out = []
        s1 = unify(h, (p, q), s)
        if s1 is not None:
            out.append((s1, []))
        head, prem = self.fresh_copy()
        s2 = unify((p, (q, h)), (head[0], (head[1], head[2])), s)
        if s2 is not None:
            out.append((s2, [(a, b, c, d - 1) for a, b, c in prem] if d > 0 else []))
        return out

    def _pick(self, R, s):
        best = None
        for i, g in enumerate(R):
            opts = self._options(g, s)
            if not opts:
                return i, []
            if best is None or len(opts) < len(best[1]):
                best = (i, opts)
                if len(opts) == 1:
                    break
        return best

    def sat(self, goals, s, anc=()):
        """a substitution under which the goals may hold (over-approximation), or None if they are refuted.
        Back-links (Theorem 3(c)): a goal that contains an instance of an ancestor goal on its path is closed."""
        self._tick()
        R = self._reduce(goals, s)
        if not R:
            return s
        if self.backlinks:
            atoms = [(p, q, h) for p, q, h, _ in R]
            box = [self.EMBED_CAP]
            try:
                for A in reversed(anc):                  # nearest ancestors first
                    if len(A) <= len(atoms) and embeds(A, atoms, box):
                        self.closed_by_backlink += 1
                        self._tick(self.EMBED_CAP - box[0])
                        return None
            except EmbedCap:
                pass
            self._tick(self.EMBED_CAP - max(box[0], 0))
            anc = anc + (atoms,)
        i, opts = self._pick(R, s)
        rest = R[:i] + R[i + 1:]
        for s2, extra in opts:
            r = self.sat(rest + extra, s2, anc)
            if r is not None:
                return r
        return None

    def split(self, goals, s, o1, o2):
        """True iff some branch keeps the outputs o1, o2 apart until its goals are exhausted (functionality NOT shown)."""
        self._tick()
        if resolve(o1, s) == resolve(o2, s):
            return False
        R = self._reduce(goals, s, keep=(o1, o2))
        if not R:
            return True
        i, opts = self._pick(R, s)
        rest = R[:i] + R[i + 1:]
        return any(self.split(rest + extra, s2, o1, o2) for s2, extra in opts)


def _vlist(t):
    if type(t) is int:
        return [t]
    return _vlist(t[0]) + _vlist(t[1])


class EmbedCap(Exception):
    pass


def embeds(A, G, box, th=None, used=frozenset()):
    """is there rho with rho(A) a sub-multiset of G (distinct atoms of A to distinct atoms of G)?  One-way matching;
    the variables of G are constants.  box[0] = remaining match attempts; EmbedCap when spent."""
    if not A:
        return True
    a = A[0]
    for j, g in enumerate(G):
        if j in used:
            continue
        box[0] -= 1
        if box[0] < 0:
            raise EmbedCap()
        t2 = match((a[0], (a[1], a[2])), (g[0], (g[1], g[2])), dict(th or {}))
        if t2 is not None and embeds(A[1:], G, box, t2, used | {j}):
            return True
    return False


# ====================================================================== the analysis of one mask
def functional(mc: MaskClause, k=2, budget=400000):
    """Lemma 2 (x visible) or Theorem 5 (two copies, case analysis).  Returns 'visible', 'proved' or 'unknown'/'no'."""
    if mc.x_visible:
        return "visible"
    sr = Searcher(mc, budget)
    (h1, p1) = mc.copy(1)
    sr.j = 2
    (h2, p2) = mc.copy(2)
    sr.j = 3
    s = unify((h1[0], h1[1]), (h2[0], h2[1]), {})
    if s is None:                                   # cannot happen (two copies of one head always unify)
        return "proved"
    goals = [(a, b, c, k) for a, b, c in p1 + p2]
    try:
        return "no" if sr.split(goals, s, h1[2], h2[2]) else "proved"
    except Budget:
        return "unknown"


def canfire(mc: MaskClause, k=2, budget=400000, backlinks=True):
    """Theorem 3: bottom-up over the non-root nodes.  A node that cannot fire keeps its free pattern; a node that can
    fire is represented by its output variable h_v (= SUBJ_H + v) with the side condition S(Q(v0), Q(v1), h_v).
    Returns (canfire set, unknown set, info per node)."""
    sh = mc.shape
    Q, G = {}, {}
    fire, unknown, info = set(), set(), {}

    def val(ref):
        return ref[1] if ref[0] == "v" else Q[ref[1]]

    def cons(ref):
        return [] if ref[0] == "v" else G[ref[1]]
    for i in range(sh.n):
        a, b = sh.kids[i]
        P = (val(a), val(b))
        Gi = cons(a) + cons(b)
        (hd, prem) = mc.copy(1)
        s = unify(P, (hd[0], hd[1]), {})
        f = False
        if s is None:
            info[i] = "no-overlap"
        else:
            sr = Searcher(mc, budget, backlinks)
            goals = [(p, q, h, k) for p, q, h in Gi] + [(p, q, h, k) for p, q, h in prem]
            try:
                f = sr.sat(goals, s) is not None
                info[i] = "may-fire" if f else "refuted"
            except Budget:
                f = True
                unknown.add(i)
                info[i] = "unknown"
            info["work"] = info.get("work", 0) + sr.steps
            info["backlinks"] = info.get("backlinks", 0) + sr.closed_by_backlink
        if f:
            fire.add(i)
            Q[i] = SUBJ_H + i
            G[i] = Gi + [(P[0], P[1], SUBJ_H + i)]
        else:
            Q[i] = P
            G[i] = Gi
    return fire, unknown, info


UNK = "?"


def fatal(mc: MaskClause, fire):
    """Theorem 6 (sufficient condition for failure).  Let u be an inactive node with no active strict ancestor
    (exposed), no canfire node strictly below it and none strictly above it (root excluded).  If the raw head
    (t0', t1') of a renamed copy of the law unifies with u's free pattern by mu, sigma = injective atom grounding of mu,
    the collapsed value c = sigma(mu(x')) is not an instance of r_M(u), and the partially known value of the root
    (free pairs along every non-canfire node, c at u, unknown at other canfire nodes) differs from sigma(x) at a
    known position, then the law fails at sigma.  Returns (node, sigma, c) or None."""
    sh = mc.shape
    x = sh.x
    t0c, t1c = shift(sh.t[0], COPY), shift(sh.t[1], COPY)
    xc = x + COPY
    for u in range(sh.n):
        if u in mc.M or not sh.exposed(u, mc.M):
            continue
        if sh.below[u] & fire or any(a in fire for a in sh.ancestors(u)):
            continue
        s = unify((t0c, t1c), sh.term[u], {})
        if s is None:
            continue

        def gr(t):
            return _ground(resolve(t, s))
        coll = gr(xc)
        if match(mc.r(("n", u)), coll, {}) is not None:
            continue
        sigma = {v: gr(v) for v in range(sh.nv)}

        def known(ref):
            kind, i = ref
            if kind == "v":
                return sigma[i]
            if i == u:
                return coll
            if i in fire:
                return UNK
            a, b = sh.kids[i]
            return (known(a), known(b))
        a, b = sh.kids[sh.root]
        if _differs((known(a), known(b)), sigma[x]):
            return u, sigma, coll
    return None


def _ground(t):
    if type(t) is int:
        return f"a{t}"
    return (_ground(t[0]), _ground(t[1]))


def _differs(k, s):
    """k: partially known ground tree (UNK = unknown subtree); s: ground tree.  True iff they differ at a known place."""
    if k == UNK:
        return False
    if type(k) is str or type(s) is str:
        return k != s if (type(k) is str and type(s) is str) else True
    return _differs(k[0], s[0]) or _differs(k[1], s[1])


def analyze(law, M, k=2, budget=400000, want_fatal=True, backlinks=True):
    """Full verdict for the mask clause K_M of the (oriented) law."""
    sh = law if isinstance(law, Shape) else Shape(law)
    mc = MaskClause(sh, M)
    t0 = time.perf_counter()
    fn = functional(mc, k, budget)
    fire, unk, info = canfire(mc, k, budget, backlinks)
    inactive_fire = sorted(i for i in fire if i not in mc.M)
    valid = fn in ("visible", "proved") and not inactive_fire
    fat = None
    if want_fatal and fn in ("visible", "proved") and not valid:
        fat = fatal(mc, fire)
    return {"valid": valid, "functional": fn, "canfire": sorted(fire), "inactive_canfire": inactive_fire,
            "unknown": sorted(unk), "fatal": None if fat is None else {"node": fat[0], "collapse": _show(fat[2]),
                                                                       "sigma": {_vn(v): _show(t) for v, t in fat[1].items()}},
            "x_visible": mc.x_visible, "secs": round(time.perf_counter() - t0, 5),
            "work": info.get("work", 0), "backlinks": info.get("backlinks", 0),
            "depth1_overlap": depth1_overlaps(mc)}


def depth1_overlaps(mc: MaskClause):
    """inactive nodes whose FREE pattern unifies with the head (depth-1 overlap, premises ignored)"""
    sh = mc.shape
    (hd, _) = mc.copy(1)
    return [u for u in range(sh.n) if u not in mc.M and unify(sh.term[u], (hd[0], hd[1]), {}) is not None]


def _vn(v):
    return "xyzwuv"[v] if v < 6 else f"v{v}"


def _show(t):
    return t if type(t) is str else (f"v{t}" if type(t) is int else f"<{_show(t[0])},{_show(t[1])}>")


# ====================================================================== Theorem 7: the wildcard abstraction, least closed mask
def fire_wild(sh: Shape, M):
    """over-approximation of the firing set ignoring premises: wildcards at possibly-firing nodes"""
    mc = MaskClause(sh, M)
    (hd, _) = mc.copy(1)
    H = (hd[0], hd[1])
    A, fire, w = {}, set(), [WILD]

    def val(ref):
        return ref[1] if ref[0] == "v" else A[ref[1]]
    for i in range(sh.n):
        a, b = sh.kids[i]
        P = (val(a), val(b))
        if unify(P, H, {}) is not None:
            fire.add(i)
            w[0] += 1
            A[i] = w[0]
        else:
            A[i] = P
    return fire


def least_closed_mask(sh: Shape):
    """the least M with fire_wild(M) <= M (Theorem 7); monotone iteration from the empty mask"""
    M = frozenset()
    while True:
        F = fire_wild(sh, M)
        if F <= M:
            return M
        M = M | F


def closure_mask(sh: Shape, k=2, budget=400000, max_rounds=None):
    """the premise-aware analogue: M <- M u canfire_k(M) from the empty mask (not monotone, so a heuristic first guess);
    stops at a closed mask, or when x would be hidden behind active nodes."""
    M = frozenset()
    for _ in range(max_rounds or sh.n + 1):
        mc = MaskClause(sh, M)
        fire, _, _ = canfire(mc, k, budget)
        if fire <= M:
            return M
        M = M | fire
    return M


# ====================================================================== mask recovery from program text
def recover_mask(oriented_law, program_text):
    """the mask of a single-clause mask program of the oriented law, or None; verified by re-printing."""
    from protected.phase6 import clausedsl6 as D
    sh = Shape(oriented_law)
    try:
        prog = D.parse_program(program_text, D.nvars(oriented_law))
    except Exception:
        return None
    if len(prog) != 1:
        return None
    c = prog[0]
    byh = {}
    for p, q, h in c.prem:
        if not is_var(h) or h < sh.nv or h in byh:
            return None
        byh[h] = (p, q)
    M, used = set(), set()

    def walk_ref(ref, pat):
        kind, i = ref
        if kind == "v":
            return pat == i
        if is_var(pat):
            if pat not in byh or pat in used:
                return False
            used.add(pat)
            M.add(i)
            p, q = byh[pat]
            a, b = sh.kids[i]
            return walk_ref(a, p) and walk_ref(b, q)
        a, b = sh.kids[i]
        return walk_ref(a, pat[0]) and walk_ref(b, pat[1])
    a, b = sh.kids[sh.root]
    if not (walk_ref(a, c.head[0]) and walk_ref(b, c.head[1]) and c.head[2] == sh.x and used == set(byh)):
        return None
    mine = MaskClause(sh, M).show()
    if mine != D.show_program(prog, D.nvars(oriented_law)):
        return None
    return frozenset(M)


def same_as_clause6(oriented_law, M):
    """cross-check of the construction: our K_M prints exactly as clause6.mask_clause"""
    from protected.phase6 import clause6 as C6, clausedsl6 as D
    sh = Shape(oriented_law)
    return MaskClause(sh, M).show() == D.show_program([C6.mask_clause(oriented_law, set(M))], D.nvars(oriented_law))


# ====================================================================== provenance helpers
def held_out(law_text):
    from protected.phase5.terms5 import class_key, parse_law
    return hashlib.sha256(str(class_key(parse_law(law_text))).encode()).hexdigest()[0] in "0123"


def code_sha():
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def orient(law_text, o):
    from protected.phase5.terms5 import dual, parse_law
    L = parse_law(law_text)
    return L if o == "L" else dual(L)


# ====================================================================== CLI: selftest
def cmd_selftest(a):
    from protected.phase5.terms5 import parse_law
    from protected.phase6 import clause6 as C6
    ok = True
    # 1. construction agrees with clause6.mask_clause on every mask of a few laws
    for txt in ("x = y*((x*(y*x))*(z*z))", "x = y*(y*(((z*y)*(x*x))*y))", "x = (((y*(y*z))*y)*((x*x)*x))*y"):
        L = parse_law(txt)
        n = len(C6.internal_nodes(L[1])) - 1
        for r in range(n + 1):
            for m in combinations(range(n), r):
                if not same_as_clause6(L, set(m)):
                    print("construction mismatch", txt, m)
                    ok = False
    # 2. recovery round trip
    L = parse_law("x = y*(y*(((z*y)*(x*x))*y))")
    M = recover_mask(L, "S(z,y,h1) & S(<h1,<x,x>>,y,h2) => C(y,<y,h2>,x)")
    print("recovered", M, "bits", bits_of(M, Shape(L).n))
    ok &= M is not None
    # 3. a law with a trivially non-overlapping head: x = (y*z)*x has... (inner node y*z: head (<y',z'>, x') vs y*z)
    for txt in ("x = (y*z)*x", "x = y*(x*z)", "x = (x*y)*z"):
        L = parse_law(txt)
        sh = Shape(L)
        for r in range(sh.n + 1):
            for m in combinations(range(sh.n), r):
                res = analyze(sh, set(m))
                c6 = C6.check_law(L, [C6.mask_clause(L, set(m))])[0]
                print(f"  {txt:22s} mask {bits_of(set(m), sh.n)} valid={res['valid']!s:5s} fatal={res['fatal'] is not None!s:5s} "
                      f"check_law={c6} canfire={res['canfire']}")
                if res["valid"] and not c6:
                    print("    (criterion yes, check_law no)")
                if res["fatal"] and c6:
                    print("    !!! FATAL but check_law accepts")
                    ok = False
    print("selftest", "OK" if ok else "FAILED")
    return 0 if ok else 1


# ====================================================================== CLI: explain (accepted candidate masks)
CANDIDATE_FILES = ["runs8/sweep/clause.jsonl", "runs8/sweep/budget_probe.jsonl", "runs8/clause/open_probe.jsonl",
                   "runs8/clause/r10_s0_vet.jsonl"]


def load_candidates(files=CANDIDATE_FILES):
    rows = []
    for f in files:
        txt = (LAB / f).read_text()
        if f.endswith(".json"):                       # rows_clause.json: [{prompt, target, law}]
            lines = [json.dumps({"id": r["law"], "law": r["law"], "program": r["target"], "kind": "row"})
                     for r in json.loads(txt)]
        else:
            lines = txt.splitlines()
        for line in lines:
            r = json.loads(line)
            if not r.get("program"):
                continue
            if "accepted" in r and not r["accepted"]:
                continue
            if "check_law" in r and not r["check_law"][0]:
                continue
            o = {"law": "L", "dual": "D"}.get(r.get("orientation"), None)
            rows.append({"file": f, "id": r["id"], "law": r["law"], "o": o, "program": r["program"],
                         "kind": r.get("kind", r.get("by"))})
    return rows


def cmd_explain(a):
    from protected.phase5.terms5 import class_key, parse_law
    OUT.mkdir(parents=True, exist_ok=True)
    files = a.files or CANDIDATE_FILES
    rows = load_candidates(files)
    of = OUT / f"explain_{a.tag}.jsonl"
    prov = {"what": "F1 criterion on accepted candidate masks (no checker call, no target-specific setting)",
            "files": {f: hashlib.sha256((LAB / f).read_bytes()).hexdigest() for f in files},
            "masktheory_sha256": code_sha(), "k": a.k, "budget": a.budget, "started": now()}
    (OUT / f"explain_{a.tag}_prov.json").write_text(json.dumps(prov, indent=1))
    n = 0
    with of.open("w") as fh:
        for r in rows:
            rec = dict(r)
            got = None
            for o in ([r["o"]] if r["o"] else ["L", "D"]):
                L = orient(r["law"], o)
                M = recover_mask(L, r["program"])
                if M is not None:
                    got = (o, L, M)
                    break
            if got is None:
                rec["mask"] = None
                rec["note"] = "not a single mask clause of the law or its dual"
            else:
                o, L, M = got
                sh = Shape(L)
                rec["mask"] = f"{o}:{bits_of(M, sh.n)}"
                rec["n"] = sh.n
                rec["class"] = str(class_key(parse_law(r["law"])))
                for k in sorted(set([0, 1, a.k])):
                    res = analyze(sh, M, k=k, budget=a.budget)
                    rec[f"k{k}"] = res
                rec[f"k{a.k}nb"] = analyze(sh, M, k=a.k, budget=a.budget, backlinks=False)
                rec["least_closed_wild"] = bits_of(least_closed_mask(sh), sh.n)
            fh.write(json.dumps(rec) + "\n")
            n += 1
    print(f"{n} rows -> {of}")
    summarize_explain(of)
    return 0


def summarize_explain(of):
    rows = [json.loads(l) for l in Path(of).read_text().splitlines()]
    ks = sorted({int(k[1:]) for r in rows for k in r if k.startswith("k") and k[1:].isdigit()})
    print(f"rows {len(rows)}; single-mask rows {sum(r['mask'] is not None for r in rows)}")
    for f in sorted({r['file'] for r in rows}):
        sub = [r for r in rows if r["file"] == f and r["mask"]]
        line = f"  {f}: masks {len(sub)}"
        for k in ks:
            line += f" | k{k} VALID {sum(r[f'k{k}']['valid'] for r in sub)}"
        line += f" | FATAL(k{ks[-1]}) {sum(r[f'k{ks[-1]}']['fatal'] is not None for r in sub)}"
        nb = f"k{ks[-1]}nb"
        if sub and nb in sub[0]:
            line += f" | {nb} (no back-links) VALID {sum(r[nb]['valid'] for r in sub)}"
        print(line)
    # dedupe by (class, mask)
    seen = {}
    for r in rows:
        if r["mask"]:
            seen.setdefault((r["law"], r["mask"]), r)
    u = list(seen.values())
    k = ks[-1]
    print(f"distinct (law, mask): {len(u)}; VALID at k{k}: {sum(r[f'k{k}']['valid'] for r in u)}; "
          f"x visible {sum(r[f'k{k}']['x_visible'] for r in u)}; functional proved without visibility "
          f"{sum(r[f'k{k}']['functional'] == 'proved' for r in u)}")
    why = Counter()
    for r in u:
        res = r[f"k{k}"]
        if res["valid"]:
            why["valid"] += 1
        elif res["functional"] not in ("visible", "proved"):
            why["functionality " + res["functional"]] += 1
        else:
            why["inactive node may fire (%s)" % ("unknown" if set(res["inactive_canfire"]) & set(res["unknown"]) else "search")] += 1
    print("  reasons:", dict(why))


# ====================================================================== CLI: dev (confusion matrix vs check_law)
def dev_one(law_text, k_list, budget, mb, out_fh=None, orientations=("L", "D"), with_check=True):
    from protected.phase6 import clause6 as C6
    from protected.phase6 import clausedsl6 as D
    for o in orientations:
        L = orient(law_text, o)
        if not D.x_ok(L):
            continue
        sh = Shape(L)
        for r in range(sh.n + 1):
            for m in combinations(range(sh.n), r):
                M = frozenset(m)
                rec = {"law": law_text, "mask": f"{o}:{bits_of(M, sh.n)}", "n": sh.n, "size": len(M)}
                for k in k_list:
                    rec[f"k{k}"] = analyze(sh, M, k=k, budget=budget)
                if with_check:
                    t0 = time.perf_counter()
                    try:
                        ok, why = C6.check_law(L, [C6.mask_clause(L, set(M))], max_branches=mb, depth=2)
                    except RecursionError:
                        ok, why = False, "recursion"
                    rec["check_law"] = [bool(ok), str(why)[:80]]
                    rec["check_secs"] = round(time.perf_counter() - t0, 4)
                line = json.dumps(rec)
                if out_fh is None:
                    print("REC " + line, flush=True)
                else:
                    out_fh.write(line + "\n")


def cmd_devone(a):
    dev_one(a.law, [int(x) for x in a.ks.split(",")], a.budget, a.mb, with_check=not a.no_check)
    return 0


def _on_ac():
    try:
        from p8 import common as K
        return K.on_ac()
    except Exception:
        return True


def dev_laws_for(split, status, which, limit, seed):
    import random
    from p8 import common as K
    laws = [t for _, t in K.dev_laws(split, (status,))]
    if which == "heldout":
        laws = [t for t in laws if held_out(t)]
    elif which == "dev":
        laws = [t for t in laws if not held_out(t)]
    random.Random(seed).shuffle(laws)
    return laws[:limit] if limit else laws


def cmd_dev(a):
    """per law a child process with a wall-clock limit; one JSON line per mask; resumable"""
    OUT.mkdir(parents=True, exist_ok=True)
    of = OUT / f"dev_{a.tag}.jsonl"
    laws = dev_laws_for(a.split, a.status, a.which, a.limit, a.seed)
    done = set()
    if of.exists():
        for l in of.read_text().splitlines():
            done.add(json.loads(l)["law"])
    prov = {"what": "F1 criterion vs clause6.check_law on every mask of non-target dev laws", "split": a.split,
            "status": a.status, "which": a.which, "limit": a.limit, "seed": a.seed, "ks": a.ks, "budget": a.budget,
            "max_branches": a.mb, "wall": a.wall, "masktheory_sha256": code_sha(), "started": now(),
            "laws": len(laws)}
    (OUT / f"dev_{a.tag}_prov.json").write_text(json.dumps(prov, indent=1))
    todo = [t for t in laws if t not in done]
    print(f"{now()} dev {a.tag}: {len(todo)} laws to run ({len(done)} done)", flush=True)
    from concurrent.futures import ThreadPoolExecutor
    env = dict(os.environ)

    def one(t):
        args = [sys.executable, "-m", "p8.masktheory", "devone", "--law", t, "--ks", a.ks, "--budget", str(a.budget),
                "--mb", str(a.mb)] + (["--no-check"] if a.no_check else [])
        recs, killed = [], False
        try:
            r = subprocess.run(args, capture_output=True, text=True, timeout=a.wall, cwd=LAB, env=env)
            outp = r.stdout
        except subprocess.TimeoutExpired as e:
            outp = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
            killed = True
        for l in outp.splitlines():
            if l.startswith("REC "):
                recs.append(json.loads(l[4:]))
        return t, recs, killed

    with ThreadPoolExecutor(a.workers) as ex, of.open("a") as fh:
        for i, (t, recs, killed) in enumerate(ex.map(one, todo)):
            if killed:
                recs.append({"law": t, "mask": None, "killed": True, "masks_done": len(recs)})
            if not recs:
                recs.append({"law": t, "mask": None, "empty": True})
            for rec in recs:
                fh.write(json.dumps(rec) + "\n")
            fh.flush()
            if (i + 1) % 10 == 0:
                print(f"{now()}   {i + 1}/{len(todo)}", flush=True)
                if not _on_ac():
                    print("on battery: stopping (resumable)", flush=True)
                    return 2
    print(f"{now()} dev {a.tag} finished", flush=True)
    return 0


# ====================================================================== theory-guided order (section 9.6)
def baseline_order(law_text):
    """the Trace-Tree / phase-6 order of p8.variants.greedy's mask phase: orientation L then D, masks by size, then
    lexicographic (itertools.combinations)"""
    from protected.phase6 import clausedsl6 as D
    out = []
    for o in ("L", "D"):
        L = orient(law_text, o)
        if not D.x_ok(L):
            continue
        n = Shape(L).n
        for r in range(n + 1):
            for m in combinations(range(n), r):
                out.append(f"{o}:{bits_of(set(m), n)}")
    return out


def theory_key(res, size_, o_idx, pos):
    """tier 0: VALID (a theorem says it is a model); tier 1: open, fewest inactive canfire nodes first;
    tier 2: FATAL (a theorem says it is not a model): never sent to a checker"""
    if res["valid"]:
        return (0, size_, 0, o_idx, pos)
    if res["fatal"] is not None:
        return (2, 0, 0, o_idx, pos)
    return (1, len(res["inactive_canfire"]), size_, o_idx, pos)


def theory_order_from(recs, kk="k2"):
    """recs: the stored dev records of one law (one per mask, with the analysis under key kk); returns
    (ordered masks to send to the checker, masks skipped as FATAL)"""
    base = {m: i for i, m in enumerate(baseline_order(recs[0]["law"]))}
    keyed = []
    for r in recs:
        o = r["mask"][0]
        keyed.append((theory_key(r[kk], r["size"], "LD".index(o), base[r["mask"]]), r["mask"]))
    keyed.sort()
    send = [m for k_, m in keyed if k_[0] < 2]
    skip = [m for k_, m in keyed if k_[0] == 2]
    return send, skip


def theory_order(law_text, k=2, budget=400000):
    """the live version (computes the analysis of every mask of both orientations)"""
    from protected.phase6 import clausedsl6 as D
    recs = []
    for o in ("L", "D"):
        L = orient(law_text, o)
        if not D.x_ok(L):
            continue
        sh = Shape(L)
        for r in range(sh.n + 1):
            for m in combinations(range(sh.n), r):
                recs.append({"law": law_text, "mask": f"{o}:{bits_of(set(m), sh.n)}", "size": r,
                             "k2": analyze(sh, set(m), k=k, budget=budget)})
    return theory_order_from(recs)


def load_dev(tags):
    rows = []
    for tg in tags:
        p = OUT / f"dev_{tg}.jsonl"
        if p.exists():
            rows += [json.loads(l) for l in p.read_text().splitlines()]
    by = {}
    bad = set()
    for r in rows:
        if r.get("mask") is None:
            bad.add(r["law"])
            continue
        by.setdefault(r["law"], {})[r["mask"]] = r
    return by, bad


def classify_failure(r, kk="k2"):
    res = r[kk]
    if res["valid"]:
        return "VALID"
    if res["fatal"] is not None:
        return "FATAL"
    if res["functional"] not in ("visible", "proved"):
        return "F-func"
    u = res["inactive_canfire"][0]
    o, bits = r["mask"].split(":")
    L = orient(r["law"], o)
    sh = Shape(L)
    M = set_of(bits)
    if not sh.exposed(u, M):
        return "F-hidden"
    if u in res["depth1_overlap"]:
        return "F-exposed-d1"
    return "F-exposed-cascade"


def cmd_summary(a):
    by, bad = load_dev(a.tags.split(","))
    kk = f"k{a.k}"
    laws = sorted(by)
    complete = [l for l in laws if l not in bad and len(by[l]) == len(baseline_order(l))]
    print(f"laws with records {len(laws)}; complete {len(complete)}; killed/partial {len(bad)}")
    cm = Counter()
    fails = Counter()
    disagree = []
    for l in complete:
        for m, r in by[l].items():
            c = r["check_law"][0]
            v = r[kk]["valid"]
            f = r[kk]["fatal"] is not None
            cm[(c, v, f)] += 1
            if not c:
                fails[classify_failure(r, kk)] += 1
            if v and not c:
                disagree.append((l, m, r["check_law"][1]))
    n = sum(cm.values())
    acc = sum(v for (c, _, _), v in cm.items() if c)
    print(f"masks {n}; check_law accepted {acc}")
    print(f"  accepted & VALID {cm[(True, True, False)]}; accepted & not VALID {cm[(True, False, False)]}; "
          f"accepted & FATAL {cm[(True, False, True)] + cm[(True, True, True)]}")
    print(f"  rejected & VALID {cm[(False, True, False)]}; rejected & FATAL {cm[(False, False, True)]}; "
          f"rejected & neither {cm[(False, False, False)]}")
    print("  failure classes of rejected masks:", dict(fails))
    for k2 in ("k0", "k1"):
        if complete and k2 in next(iter(by[complete[0]].values())):
            va = sum(1 for l in complete for r in by[l].values() if r["check_law"][0] and r[k2]["valid"])
            print(f"  ablation {k2}: accepted & VALID {va} of {acc}")
    for d in disagree[: a.show]:
        print("  criterion yes, check_law no:", d)
    # order
    stats = {"base": [], "theory": [], "base_secs": [], "theory_secs": [], "theory_analysis_secs": [],
             "skipped": [], "nolaw_base": [], "nolaw_theory": []}
    for l in complete:
        recs = list(by[l].values())
        base = baseline_order(l)
        send, skip = theory_order_from(recs, kk)
        accset = {m for m, r in by[l].items() if r["check_law"][0]}
        an = sum(r[kk]["secs"] for r in recs)
        stats["skipped"].append(len(skip))
        if accset:
            ib = next(i for i, m in enumerate(base) if m in accset)
            it = next((i for i, m in enumerate(send) if m in accset), None)
            stats["base"].append(ib + 1)
            stats["base_secs"].append(sum(by[l][m]["check_secs"] for m in base[: ib + 1]))
            if it is None:
                stats["theory"].append(None)
            else:
                stats["theory"].append(it + 1)
                stats["theory_secs"].append(sum(by[l][m]["check_secs"] for m in send[: it + 1]))
                stats["theory_analysis_secs"].append(an)
        else:
            stats["nolaw_base"].append(len(base))
            stats["nolaw_theory"].append(len(send))

    def med(x):
        x = sorted(v for v in x if v is not None)
        return x[len(x) // 2] if x else None

    def mean(x):
        x = [v for v in x if v is not None]
        return round(sum(x) / len(x), 3) if x else None
    # closure-first: the premise-aware closure iteration of each orientation, tried before anything else
    from protected.phase6 import clausedsl6 as D
    cl_hit = cl_valid = cl_n = 0
    cl_secs = 0.0
    for l in complete:
        if not any(r["check_law"][0] for r in by[l].values()):
            continue
        cl_n += 1
        t0 = time.perf_counter()
        cands = []
        for o in ("L", "D"):
            L = orient(l, o)
            if D.x_ok(L):
                sh = Shape(L)
                M = closure_mask(sh, a.k)
                cands.append(f"{o}:{bits_of(M, sh.n)}")
        cl_secs += time.perf_counter() - t0
        cl_valid += any(by[l][c][kk]["valid"] for c in cands)
        cl_hit += any(by[l][c]["check_law"][0] for c in cands)
    print(f"closure-first: laws with an accepted mask {cl_n}; a closure mask is VALID on {cl_valid}, accepted by "
          f"check_law on {cl_hit}; closure computation {round(cl_secs, 2)} s in total")
    stats["closure"] = {"laws": cl_n, "valid": cl_valid, "accepted": cl_hit, "secs": round(cl_secs, 3)}
    nb = len(stats["base"])
    print(f"order: laws with an accepted mask {nb}; calls to first accept: baseline mean {mean(stats['base'])} "
          f"median {med(stats['base'])} | theory mean {mean(stats['theory'])} median {med(stats['theory'])} "
          f"(missed {sum(v is None for v in stats['theory'])})")
    print(f"  checker seconds to first accept: baseline {round(sum(stats['base_secs']), 2)} | theory "
          f"{round(sum(stats['theory_secs']), 2)} + analysis of all masks {round(sum(stats['theory_analysis_secs']), 2)}")
    print(f"  laws without an accepted mask {len(stats['nolaw_base'])}: checker calls baseline {sum(stats['nolaw_base'])} "
          f"| theory {sum(stats['nolaw_theory'])} (FATAL masks skipped)")
    if a.json:
        Path(a.json).write_text(json.dumps({"confusion": {str(k_): v for k_, v in cm.items()}, "failures": dict(fails),
                                            "disagree": disagree, "order": stats, "complete_laws": len(complete),
                                            "made": now()}, indent=1))
    return 0


# ====================================================================== independent checks with p8/clausever
def law_text_of(law):
    from protected.phase5.terms5 import show_law
    return show_law(law)


def eval_with_clausever(oriented_law, M, sigma):
    """exact evaluation of the law at the ground assignment sigma in the model of K_M, by p8.clausever's own solver
    (no shared code with this module).  Returns (value, required) as shown trees, or raises clausever.Unknown."""
    from p8 import clausever as CV
    sh = Shape(oriented_law)
    mc = MaskClause(sh, M)
    prog = CV.parse_program(mc.show())
    lhs, rhs = CV.parse_law(law_text_of(oriented_law))
    Mo = CV.Model(prog)
    env = {_vn(v): _cv_tree(t) for v, t in sigma.items()}
    val = Mo.ev(rhs, env, [])
    return CV.show(val), CV.show(env[lhs[1]]), Mo.cycles


def _cv_tree(t):
    return t if type(t) is str else (_cv_tree(t[0]), _cv_tree(t[1]))


def cmd_verify(a):
    """(1) every FATAL verdict in the dev records: evaluate its counterexample exactly with clausever.Model;
    (2) every 'criterion VALID, check_law rejects' record: clausever.run (randomised + targeted search)."""
    from p8 import clausever as CV
    by, bad = load_dev(a.tags.split(","))
    kk = f"k{a.k}"
    of = OUT / f"verify_{a.tag}.jsonl"
    n_f = n_cex = n_unk = n_d = 0
    with of.open("w") as fh:
        for l in sorted(by):
            for m, r in sorted(by[l].items()):
                res = r[kk]
                o, bits = m.split(":")
                L = orient(l, o)
                M = set_of(bits)
                if res["fatal"] is not None and n_f < a.max_fatal:
                    n_f += 1
                    sig = {v: _parse_tree(s) for v, s in res["fatal"]["sigma"].items()}
                    sigma = {"xyzwuv".index(v): t for v, t in sig.items()}
                    try:
                        val, req, cyc = eval_with_clausever(L, M, sigma)
                        ok = val != req
                        n_cex += ok
                        rec = {"kind": "fatal", "law": l, "mask": m, "value": val, "required": req, "cycles": cyc,
                               "counterexample_confirmed": ok, "check_law": r["check_law"]}
                    except Exception as e:
                        n_unk += 1
                        rec = {"kind": "fatal", "law": l, "mask": m, "error": repr(e)[:200], "check_law": r["check_law"]}
                    fh.write(json.dumps(rec) + "\n")
                if res["valid"] and not r["check_law"][0]:
                    n_d += 1
                    mc = MaskClause(Shape(L), M)
                    rep = CV.run(law_text_of(L), mc.show(), a.trials, a.seed)
                    fh.write(json.dumps({"kind": "disagree", "law": l, "mask": m, "program": mc.show(),
                                         "check_law": r["check_law"], "clausever": rep}) + "\n")
                fh.flush()
    print(f"FATAL verdicts evaluated {n_f}: counterexample confirmed {n_cex}, undecided/error {n_unk}; "
          f"disagreements run through clausever {n_d}")
    return 0


def _parse_tree(s):
    """inverse of _show for ground trees: 'a12' or '<s,t>'"""
    pos = [0]

    def p():
        if s[pos[0]] == "<":
            pos[0] += 1
            l = p()
            assert s[pos[0]] == ","
            pos[0] += 1
            r = p()
            assert s[pos[0]] == ">"
            pos[0] += 1
            return (l, r)
        j = pos[0]
        while pos[0] < len(s) and s[pos[0]] not in ",>":
            pos[0] += 1
        return s[j:pos[0]]
    return p()


def cmd_trivial(a):
    """negative control: a TRIVIAL law (it implies x = y) has no nontrivial model, so VALID on any of its masks would
    refute Theorem 4 or its implementation.  Every mask of both orientations of every non-target TRIVIAL dev law."""
    from protected.phase6 import clausedsl6 as D
    from p8 import common as K
    OUT.mkdir(parents=True, exist_ok=True)
    import random
    laws = []
    for sp in ("train", "search", "reserve"):
        laws += [t for _, t in K.dev_laws(sp, ("TRIVIAL",))]
    random.Random(a.seed).shuffle(laws)
    if a.limit:
        laws = laws[:a.limit]
    of = OUT / f"trivial_{a.tag}.jsonl"           # one line per law (resumable): counts and every VALID mask
    done = {json.loads(l)["law"] for l in of.read_text().splitlines()} if of.exists() else set()
    t0 = time.time()
    with of.open("a") as fh:
        for i, t in enumerate(laws):
            if t in done:
                continue
            rec = {"law": t, "masks": 0, "valid": [], "fatal": 0, "with_unknown": 0, "secs": 0.0}
            t1 = time.time()
            for o in ("L", "D"):
                L = orient(t, o)
                if not D.x_ok(L):
                    continue
                sh = Shape(L)
                for r in range(sh.n + 1):
                    for m in combinations(range(sh.n), r):
                        res = analyze(sh, set(m), k=a.k, budget=a.budget)
                        rec["masks"] += 1
                        rec["fatal"] += res["fatal"] is not None
                        rec["with_unknown"] += bool(res["unknown"])
                        if res["valid"]:
                            rec["valid"].append({"mask": f"{o}:{bits_of(set(m), sh.n)}", "res": res})
            rec["secs"] = round(time.time() - t1, 2)
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            if (i + 1) % 25 == 0:
                print(f"{now()} trivial {a.tag}: {i + 1}/{len(laws)} laws", flush=True)
                if not _on_ac():
                    print("on battery: stopping (resumable)", flush=True)
                    return 2
    rows = [json.loads(l) for l in of.read_text().splitlines()]
    summ = {"laws": len(rows), "masks": sum(r["masks"] for r in rows), "valid": sum(len(r["valid"]) for r in rows),
            "fatal": sum(r["fatal"] for r in rows), "with_unknown": sum(r["with_unknown"] for r in rows),
            "k": a.k, "budget": a.budget, "secs": round(sum(r["secs"] for r in rows), 1),
            "masktheory_sha256": code_sha(), "finished": now()}
    (OUT / f"trivial_{a.tag}_summary.json").write_text(json.dumps(summ, indent=1))
    print(json.dumps(summ))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["selftest", "explain", "dev", "devone", "trivial", "summary", "verify"])
    ap.add_argument("--max-fatal", type=int, default=100000)
    ap.add_argument("--trials", type=int, default=3000)
    ap.add_argument("--tags", default="a")
    ap.add_argument("--show", type=int, default=20)
    ap.add_argument("--json", default=None)
    ap.add_argument("--k", type=int, default=2)
    ap.add_argument("--ks", default="0,1,2")
    ap.add_argument("--budget", type=int, default=400000)
    ap.add_argument("--mb", type=int, default=20000)
    ap.add_argument("--tag", default="a")
    ap.add_argument("--files", nargs="*", default=None)
    ap.add_argument("--law", default=None)
    ap.add_argument("--no-check", action="store_true")
    ap.add_argument("--split", default="train")
    ap.add_argument("--status", default="HARD")
    ap.add_argument("--which", default="dev", choices=["dev", "heldout", "all"])
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--wall", type=float, default=120)
    ap.add_argument("--workers", type=int, default=2)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
