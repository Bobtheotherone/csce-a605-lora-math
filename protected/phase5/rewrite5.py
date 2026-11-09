"""Phase 5 rewriting engine: unification, reduction orderings, (unfailing) Knuth-Bendix completion.

Terms: variable = int >= 0; constant = str (introduced by completion, e.g. "c0"); product = 2-tuple.

Soundness facts used by the acceptor (standard results; Bachmair-Dershowitz-Plaisted 1989 for the ordered case):
* Ordered rewriting with rules R (l > r) and equations E (used in an orientation s -> t only on instances with
  s.sigma > t.sigma, the ordering being a reduction ordering that is total on ground terms: KBO / LPO with a total
  precedence on constants) is terminating.  If every critical pair (all overlaps of rules and both orientations of
  equations, excluding peaks that are not ordered-rewrite steps) is joinable by ordered rewriting -- as terms with
  variables, which implies joinability of every ground instance -- then R u E is ground convergent.
* The ground normal forms over the constants of R u E plus countably many fresh generator constants, with
  a.b := nf(a*b), form a magma satisfying every equation s = t that is joinable as a term equation (in particular the
  input law).  Fresh generators never match a left side (no rule or equation has a variable or generator side), so
  distinct generators are distinct elements: the magma is nontrivial.
* A completion constant c is introduced only for a derived equation s = t with disjoint variable sets: then s and t
  are constant-valued in every model, and adding c with s = c is a definitional (conservative) extension.
* Every derived equation is an equational consequence; an equation v = t with v a variable not in t forces triviality.
"""
from __future__ import annotations

import heapq
import sys
from functools import lru_cache

sys.setrecursionlimit(20000)


def is_var(t) -> bool:
    return isinstance(t, int)


def is_const(t) -> bool:
    return isinstance(t, str)


def max_var(t) -> int:
    if is_var(t):
        return t
    if is_const(t):
        return -1
    return max(max_var(t[0]), max_var(t[1]))


def shift(t, k):
    if is_var(t):
        return t + k
    if is_const(t):
        return t
    return (shift(t[0], k), shift(t[1], k))


def subst(t, s):
    if is_var(t):
        return s.get(t, t)
    if is_const(t):
        return t
    return (subst(t[0], s), subst(t[1], s))


def _walk(t, s):
    while is_var(t) and t in s:
        t = s[t]
    return t


def _occurs(v, t, s) -> bool:
    t = _walk(t, s)
    if is_var(t):
        return t == v
    if is_const(t):
        return False
    return _occurs(v, t[0], s) or _occurs(v, t[1], s)


def unify(a, b):
    """Most general unifier (idempotent dict) or None."""
    s: dict = {}
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        x, y = _walk(x, s), _walk(y, s)
        if x == y:
            continue
        if is_var(x):
            if _occurs(x, y, s):
                return None
            s[x] = y
        elif is_var(y):
            if _occurs(y, x, s):
                return None
            s[y] = x
        elif is_const(x) or is_const(y):
            return None
        else:
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))

    def res(t):
        t = _walk(t, s)
        if is_var(t) or is_const(t):
            return t
        return (res(t[0]), res(t[1]))

    return {v: res(v) for v in s}


def match(p, t, s):
    """Extend dict s so that subst(p, s) == t; returns s or None (s may be partially modified on failure)."""
    if is_var(p):
        b = s.get(p)
        if b is None:
            s[p] = t
            return s
        return s if b == t else None
    if is_const(p):
        return s if p == t else None
    if is_var(t) or is_const(t):
        return None
    if match(p[0], t[0], s) is None:
        return None
    return match(p[1], t[1], s)


# ---------------------------------------------------------------- orderings

@lru_cache(maxsize=1 << 20)
def vcount(t):
    if is_var(t):
        return ((t, 1),)
    if is_const(t):
        return ()
    d: dict = {}
    for v, n in vcount(t[0]) + vcount(t[1]):
        d[v] = d.get(v, 0) + n
    return tuple(sorted(d.items()))


@lru_cache(maxsize=1 << 20)
def tsize(t) -> int:
    if is_var(t) or is_const(t):
        return 1
    return 1 + tsize(t[0]) + tsize(t[1])


@lru_cache(maxsize=1 << 18)
def tvars(t) -> frozenset:
    return frozenset(v for v, _ in vcount(t))


def _varcond(s, t) -> bool:
    cs = dict(vcount(s))
    return all(cs.get(v, 0) >= n for v, n in vcount(t))


@lru_cache(maxsize=1 << 21)
def kbo_gt(s, t, lr: bool = True) -> bool:
    """KBO for one binary symbol and constants (all weights 1; constants ordered by name, below products)."""
    if s == t or is_var(s):
        return False
    if not _varcond(s, t):
        return False
    ws, wt = tsize(s), tsize(t)
    if ws != wt:
        return ws > wt
    if is_const(s):
        return is_const(t) and s > t
    if is_const(t) or is_var(t):
        return False
    a, b = (0, 1) if lr else (1, 0)
    if s[a] != t[a]:
        return kbo_gt(s[a], t[a], lr)
    return kbo_gt(s[b], t[b], lr)


@lru_cache(maxsize=1 << 21)
def lpo_gt(s, t, lr: bool = True) -> bool:
    """LPO, precedence * > constants (constants ordered by name)."""
    if is_var(s) or s == t:
        return False
    if is_var(t):
        return t in tvars(s)
    if is_const(s):
        return is_const(t) and s > t
    if is_const(t):
        return True
    s0, s1 = s
    if s0 == t or s1 == t or lpo_gt(s0, t, lr) or lpo_gt(s1, t, lr):
        return True
    if not (lpo_gt(s, t[0], lr) and lpo_gt(s, t[1], lr)):
        return False
    a, b = (0, 1) if lr else (1, 0)
    if s[a] != t[a]:
        return lpo_gt(s[a], t[a], lr)
    return lpo_gt(s[b], t[b], lr)


ORDERS = {
    "kbo_lr": lambda s, t: kbo_gt(s, t, True),
    "kbo_rl": lambda s, t: kbo_gt(s, t, False),
    "lpo_lr": lambda s, t: lpo_gt(s, t, True),
    "lpo_rl": lambda s, t: lpo_gt(s, t, False),
}


# ---------------------------------------------------------------- rewriting

class RewriteLimit(Exception):
    """A single normalisation exceeded its deterministic step or depth cap (treated as failure, never as success)."""


class Rewriter:
    """Innermost normalisation by rules R (always applicable) and equations E (ordered: an orientation s -> t is
    applied to an instance only when s.sigma > t.sigma and vars(t) is contained in vars(s)).  Memoised.  Root
    rewriting is iterative; each top-level nf call is capped at max_steps rewrite steps and max_depth nesting
    (02:47: a long rewrite chain exceeded Python's recursion limit in the first harvest run)."""

    def __init__(self, rules, eqs=(), gt=None, max_steps: int = 50_000, max_depth: int = 1500):
        self.rules = list(rules)
        self.oeqs = []
        for s, t in eqs:
            if tvars(t) <= tvars(s):
                self.oeqs.append((s, t))
            if tvars(s) <= tvars(t):
                self.oeqs.append((t, s))
        self.gt = gt
        self.cache: dict = {}
        self.matches = 0
        self.max_steps, self.max_depth = max_steps, max_depth
        self._depth = 0
        self._count = 0

    def _root(self, u):
        for l, r in self.rules:
            self.matches += 1
            sg = match(l, u, {})
            if sg is not None:
                return subst(r, sg)
        for s, t in self.oeqs:
            self.matches += 1
            sg = match(s, u, {})
            if sg is not None:
                v = subst(t, sg)
                if self.gt(u, v):
                    return v
        return None

    def nf(self, t):
        if is_var(t):
            return t
        c = self.cache.get(t)
        if c is not None:
            return c
        if self._depth == 0:
            self._count = 0
        self._depth += 1
        try:
            if self._depth > self.max_depth:
                raise RewriteLimit("depth")
            cur = t
            while True:
                if is_var(cur):
                    u = cur
                    break
                u = cur if is_const(cur) else (self.nf(cur[0]), self.nf(cur[1]))
                v = self._root(u)
                if v is None:
                    break
                self._count += 1
                if self._count > self.max_steps:
                    raise RewriteLimit("steps")
                cur = v
        finally:
            self._depth -= 1
        self.cache[t] = u
        return u

    def reducible(self, t) -> bool:
        if is_var(t):
            return False
        if self._root(t) is not None:
            return True
        if is_const(t):
            return False
        return self.reducible(t[0]) or self.reducible(t[1])


# ---------------------------------------------------------------- critical pairs

def positions(t, path=()):
    """Non-variable positions (paths) of t."""
    if is_var(t):
        return
    yield path
    if not is_const(t):
        yield from positions(t[0], path + (0,))
        yield from positions(t[1], path + (1,))


def at(t, path):
    for i in path:
        t = t[i]
    return t


def replace(t, path, u):
    if not path:
        return u
    i = path[0]
    return (replace(t[0], path[1:], u), t[1]) if i == 0 else (t[0], replace(t[1], path[1:], u))


def critical_pairs(r1, r2, same: bool, gt=None, r1_eq=False, r2_eq=False):
    """Overlaps of r2's left side into non-variable positions of r1's left side.  For an orientation of an equation
    (flag *_eq), peaks where that step is not an ordered-rewrite step (rhs.sigma > lhs.sigma) are skipped."""
    l1, rr1 = r1
    k = max(max_var(l1), max_var(rr1)) + 1
    if k < 0:
        k = 0
    l2, rr2 = shift(r2[0], k), shift(r2[1], k)
    out = []
    for p in positions(l1):
        if same and not p:
            continue
        s = unify(at(l1, p), l2)
        if s is None:
            continue
        top = subst(l1, s)
        a = subst(rr1, s)
        if r1_eq and gt(a, top):
            continue
        if r2_eq and gt(subst(rr2, s), subst(l2, s)):
            continue
        out.append((a, subst(replace(l1, p, rr2), s)))
    return out


def collapses(s, t) -> bool:
    """Equation s = t forces every model to be trivial (v = term without v, or v = w)."""
    if is_var(s) and s not in tvars(t):
        return True
    if is_var(t) and t not in tvars(s):
        return True
    return False


def _canon(s, t):
    order_: list = []

    def walk(u):
        if is_var(u):
            if u not in order_:
                order_.append(u)
        elif not is_const(u):
            walk(u[0])
            walk(u[1])
    walk(s)
    walk(t)
    m = {v: i for i, v in enumerate(order_)}
    return subst(s, m), subst(t, m)


def canon_eq(s, t):
    a = _canon(s, t)
    b = _canon(t, s)
    b = (b[1], b[0])
    return min(a, b, key=repr)


class Result:
    __slots__ = ("status", "rules", "eqs", "steps", "order", "witness", "matches", "nconst")

    def __init__(self, status, rules=None, eqs=None, steps=0, order="", witness=None, matches=0, nconst=0):
        self.status, self.rules, self.eqs, self.steps, self.order = status, rules, eqs, steps, order
        self.witness, self.matches, self.nconst = witness, matches, nconst

    def __repr__(self):
        return (f"Result({self.status}, rules={len(self.rules or [])}, eqs={len(self.eqs or [])}, "
                f"steps={self.steps}, order={self.order})")


def _all_cps(new, new_is_eq, R, E, gt):
    """Critical pairs between one new rule/equation and the current system (including itself)."""
    news = [new] + ([(new[1], new[0])] if new_is_eq else [])
    olds = [(r, False) for r in R] + [(e, True) for e in E] + [((e[1], e[0]), True) for e in E]
    out = []
    for nw in news:
        for od, od_eq in olds:
            same = od is nw or od == nw
            out += critical_pairs(nw, od, same, gt, new_is_eq, od_eq)
            if not same:
                out += critical_pairs(od, nw, False, gt, od_eq, new_is_eq)
        for nw2 in news:
            out += critical_pairs(nw, nw2, nw2 is nw, gt, new_is_eq, new_is_eq)
    return out


def complete(eqs, order: str = "kbo_lr", max_rules: int = 60, max_steps: int = 2500, max_size: int = 45,
             max_matches: int = 3_000_000, unfailing: bool = True, consts: bool = True, max_consts: int = 4) -> Result:
    """(Unfailing) Knuth-Bendix completion.  Status: CONVERGENT (rules/eqs = ground-convergent system), TRIVIAL
    (a collapsing consequence was derived; witness), UNORIENTABLE (unfailing=False only), LIMIT.  Deterministic."""
    try:
        return _complete(eqs, order, max_rules, max_steps, max_size, max_matches, unfailing, consts, max_consts)
    except (RewriteLimit, RecursionError):
        return Result("LIMIT", [], [], 0, order)


def _complete(eqs, order, max_rules, max_steps, max_size, max_matches, unfailing, consts, max_consts) -> Result:
    gt = ORDERS[order]
    R: list = []
    E: list = []
    heap: list = []
    seen: set = set()
    counter = [0]
    nconst = 0

    def push(s, t):
        key = canon_eq(s, t)
        if key in seen:
            return
        seen.add(key)
        counter[0] += 1
        heapq.heappush(heap, (tsize(key[0]) + tsize(key[1]), counter[0], key[0], key[1]))

    for s, t in eqs:
        push(s, t)
    rw = Rewriter(R, E, gt)
    steps = 0
    matches = 0

    def result(status, witness=None):
        return Result(status, list(R), list(E), steps, order, witness, matches + rw.matches, nconst)

    while heap:
        steps += 1
        if steps > max_steps or matches + rw.matches > max_matches:
            return result("LIMIT")
        _, _, s, t = heapq.heappop(heap)
        s, t = rw.nf(s), rw.nf(t)
        if s == t:
            continue
        if collapses(s, t):
            return result("TRIVIAL", (s, t))
        if tsize(s) > max_size or tsize(t) > max_size:
            return result("LIMIT")
        is_eq = False
        if gt(s, t):
            new = (s, t)
        elif gt(t, s):
            new = (t, s)
        else:
            if consts and not (tvars(s) & tvars(t)):
                if nconst >= max_consts:
                    return result("LIMIT")
                c = f"c{nconst}"
                nconst += 1
                push(s, c)
                push(t, c)
                continue
            if not unfailing:
                return result("UNORIENTABLE", (s, t))
            new, is_eq = canon_eq(s, t), True
        probe = Rewriter([] if is_eq else [new], [new] if is_eq else [], gt)
        keepR, keepE = [], []
        for (l2, r2) in R:
            if probe.reducible(l2):
                push(l2, r2)
            else:
                keepR.append((l2, r2))
        for (a, b) in E:
            if probe.reducible(a) or probe.reducible(b):
                push(a, b)
            else:
                keepE.append((a, b))
        matches += rw.matches + probe.matches
        if is_eq:
            R, E = keepR, keepE + [new]
        else:
            R, E = keepR + [new], keepE
        rw = Rewriter(R, E, gt)
        R = [(l2, rw.nf(r2)) for (l2, r2) in R]
        rw = Rewriter(R, E, gt)
        if len(R) + len(E) > max_rules:
            return result("LIMIT")
        newitem = E[-1] if is_eq else R[-1]
        for cp in _all_cps(newitem, is_eq, [r for r in R if r is not newitem], [e for e in E if e is not newitem], gt):
            push(*cp)
    return result("CONVERGENT")


# ---------------------------------------------------------------- certificate check

def check_convergent(rules, eqs, order: str):
    """Re-check a claimed ground-convergent system: rule orientation + every critical pair joinable."""
    try:
        return _check_convergent(rules, eqs, order)
    except (RewriteLimit, RecursionError) as e:
        return False, f"rewrite limit ({e!r})"


def _check_convergent(rules, eqs, order: str):
    gt = ORDERS[order]
    for l, r in rules:
        if is_var(l) or not gt(l, r):
            return False, f"rule not oriented: {l} -> {r}"
    for s, t in eqs:
        if is_var(s) or is_var(t):
            return False, "equation with a variable side"
    rw = Rewriter(rules, eqs, gt)
    items = [(r, False) for r in rules] + [(e, True) for e in eqs] + [((e[1], e[0]), True) for e in eqs]
    for i, (a1, e1) in enumerate(items):
        for j, (a2, e2) in enumerate(items):
            for a, b in critical_pairs(a1, a2, i == j, gt, e1, e2):
                if rw.nf(a) != rw.nf(b):
                    return False, f"unjoinable critical pair {a} = {b}"
    return True, "ok"


def joinable(rules, eqs, law, order: str) -> bool:
    rw = Rewriter(rules, eqs, ORDERS[order])
    try:
        return rw.nf(law[0]) == rw.nf(law[1])
    except (RewriteLimit, RecursionError):
        return False
