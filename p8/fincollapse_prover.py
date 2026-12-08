"""p8/fincollapse_prover.py -- role A1 (swarm 2026-11-20): the search half of the finite-collapse engine.

Goal: from a magma law  x = t  derive, by sound inferences, an equation  v = s  with v a variable that does not occur
in s.  Instantiating v with two elements a, b and every other variable with a gives a = s' = b, so every model in which
all inferences are valid is trivial.  The inferences are:

  CHAIN   equational replacement.  A proved equation e (either direction) is instantiated by a substitution and the
          instance of one side is replaced by the instance of the other side at a position of a term (congruence).
          Critical pairs, demodulation and interreduction of the completion are all recorded as chains of such steps.
          Valid in every magma that satisfies the law.
  FININV  the finite rule (valid in every FINITE magma that satisfies the law).  Let  v = R  be proved, v a variable,
          and let f be a subterm of R such that every occurrence of v in R lies inside an occurrence of f.  Write
          R = G[f, .., f] (all occurrences of f replaced by one hole u), so v does not occur in G.  For fixed values of
          the other variables put g(u) = G[u, .., u] and h(b) = f[v := b].  Then g(h(b)) = b for all b, so h is
          injective; on a finite carrier h is surjective, so h(g(u)) = u for all u (u = h(c) gives
          h(g(h(c))) = h(c)).  Conclusion:   f{v := R[f := v]} = v.
          In Lean this is one lemma, fin_inv, proved from Finite.surjective_of_injective (Mathlib).

The search is an unfailing Knuth-Bendix completion (KBO with unit weights and a lexicographic left-to-right tie break,
ordered rewriting with unorientable equations, critical pairs with the ordering restriction), driven by a
given-equation loop that picks by weight and, every `age_every`-th time, by age.  FININV is applied to every
activated equation that has a variable side occurring in the other side.  The prover is UNTRUSTED: every proof is
exported as explicit steps, re-checked by p8/fincollapse_check.py (separate code) and by the Lean kernel
(p8/fincollapse_lean.py).

Human-written general machinery (credit, INVARIANTS A1): this file, the rule set and the search settings were written
by the A1 agent and tuned only on non-target laws (p8/fincollapse_data.py).
"""
from __future__ import annotations

import heapq
import sys
import time

sys.setrecursionlimit(20000)


class Limit(Exception):
    pass


# ---------------------------------------------------------------- terms: variable = int >= 0, product = (a, b)
def is_var(t) -> bool:
    return t.__class__ is int


def size(t) -> int:
    """number of leaves"""
    if t.__class__ is int:
        return 1
    return size(t[0]) + size(t[1])


def occ(t, acc: dict) -> dict:
    if t.__class__ is int:
        acc[t] = acc.get(t, 0) + 1
    else:
        occ(t[0], acc)
        occ(t[1], acc)
    return acc


def tvars(t, acc=None) -> set:
    if acc is None:
        acc = set()
    if t.__class__ is int:
        acc.add(t)
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


def maxvar(t) -> int:
    if t.__class__ is int:
        return t
    a, b = maxvar(t[0]), maxvar(t[1])
    return a if a > b else b


def subst(t, s: dict):
    if t.__class__ is int:
        return s.get(t, t)
    return (subst(t[0], s), subst(t[1], s))


def shift(t, k: int):
    if t.__class__ is int:
        return t + k
    return (shift(t[0], k), shift(t[1], k))


def match(p, t, s: dict) -> bool:
    if p.__class__ is int:
        b = s.get(p)
        if b is None:
            s[p] = t
            return True
        return b == t
    if t.__class__ is int:
        return False
    return match(p[0], t[0], s) and match(p[1], t[1], s)


def _walk(t, s):
    while t.__class__ is int and t in s:
        t = s[t]
    return t


def _occurs(v, t, s) -> bool:
    t = _walk(t, s)
    if t.__class__ is int:
        return t == v
    return _occurs(v, t[0], s) or _occurs(v, t[1], s)


def _occ_check(v, t, s) -> bool:
    """does v occur in t under the triangular substitution s (each bound variable is expanded once)"""
    stack = [t]
    seen = set()
    while stack:
        u = stack.pop()
        if u.__class__ is int:
            if u == v:
                return True
            b = s.get(u)
            if b is not None and u not in seen:
                seen.add(u)
                stack.append(b)
        else:
            stack.append(u[0])
            stack.append(u[1])
    return False


UNIFY_STEPS = 6000


def _acyclic(s: dict) -> bool:
    """the triangular substitution s has no cycle through its bindings (so it is an idempotent-able unifier)"""
    state: dict = {}
    for v0 in s:
        if state.get(v0) == 2:
            continue
        # iterative DFS; frames: (var, iterator stack of subterms)
        stack = [(v0, [s[v0]])]
        state[v0] = 1
        while stack:
            v, todo = stack[-1]
            if not todo:
                state[v] = 2
                stack.pop()
                continue
            u = todo.pop()
            if u.__class__ is int:
                if u in s:
                    st = state.get(u)
                    if st == 1:
                        return False
                    if st is None:
                        state[u] = 1
                        stack.append((u, [s[u]]))
            else:
                todo.append(u[0])
                todo.append(u[1])
    return True


def unify(a, b):
    """most general unifier as a triangular substitution, or None (occurs check at every binding)"""
    s: dict = {}
    stack = [a, b]
    while stack:
        y = stack.pop()
        x = stack.pop()
        while x.__class__ is int and x in s:
            x = s[x]
        while y.__class__ is int and y in s:
            y = s[y]
        if x is y:
            continue
        if x.__class__ is int:
            if y.__class__ is int:
                if x != y:
                    s[x] = y
                continue
            if _occ_check(x, y, s):
                return None
            s[x] = y
        elif y.__class__ is int:
            if _occ_check(y, x, s):
                return None
            s[y] = x
        else:
            stack.append(x[0])
            stack.append(y[0])
            stack.append(x[1])
            stack.append(y[1])
    return s


def _lb_walk(a, b, sa: dict, sb: dict, lba: dict, lbb: dict):
    """parallel walk of a (from side A) and b (from side B): lower bounds on the sizes of the bindings of the
    variables of a and b in any common instance (sa, sb: subterm sizes by id)"""
    if a.__class__ is int:
        if b.__class__ is not int:
            m = sb[id(b)]
            if m > lba.get(a, 1):
                lba[a] = m
        return
    if b.__class__ is int:
        m = sa[id(a)]
        if m > lbb.get(b, 1):
            lbb[b] = m
        return
    _lb_walk(a[0], b[0], sa, sb, lba, lbb)
    _lb_walk(a[1], b[1], sa, sb, lba, lbb)


def _sizes_by_id(t, acc: dict) -> int:
    if t.__class__ is int:
        return 1
    n = _sizes_by_id(t[0], acc) + _sizes_by_id(t[1], acc)
    acc[id(t)] = n
    return n


def resolve(t, s, memo: dict | None = None):
    if memo is None:
        memo = {}
    if t.__class__ is int:
        if t not in s:
            return t
        r = memo.get(t)
        if r is None:
            r = resolve(s[t], s, memo)
            memo[t] = r
        return r
    a, b = resolve(t[0], s, memo), resolve(t[1], s, memo)
    return t if (a is t[0] and b is t[1]) else (a, b)


def rsize(t, s, memo: dict) -> int:
    """size of resolve(t, s) without building it"""
    if t.__class__ is int:
        if t in s:
            r = memo.get(t)
            if r is None:
                r = rsize(s[t], s, memo)
                memo[t] = r
            return r
        return 1
    return rsize(t[0], s, memo) + rsize(t[1], s, memo)


def fpos(t) -> list:
    """[(position, subterm)] for the non-variable positions of t, pre-order"""
    out = []

    def rec(u, p):
        if u.__class__ is int:
            return
        out.append((p, u))
        rec(u[0], p + (0,))
        rec(u[1], p + (1,))
    rec(t, ())
    return out


def at(t, p):
    for i in p:
        t = t[i]
    return t


def replace(t, p, u, i: int = 0):
    if i == len(p):
        return u
    if p[i] == 0:
        return (replace(t[0], p, u, i + 1), t[1])
    return (t[0], replace(t[1], p, u, i + 1))


def replace_all(t, f, u):
    """t with every occurrence of the subterm f replaced by u (occurrences of one term never nest)"""
    if t == f:
        return u
    if t.__class__ is int:
        return t
    a, b = replace_all(t[0], f, u), replace_all(t[1], f, u)
    return t if (a is t[0] and b is t[1]) else (a, b)


def pmask(t, idx: int = 1) -> int:
    """bit idx (heap numbering, depth <= 3) set where t has a product"""
    if t.__class__ is int or idx > 15:
        return 0
    return (1 << idx) | pmask(t[0], 2 * idx) | pmask(t[1], 2 * idx + 1)


_KBO: dict = {}


def kbo_gt(s, t) -> bool:
    """Knuth-Bendix order, unit weights, one binary symbol, lexicographic left-to-right (memoised)"""
    if s.__class__ is int or s is t:
        return False
    key = (s, t)
    r = _KBO.get(key)
    if r is None:
        if len(_KBO) > 400000:
            _KBO.clear()
        r = _kbo_gt(s, t)
        _KBO[key] = r
    return r


def _kbo_gt(s, t) -> bool:
    if s.__class__ is int or s == t:
        return False
    if t.__class__ is int:
        return t in tvars(s)
    cs = occ(s, {})
    for v, n in occ(t, {}).items():
        if cs.get(v, 0) < n:
            return False
    ws, wt = sum(cs.values()), size(t)
    if ws != wt:
        return ws > wt
    if s[0] != t[0]:
        return _kbo_gt(s[0], t[0])
    return _kbo_gt(s[1], t[1])


def canon_map(l, r) -> dict:
    m: dict = {}

    def rec(u):
        if u.__class__ is int:
            if u not in m:
                m[u] = len(m)
        else:
            rec(u[0])
            rec(u[1])
    rec(l)
    rec(r)
    return m


def show(t) -> str:
    if t.__class__ is int:
        return f"v{t}"
    return f"({show(t[0])}*{show(t[1])})"


def eq_key(l, r):
    """key of an unordered equation up to renaming (hashable; both orientations, canonically renamed)"""
    m1 = canon_map(l, r)
    m2 = canon_map(r, l)
    return frozenset(((subst(l, m1), subst(r, m1)), (subst(r, m2), subst(l, m2))))


def collapse_side(l, r):
    """0 if l is a variable not in r, 1 if r is a variable not in l, else None"""
    if l.__class__ is int and l not in tvars(r):
        return 0
    if r.__class__ is int and r not in tvars(l):
        return 1
    return None


# ---------------------------------------------------------------- the prover
DEFAULT = {
    "time": 20.0,          # CPU seconds of this process
    "max_active": 4000,
    "max_passive": 400000,
    "max_size": 26,        # leaves per side of a kept equation
    "age_every": 6,        # every k-th pick is by age
    "fininv": True,        # the finite rule (False: plain equational completion, valid in every magma)
    "fininv_bonus": 4,     # weight bonus of FININV conclusions
    "fininv_max": 400,     # at most this many FININV conclusions per run
    "nf_cap": 4000,        # rewrite steps of one normalisation
    "cp_limit": 4000,      # critical pairs from one activation (kept after filtering)
}


class EqRec:
    __slots__ = ("id", "l", "r", "just")

    def __init__(self, i, l, r, just):
        self.id, self.l, self.r, self.just = i, l, r, just


class Dir:
    """a directed use l -> r of a proved equation; oriented: l > r holds for every instance"""
    __slots__ = ("eid", "d", "l", "r", "oriented", "mask", "rw", "sl", "sr", "ol", "orr", "mv", "pos", "szl")

    def __init__(self, eid, d, l, r, oriented):
        self.eid, self.d, self.l, self.r, self.oriented = eid, d, l, r, oriented
        self.mask = pmask(l)
        self.rw = (not is_var(l)) and tvars(r) <= tvars(l)
        self.ol, self.orr = occ(l, {}), occ(r, {})
        self.sl, self.sr = sum(self.ol.values()), sum(self.orr.values())
        self.mv = max(list(self.ol) + list(self.orr))
        self.szl = {}
        _sizes_by_id(l, self.szl)
        # non-variable positions with the subterm, its size and the variable counts of the context around it
        self.pos = []
        for p, u in fpos(l):
            ou = occ(u, {})
            ctx = {v: n - ou.get(v, 0) for v, n in self.ol.items() if n - ou.get(v, 0)}
            self.pos.append((p, u, self.szl[id(u)], ctx))


def _rs(base: int, oc: dict, k: int, s: dict, memo: dict) -> int:
    """size of resolve(T shifted by k, s) from size(T) = base and the variable counts oc of T"""
    n = base
    for v, c in oc.items():
        v += k
        if v in s:
            m = memo.get(v)
            if m is None:
                m = rsize(s[v], s, memo)
                memo[v] = m
            n += c * (m - 1)
    return n


class Prover:
    def __init__(self, law, cfg: dict | None = None, hints: list | None = None):
        self.cfg = dict(DEFAULT)
        if cfg:
            self.cfg.update(cfg)
        self.law = law
        # hints: equations proposed from outside (e.g. by a lemma proposer).  A hint is NEVER assumed: it is used
        # only after the current system proves it (both sides have the same normal form, steps recorded); then it
        # enters the search as a proved equation with top priority.
        self.hints = [tuple(h) for h in (hints or [])]
        self.hints_proved: list = []
        self.eqs: list = []
        self.active: dict = {}       # eid -> orientation (+1 l>r, -1 r>l, 0 unorientable)
        self.dirs: list = []         # rewriting directions
        self.cpdirs: list = []       # critical-pair directions
        self.heap_w: list = []
        self.heap_a: list = []
        self.taken: set = set()
        self.seq = 0
        self.seen: set = set()
        self.cache: dict = {}
        self.stats = {"selected": 0, "activated": 0, "cps": 0, "fininv": 0, "reprocessed": 0, "subsumed": 0}
        self.deadline = None
        self.dircache: dict = {}

    # ---- bookkeeping
    def register(self, l, r, just) -> int:
        i = len(self.eqs)
        self.eqs.append(EqRec(i, l, r, just))
        return i

    def push(self, weight, origin, s, t):
        self.seq += 1
        e = (weight, self.seq, origin, s, t)
        heapq.heappush(self.heap_w, e)
        heapq.heappush(self.heap_a, (self.seq, e))
        if len(self.heap_a) > self.cfg["max_passive"]:
            raise Limit("passive")

    def pop(self):
        use_age = self.cfg["age_every"] and self.stats["selected"] % self.cfg["age_every"] == self.cfg["age_every"] - 1
        while True:
            if use_age:
                if not self.heap_a:
                    return None
                _, e = heapq.heappop(self.heap_a)
            else:
                if not self.heap_w:
                    return None
                e = heapq.heappop(self.heap_w)
            if e[1] in self.taken:
                continue
            self.taken.add(e[1])
            return e

    def check_time(self):
        # CPU time of this process (the machine is shared; wall-clock limits would depend on the load)
        if time.process_time() > self.deadline:
            raise Limit("time")

    # ---- rewriting
    def root_step(self, u):
        um = pmask(u)
        for d in self.dirs:
            if d.mask & ~um:
                continue
            s: dict = {}
            if match(d.l, u, s):
                v = subst(d.r, s)
                if d.oriented or kbo_gt(u, v):
                    return d, s, v
        return None

    def nf(self, t):
        """normal form without recording (cached; the cache is cleared when the system changes)"""
        if t.__class__ is int:
            return t
        c = self.cache.get(t)
        if c is not None:
            return c
        a, b = self.nf(t[0]), self.nf(t[1])
        u = t if (a is t[0] and b is t[1]) else (a, b)
        n = 0
        while True:
            r = self.root_step(u)
            if r is None:
                break
            n += 1
            if n > self.cfg["nf_cap"]:
                raise Limit("nf")
            u = r[2]
            if u.__class__ is int:
                break
            a, b = self.nf(u[0]), self.nf(u[1])
            u = u if (a is u[0] and b is u[1]) else (a, b)
        self.cache[t] = u
        return u

    def nf_rec(self, t, pos, steps: list):
        """normal form, appending (position, eid, direction, substitution) for every step"""
        if t.__class__ is int:
            return t
        a = self.nf_rec(t[0], pos + (0,), steps)
        b = self.nf_rec(t[1], pos + (1,), steps)
        u = t if (a is t[0] and b is t[1]) else (a, b)
        while True:
            r = self.root_step(u)
            if r is None:
                return u
            d, s, v = r
            if len(steps) > self.cfg["nf_cap"]:
                raise Limit("nf")
            e = self.eqs[d.eid]
            full = {x: s[x] for x in tvars(e.l) | tvars(e.r)}
            steps.append((pos, d.eid, d.d, full))
            if v.__class__ is int:
                return v
            a = self.nf_rec(v[0], pos + (0,), steps)
            b = self.nf_rec(v[1], pos + (1,), steps)
            u = v if (a is v[0] and b is v[1]) else (a, b)

    def reducible(self, dirs, t) -> bool:
        if t.__class__ is int:
            return False
        um = pmask(t)
        for d in dirs:
            if not d.rw or d.mask & ~um:
                continue
            s: dict = {}
            if match(d.l, t, s):
                if d.oriented or kbo_gt(t, subst(d.r, s)):
                    return True
        return self.reducible(dirs, t[0]) or self.reducible(dirs, t[1])

    # ---- directions of an active equation
    def make_dirs(self, eid, o):
        got = self.dircache.get((eid, o))
        if got is not None:
            return got
        e = self.eqs[eid]
        if o == 1:
            got = [Dir(eid, 1, e.l, e.r, True)]
        elif o == -1:
            got = [Dir(eid, -1, e.r, e.l, True)]
        else:
            got = [Dir(eid, 1, e.l, e.r, False), Dir(eid, -1, e.r, e.l, False)]
        self.dircache[(eid, o)] = got
        return got

    def rebuild(self):
        self.cpdirs = []
        for eid, o in self.active.items():
            self.cpdirs += self.make_dirs(eid, o)
        # rewriting: smaller left sides first (cheap and general rules fire first)
        self.dirs = sorted((d for d in self.cpdirs if d.rw), key=lambda d: (size(d.l), d.eid))
        self.cache = {}

    # ---- critical pairs
    def overlaps(self, A: Dir, B: Dir, same: bool):
        la, ra = A.l, A.r
        k = A.mv + 1
        lb2, rb2 = shift(B.l, k), shift(B.r, k)
        ms = self.cfg["max_size"]
        out = []
        if A.sr > ms:
            return out
        for pos, sub, ssub, ctx in A.pos:
            if same and not pos:
                continue
            # sizes only grow under a substitution: the context of la around pos plus rb2 is a lower bound
            if A.sl - ssub + B.sr > ms:
                continue
            # cheaper lower bounds from a parallel walk (no unification): binding sizes of the variables
            lba: dict = {}
            lbb: dict = {}
            _lb_walk(sub, B.l, A.szl, B.szl, lba, lbb)
            if lba or lbb:
                if A.sr + sum(c * (lba.get(v, 1) - 1) for v, c in A.orr.items()) > ms:
                    continue
                if (A.sl - ssub + sum(c * (lba.get(v, 1) - 1) for v, c in ctx.items())
                        + B.sr + sum(c * (lbb.get(v, 1) - 1) for v, c in B.orr.items())) > ms:
                    continue
            sg = unify(sub, lb2)
            if sg is None:
                continue
            memo: dict = {}
            ss = _rs(A.sr, A.orr, 0, sg, memo)
            if ss > ms:
                continue
            st = _rs(A.sl, A.ol, 0, sg, memo) - _rs(B.sl, B.ol, k, sg, memo) + _rs(B.sr, B.orr, k, sg, memo)
            if st > ms:
                continue
            rm: dict = {}
            peak = resolve(la, sg, rm)
            s = resolve(ra, sg, rm)
            if not A.oriented and kbo_gt(s, peak):
                continue
            rbi = resolve(rb2, sg, rm)
            if not B.oriented and kbo_gt(rbi, resolve(lb2, sg, rm)):
                continue
            out.append((ss + st, s, replace(peak, pos, rbi), ("cp", A.eid, A.d, B.eid, B.d, pos)))
        return out

    def add_candidate(self, s, t, origin, bonus: int = 0):
        try:
            a, b = self.nf(s), self.nf(t)
        except (Limit, RecursionError):
            return
        if a == b:
            return
        ms = self.cfg["max_size"]
        sa, sb = size(a), size(b)
        if sa > ms or sb > ms:
            return
        k = eq_key(a, b)
        if k in self.seen:
            return
        self.seen.add(k)
        w = -1 if collapse_side(a, b) is not None else sa + sb - bonus
        self.stats["cps"] += 1
        self.push(w, origin, s, t)

    # ---- materialise a passive equation as a proved, normalised, canonical equation
    def base_chain(self, origin):
        if origin[0] == "ref":
            e = self.eqs[origin[1]]
            ident = {v: v for v in tvars(e.l) | tvars(e.r)}
            return [((), e.id, 1, ident)]
        _, ea, da, eb, db, pos = origin
        A, B = self.eqs[ea], self.eqs[eb]
        la, ra = (A.l, A.r) if da == 1 else (A.r, A.l)
        lb, rb = (B.l, B.r) if db == 1 else (B.r, B.l)
        k = max(maxvar(la), maxvar(ra)) + 1
        sg = unify(at(la, pos), shift(lb, k))
        s1 = {v: resolve(v, sg) for v in tvars(A.l) | tvars(A.r)}
        s2 = {v: resolve(v + k, sg) for v in tvars(B.l) | tvars(B.r)}
        return [((), ea, -da, s1), (pos, eb, db, s2)]

    def materialise(self, entry):
        _, _, origin, s, t = entry
        base = self.base_chain(origin)
        S: list = []
        T: list = []
        s2 = self.nf_rec(s, (), S)
        t2 = self.nf_rec(t, (), T)
        if s2 == t2:
            return None
        steps = [(p, e, -d, sg) for (p, e, d, sg) in reversed(S)] + base + T
        m = canon_map(s2, t2)
        extra: set = set()
        tvars(s2, extra)
        for (_, _, _, sg) in steps:
            for v in sg.values():
                tvars(v, extra)
        for v in sorted(extra):
            if v not in m:
                m[v] = len(m)
        l, r = subst(s2, m), subst(t2, m)
        steps = [(p, e, d, {x: subst(v, m) for x, v in sg.items()}) for (p, e, d, sg) in steps]
        return self.register(l, r, ("chain", steps))

    def subsumed(self, l, r) -> bool:
        for eid in self.active:
            e = self.eqs[eid]
            for a, b in ((e.l, e.r), (e.r, e.l)):
                s: dict = {}
                if match(a, l, s) and match(b, r, s):
                    return True
        return False

    # ---- the finite rule
    def fininv(self, eid):
        e = self.eqs[eid]
        out = []
        for vside, v, R in ((0, e.l, e.r), (1, e.r, e.l)):
            if not is_var(v) or v not in tvars(R):
                continue
            nv = occ(R, {})[v]
            cnt: dict = {}
            for pos, sub in fpos(R):
                if pos and v in tvars(sub):
                    cnt[sub] = cnt.get(sub, 0) + 1
            for f, c in cnt.items():
                if is_var(f) or c * occ(f, {})[v] != nv:
                    continue
                newl = subst(f, {v: replace_all(R, f, v)})
                if size(newl) > self.cfg["max_size"]:
                    continue
                out.append((vside, f, newl, v))
        for vside, f, newl, v in out:
            if self.stats["fininv"] >= self.cfg["fininv_max"]:
                return
            fid = self.register(newl, v, ("fininv", eid, vside, f))
            self.stats["fininv"] += 1
            self.add_candidate(newl, v, ("ref", fid), bonus=self.cfg["fininv_bonus"])

    # ---- activation
    def activate(self, eid):
        e = self.eqs[eid]
        o = 1 if kbo_gt(e.l, e.r) else (-1 if kbo_gt(e.r, e.l) else 0)
        nd = self.make_dirs(eid, o)
        for aid in list(self.active):
            a = self.eqs[aid]
            if self.reducible(nd, a.l) or self.reducible(nd, a.r):
                del self.active[aid]
                self.stats["reprocessed"] += 1
                self.seq += 1
                ent = (0, self.seq, ("ref", aid), a.l, a.r)
                heapq.heappush(self.heap_w, ent)
                heapq.heappush(self.heap_a, (self.seq, ent))
        self.active[eid] = o
        self.rebuild()
        self.stats["activated"] += 1
        if len(self.active) > self.cfg["max_active"]:
            raise Limit("active")
        new = [d for d in self.cpdirs if d.eid == eid]
        old = [d for d in self.cpdirs if d.eid != eid]
        cands = []
        for A in new:
            for B in new + old:
                cands += self.overlaps(A, B, A is B)
            self.check_time()
        for A in old:
            for B in new:
                cands += self.overlaps(A, B, False)
        self.check_time()
        cands.sort(key=lambda c: c[0])
        for _, s, t, origin in cands[: self.cfg["cp_limit"]]:
            self.add_candidate(s, t, origin)
        if self.cfg["fininv"]:
            self.fininv(eid)

    # ---- hints: proved by joinability under the current system, then used
    def try_hints(self):
        left = []
        for h in self.hints:
            s, t = h
            try:
                if self.nf(s) != self.nf(t):
                    left.append(h)
                    continue
                S: list = []
                T: list = []
                n1 = self.nf_rec(s, (), S)
                n2 = self.nf_rec(t, (), T)
            except (Limit, RecursionError):
                left.append(h)
                continue
            if n1 != n2:
                left.append(h)
                continue
            steps = S + [(p, e, -d, sg) for (p, e, d, sg) in reversed(T)]
            m = canon_map(s, t)
            extra: set = set()
            for (_, _, _, sg) in steps:
                for v in sg.values():
                    tvars(v, extra)
            for v in sorted(extra):
                if v not in m:
                    m[v] = len(m)
            steps = [(p, e, d, {x: subst(v, m) for x, v in sg.items()}) for (p, e, d, sg) in steps]
            hid = self.register(subst(s, m), subst(t, m), ("chain", steps))
            self.hints_proved.append(hid)
            e = self.eqs[hid]
            self.seq += 1
            ent = (-1, self.seq, ("ref", hid), e.l, e.r)
            heapq.heappush(self.heap_w, ent)
            heapq.heappush(self.heap_a, (self.seq, ent))
        self.hints = left

    # ---- main loop
    def run(self) -> dict:
        t0 = time.perf_counter()
        c0 = time.process_time()
        self.deadline = c0 + self.cfg["time"]
        x, t = self.law
        ax = self.register(x, t, ("ax",))
        self.seq += 1
        ent = (0, self.seq, ("ref", ax), x, t)
        heapq.heappush(self.heap_w, ent)
        heapq.heappush(self.heap_a, (self.seq, ent))
        status, final = "saturated", None
        try:
            while True:
                self.check_time()
                entry = self.pop()
                if entry is None:
                    break
                self.stats["selected"] += 1
                eid = self.materialise(entry)
                if eid is None:
                    continue
                e = self.eqs[eid]
                if collapse_side(e.l, e.r) is not None:
                    status, final = "collapse", eid
                    break
                if self.subsumed(e.l, e.r):
                    self.stats["subsumed"] += 1
                    continue
                self.activate(eid)
                if self.hints:
                    self.try_hints()
        except Limit as ex:
            status = f"limit:{ex}"
        except RecursionError:
            status = "limit:recursion"
        self.stats["secs"] = round(time.perf_counter() - t0, 3)
        self.stats["cpu"] = round(time.process_time() - c0, 3)
        self.stats["eqs"] = len(self.eqs)
        self.stats["active"] = len(self.active)
        if self.hints or self.hints_proved:
            self.stats["hints_proved"] = len(self.hints_proved)
            self.stats["hints_unproved"] = len(self.hints)
        res = {"status": status, "stats": dict(self.stats)}
        if final is not None:
            res["proof"] = self.export(final)
        return res

    # ---- proof export (strings; read by the checker and the Lean emitter)
    def export(self, final) -> dict:
        need, stack = set(), [final]
        while stack:
            i = stack.pop()
            if i in need:
                continue
            need.add(i)
            j = self.eqs[i].just
            if j[0] == "chain":
                stack += [st[1] for st in j[1]]
            elif j[0] == "fininv":
                stack.append(j[1])
        out = []
        for i in sorted(need):
            e = self.eqs[i]
            j = e.just
            if j[0] == "ax":
                just = {"rule": "ax"}
            elif j[0] == "fininv":
                just = {"rule": "fininv", "parent": j[1], "vside": "lhs" if j[2] == 0 else "rhs", "f": show(j[3])}
            else:
                just = {"rule": "chain", "steps": [
                    {"pos": "".join(str(c) for c in p), "eq": eid, "dir": d,
                     "sub": {f"v{x}": show(v) for x, v in sorted(sg.items())}}
                    for (p, eid, d, sg) in j[1]]}
            out.append({"id": i, "lhs": show(e.l), "rhs": show(e.r), "just": just})
        fe = self.eqs[final]
        return {"eqs": out, "final": final, "final_var_side": "lhs" if collapse_side(fe.l, fe.r) == 0 else "rhs",
                "n_fininv": sum(1 for e in out if e["just"]["rule"] == "fininv")}


def mirror(t):
    return t if t.__class__ is int else (mirror(t[1]), mirror(t[0]))


def prove(law, cfg: dict | None = None, hints: list | None = None) -> dict:
    """law = (0, t) canonical (protected.phase5.terms5.parse_law); hints = [(s, t)] proposed equations (used only
    once proved); returns {"status", "stats", "proof"?}"""
    return Prover(law, cfg, hints).run()
