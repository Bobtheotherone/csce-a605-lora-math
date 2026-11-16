"""Phase 6 channel C5: clause models on free trees (the Trace-Tree family, arXiv 2609.05690, sec. 3-4), with our own
sound checker.

Carrier: all finite trees built from countably many atoms by a free pairing constructor <a, b>.
Program: clauses  S(p1,q1,h1), ..., S(pm,qm,hm)  =>  C(pL, pR, pO)  (patterns over clause variables; pairs are <,>).
Semantics (least fixed point): C(a, b, o) iff some clause has an instance theta with theta(pL, pR, pO) = (a, b, o) and
every premise S(theta p, theta q, theta h) holds, where S(a, b, o) <=> o = <a, b> or C(a, b, o).
Operation: a.b = o if C(a, b, o), else <a, b>.

Checker (all steps sound; incompleteness only rejects):
  F   functionality: every clause's output variables occur in its head inputs; for every two clauses (a clause with a
      renamed copy of itself included) whose head inputs unify, the outputs coincide under the unifier.
  LAW x = t: symbolic evaluation of t over arbitrary trees with case splits.  At a node with inputs (A, B):
      - if some clause PROVABLY fires (its head matches (A, B) and each premise is Raw or a product already computed
        in this branch), the value is its output (unique by F);
      - otherwise the branch splits into: the free pair <A, B>, and, for each clause whose head UNIFIES with (A, B),
        its output under the unifier (premises ignored: an over-approximation of when clauses fire).
      At the root, every branch must provably fire with output x.  Unification uses the occurs check (a finite tree
      never contains itself), which closes the impossible branches.
Since the carrier has at least two atoms, a certified program gives a NONTRIVIAL model of the law.
"""
from __future__ import annotations

from itertools import combinations

from protected.phase5.rewrite5 import unify, subst, match

OFF = 1_000_000          # clause variables live in [OFF, OFF2); law variables are small; branch variables >= BR
OFF2 = 2_000_000
BR = 10_000_000


def is_var(t):
    return isinstance(t, int)


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if is_var(t):
        acc.add(t)
    elif isinstance(t, str):          # concrete atom (semantic test)
        return acc
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


def shift(t, k):
    return t + k if is_var(t) else (shift(t[0], k), shift(t[1], k))


class Clause:
    __slots__ = ("prem", "head")

    def __init__(self, prem, head):
        self.prem = [tuple(p) for p in prem]       # [(p, q, h)]
        self.head = tuple(head)                    # (pL, pR, pO)

    def all_vars(self):
        acc = set()
        for p, q, h in self.prem:
            tvars(p, acc); tvars(q, acc); tvars(h, acc)
        for u in self.head:
            tvars(u, acc)
        return acc

    def renamed(self, k):
        return Clause([(shift(p, k), shift(q, k), shift(h, k)) for p, q, h in self.prem],
                      tuple(shift(u, k) for u in self.head))


def _norm(clauses):
    """Rename every clause's variables to OFF + 0.. (disjoint from law variables)."""
    out = []
    for c in clauses:
        m = {v: OFF + i for i, v in enumerate(sorted(c.all_vars()))}
        out.append(Clause([(subst(p, m), subst(q, m), subst(h, m)) for p, q, h in c.prem],
                          tuple(subst(u, m) for u in c.head)))
    return out


def check_F(clauses, depth: int = 2):
    """Functionality.  For every two clauses (each clause with a renamed copy of itself included) whose head inputs
    unify, explore every way their premises can hold -- S(p, q, h) is either Raw (h = <p, q>) or produced by some
    clause whose head unifies with (p, q) and whose output unifies with h (that clause's own premises expanded to the
    given depth) -- and require the two outputs to be syntactically equal in every surviving branch.  Branches whose
    unifications fail (constructor clash, occurs check) are impossible and close."""
    fresh = [BR + 500_000_000]
    clauses = _norm(clauses)          # 09:58: renaming apart only works on normalised (>= OFF) clause variables
    for i, c1 in enumerate(clauses):
        for c2 in clauses[i:]:
            k = fresh[0]
            fresh[0] += 1_000
            c2r = Clause([(_ren(p, k), _ren(q, k), _ren(h, k)) for p, q, h in c2.prem],
                         tuple(_ren(u, k) for u in c2.head))
            mu = unify((c1.head[0], c1.head[1]), (c2r.head[0], c2r.head[1]))
            if mu is None:
                continue
            goals = [(g, depth) for g in c1.prem] + [(g, depth) for g in c2r.prem]
            try:
                ok = _F_explore(goals, mu, c1.head[2], c2r.head[2], clauses, fresh, [0])
            except TooManyBranches:
                return False, "functionality: too many branches"
            if not ok:
                return False, "two clause instances may give different outputs for the same inputs"
    return True, "ok"


def _F_explore(goals, sigma, o1, o2, clauses, fresh, count):
    count[0] += 1
    if count[0] > 20000:
        raise TooManyBranches()
    if subst(o1, sigma) == subst(o2, sigma):
        return True                                   # already forced equal: every extension keeps it
    if not goals:
        return False
    (p, q, h), d = goals[0]
    rest = goals[1:]
    p, q, h = subst(p, sigma), subst(q, sigma), subst(h, sigma)
    mu = unify(h, (p, q))                             # Raw
    if mu is not None and not _F_explore(rest, _compose(sigma, mu), o1, o2, clauses, fresh, count):
        return False
    for c in clauses:                                 # produced by a clause instance
        k = fresh[0]
        fresh[0] += 1_000
        cr = Clause([(_ren(a, k), _ren(b, k), _ren(o, k)) for a, b, o in c.prem], tuple(_ren(u, k) for u in c.head))
        mu = unify((p, (q, h)), (cr.head[0], (cr.head[1], cr.head[2])))
        if mu is None:
            continue
        more = [(g, d - 1) for g in cr.prem] if d > 0 else []
        if not _F_explore(more + rest, _compose(sigma, mu), o1, o2, clauses, fresh, count):
            return False
    return True


def _fires(A, B, clauses, facts, sigma):
    """Output of a clause that provably fires on (A, B) in this branch, or None."""
    for c in clauses:
        th = match((c.head[0], c.head[1]), (A, B), {})
        if th is None:
            continue
        res = _premises(c.prem, 0, th, facts, sigma)
        if res is not None:
            return subst(c.head[2], res)
    return None


def _premises(prem, i, th, facts, sigma):
    if i == len(prem):
        return th
    p, q, h = prem[i]
    pp, qq = subst(p, th), subst(q, th)
    # Raw: h = <p, q> (only when p and q are fully determined)
    if not _clausevars(pp) and not _clausevars(qq):
        t2 = dict(th)
        if match(h, (pp, qq), t2) is not None:
            r = _premises(prem, i + 1, t2, facts, sigma)
            if r is not None:
                return r
    # a product computed in this branch
    for (a, b, v) in facts:
        a, b, v = subst(a, sigma), subst(b, sigma), subst(v, sigma)
        t2 = dict(th)
        if match((p, (q, h)), (a, (b, v)), t2) is not None:
            r = _premises(prem, i + 1, t2, facts, sigma)
            if r is not None:
                return r
    return None


def _clausevars(t):
    return {v for v in tvars(t) if OFF <= v < OFF2}


def _compose(sigma, mu):
    out = {v: subst(t, mu) for v, t in sigma.items()}
    for v, t in mu.items():
        if v not in out:
            out[v] = t
    return out


class TooManyBranches(Exception):
    pass


def _embeds(g, goal, th=None, used=frozenset()):
    """Is there rho with rho(g) contained in goal (distinct atoms to distinct atoms)?  One-way matching."""
    if not g:
        return True
    for j, a in enumerate(goal):
        if j in used:
            continue
        t2 = match(g[0], a, dict(th or {}))
        if t2 is not None and _embeds(g[1:], goal, t2, used | {j}):
            return True
    return False


def _possible(prem, sigma, clauses, depth, fresh, anc=()):
    """Can the premises S(p, q, h) (under sigma) hold jointly for SOME instance?  Over-approximation (sound for
    closing branches): a premise holds by Raw (h unifies with <p, q>) or by a clause instance whose head unifies
    with (p, q) and whose output unifies with h, its own premises checked recursively to the given depth.
    10:35 (research agent, soundness re-derived in NOTEBOOK): CYCLIC BACK-LINKS.  If an ancestor goal on the current
    recursion path has an instance contained in this goal, this goal is impossible: every recursive call strictly
    decreases the multiset of least-fixed-point derivation ranks of the goal's atoms (Raw removes an atom, a clause
    inversion replaces it by premises of smaller rank), so a satisfiable bud would give the ancestor a satisfying
    instance of strictly smaller measure -- impossible by well-foundedness.  Running out of depth still returns
    True; no result is cached."""
    if not prem:
        return True
    goal = [subst((p, (q, h)), sigma) for p, q, h in prem]
    for g in anc:
        if len(g) <= len(goal) and _embeds(g, goal):
            return False
    anc = anc + (goal,)
    p, q, h = prem[0]
    p, q, h = subst(p, sigma), subst(q, sigma), subst(h, sigma)
    mu = unify(h, (p, q))
    if mu is not None and _possible(prem[1:], _compose(sigma, mu), clauses, depth, fresh, anc):
        return True
    for c in clauses:
        k = fresh[0]
        fresh[0] += 1_000
        cr = Clause([(_ren(a, k), _ren(b, k), _ren(o, k)) for a, b, o in c.prem], tuple(_ren(u, k) for u in c.head))
        mu = unify((p, (q, h)), (cr.head[0], (cr.head[1], cr.head[2])))
        if mu is None:
            continue
        s2 = _compose(sigma, mu)
        if depth > 0 and not _possible(cr.prem, s2, clauses, depth - 1, fresh, anc):
            continue
        if _possible(prem[1:], s2, clauses, depth, fresh, anc):
            return True
    return False


def check_law(law, clauses, max_branches: int = 20000, depth: int = 2):
    """Certify that the law x = t holds in the clause model.  Returns (ok, info)."""
    x, t = law
    if not is_var(x) or is_var(t):
        return False, "law must have the shape x = T"
    if any(v >= OFF for v in tvars(t) | {x}):
        return False, "law variables must be small integers"
    ok, msg = check_F(clauses, depth)
    if not ok:
        return False, msg
    nodes = []

    def post(u):
        if is_var(u):
            return
        post(u[0])
        post(u[1])
        nodes.append(u)
    post(t)
    counter = [0]
    fresh = [BR]

    def val(u, vals, sigma):
        return subst(u, sigma) if is_var(u) else subst(vals[id(u)], sigma)

    def explore(i, sigma, facts, vals, obl=()):
        # obl: premises of every exceptional choice made so far in this branch; they must hold JOINTLY, so they are
        # re-checked together whenever the branch substitution grows (10:40: checking each choice's premises only
        # at the moment of the choice missed contradictions created by later choices)
        n = nodes[i]
        A, B = val(n[0], vals, sigma), val(n[1], vals, sigma)
        if i == len(nodes) - 1:                       # root
            counter[0] += 1
            if counter[0] > max_branches:
                raise TooManyBranches()
            out = _fires(A, B, clauses, facts, sigma)
            if out is None:
                FAIL.update(A=A, B=B, x=subst(x, sigma), facts=[tuple(subst(u, sigma) for u in f) for f in facts])
                return False, f"root does not provably fire on inputs {A} , {B}"
            if out != subst(x, sigma):
                FAIL.update(A=A, B=B, x=subst(x, sigma), facts=[tuple(subst(u, sigma) for u in f) for f in facts])
                return False, f"root fires with {out}, not x"
            return True, "ok"
        out = _fires(A, B, clauses, facts, sigma)
        if out is not None:
            vals2 = dict(vals)
            vals2[id(n)] = out
            return explore(i + 1, sigma, facts + [(A, B, out)], vals2, obl)
        # free branch
        vals2 = dict(vals)
        vals2[id(n)] = (A, B)
        ok, why = explore(i + 1, sigma, facts + [(A, B, (A, B))], vals2, obl)
        if not ok:
            return ok, why
        # exceptional branches (a clause fires here; its premises join the branch's joint obligations)
        for c in clauses:
            k = fresh[0]
            fresh[0] += 1_000
            cr = Clause([(_ren(p, k), _ren(q, k), _ren(h, k)) for p, q, h in c.prem],
                        tuple(_ren(u, k) for u in c.head))
            mu = unify((A, B), (cr.head[0], cr.head[1]))
            if mu is None:
                continue
            s2 = _compose(sigma, mu)
            obl2 = tuple(obl) + tuple(cr.prem)
            if not _possible(list(obl2), s2, clauses, depth, fresh):
                continue                                  # these clause firings cannot all happen: branch closed
            outv = subst(cr.head[2], s2)
            vals3 = dict(vals)
            vals3[id(n)] = outv
            ok, why = explore(i + 1, s2, facts + [(A, B, outv)], vals3, obl2)
            if not ok:
                return ok, why
        return True, "ok"

    clauses = _norm(clauses)
    FAIL.clear()
    try:
        return explore(0, {}, [], {})
    except TooManyBranches:
        return False, "too many branches"
    except RecursionError:
        return False, "recursion"


FAIL: dict = {}      # details of the last failing branch (root inputs A, B; required output x; branch facts)


# ================================================================ p8 instrumentation (agent austin-lean-c, 2026-11-13)
# Everything above this line is a byte copy of protected/phase6/clause6.py.  check_law_trace repeats check_law's
# control flow exactly (same calls in the same order, same fresh-variable and branch counters) and also returns the
# tree of its reasoning.  Trace node kinds:
#   fire   a clause provably fires at node i: clause index, matcher theta, per-premise justification, output, next
#   root   the same at the root (output is the law's x under the branch substitution)
#   split  no clause provably fires: 'free' subtree (value <A, B>) and one entry per clause in 'exc':
#            closed = 'unify'     head does not unify with (A, B).  Patterns have one constructor and no constants,
#                                 so the only possible reason is the OCCURS CHECK
#            closed = 'premises'  _possible refused the joint premises (Raw/clause inversion to the depth, back-links)
#            closed = None        open branch: mu (unifier), out, next subtree
#   fail   the failing root (verdict False)
# Functionality (check_F) is run unchanged and is not traced.
def _premises_tr(prem, i, th, facts, sigma):
    if i == len(prem):
        return th, []
    p, q, h = prem[i]
    pp, qq = subst(p, th), subst(q, th)
    if not _clausevars(pp) and not _clausevars(qq):
        t2 = dict(th)
        if match(h, (pp, qq), t2) is not None:
            r = _premises_tr(prem, i + 1, t2, facts, sigma)
            if r is not None:
                return r[0], [("raw", i)] + r[1]
    for fi, (a, b, v) in enumerate(facts):
        a, b, v = subst(a, sigma), subst(b, sigma), subst(v, sigma)
        t2 = dict(th)
        if match((p, (q, h)), (a, (b, v)), t2) is not None:
            r = _premises_tr(prem, i + 1, t2, facts, sigma)
            if r is not None:
                return r[0], [("fact", i, fi)] + r[1]
    return None


def _fires_tr(A, B, clauses, facts, sigma):
    for ci, c in enumerate(clauses):
        th = match((c.head[0], c.head[1]), (A, B), {})
        if th is None:
            continue
        r = _premises_tr(c.prem, 0, th, facts, sigma)
        if r is not None:
            return subst(c.head[2], r[0]), ci, r[0], r[1]
    return None


def check_law_trace(law, clauses, max_branches: int = 20000, depth: int = 2):
    """check_law with a trace.  Returns (ok, info, trace); trace is None when the check stops before exploring."""
    x, t = law
    if not is_var(x) or is_var(t):
        return False, "law must have the shape x = T", None
    if any(v >= OFF for v in tvars(t) | {x}):
        return False, "law variables must be small integers", None
    ok, msg = check_F(clauses, depth)
    if not ok:
        return False, msg, None
    nodes = []

    def post(u):
        if is_var(u):
            return
        post(u[0])
        post(u[1])
        nodes.append(u)
    post(t)
    counter = [0]
    fresh = [BR]

    def val(u, vals, sigma):
        return subst(u, sigma) if is_var(u) else subst(vals[id(u)], sigma)

    def explore(i, sigma, facts, vals, obl=()):
        n = nodes[i]
        A, B = val(n[0], vals, sigma), val(n[1], vals, sigma)
        if i == len(nodes) - 1:                       # root
            counter[0] += 1
            if counter[0] > max_branches:
                raise TooManyBranches()
            r = _fires_tr(A, B, clauses, facts, sigma)
            if r is None:
                return False, f"root does not provably fire on inputs {A} , {B}", {"kind": "fail", "i": i, "A": A, "B": B}
            out, ci, th, just = r
            if out != subst(x, sigma):
                return False, f"root fires with {out}, not x", {"kind": "fail", "i": i, "A": A, "B": B, "out": out}
            return True, "ok", {"kind": "root", "i": i, "A": A, "B": B, "clause": ci, "theta": th, "prem": just,
                                "out": out}
        r = _fires_tr(A, B, clauses, facts, sigma)
        if r is not None:
            out, ci, th, just = r
            vals2 = dict(vals)
            vals2[id(n)] = out
            ok, why, sub = explore(i + 1, sigma, facts + [(A, B, out)], vals2, obl)
            return ok, why, {"kind": "fire", "i": i, "A": A, "B": B, "clause": ci, "theta": th, "prem": just,
                             "out": out, "next": sub}
        vals2 = dict(vals)
        vals2[id(n)] = (A, B)
        ok, why, sub = explore(i + 1, sigma, facts + [(A, B, (A, B))], vals2, obl)
        node = {"kind": "split", "i": i, "A": A, "B": B, "free": sub, "exc": []}
        if not ok:
            return ok, why, node
        for ci, c in enumerate(clauses):
            k = fresh[0]
            fresh[0] += 1_000
            cr = Clause([(_ren(p, k), _ren(q, k), _ren(h, k)) for p, q, h in c.prem],
                        tuple(_ren(u, k) for u in c.head))
            mu = unify((A, B), (cr.head[0], cr.head[1]))
            if mu is None:
                node["exc"].append({"clause": ci, "k": k, "closed": "unify"})
                continue
            s2 = _compose(sigma, mu)
            obl2 = tuple(obl) + tuple(cr.prem)
            if not _possible(list(obl2), s2, clauses, depth, fresh):
                node["exc"].append({"clause": ci, "k": k, "closed": "premises", "mu": mu})
                continue
            outv = subst(cr.head[2], s2)
            vals3 = dict(vals)
            vals3[id(n)] = outv
            ok, why, sub = explore(i + 1, s2, facts + [(A, B, outv)], vals3, obl2)
            node["exc"].append({"clause": ci, "k": k, "closed": None, "mu": mu, "out": outv, "next": sub})
            if not ok:
                return ok, why, node
        return True, "ok", node

    clauses = _norm(clauses)
    try:
        return explore(0, {}, [], {})
    except TooManyBranches:
        return False, "too many branches", None
    except RecursionError:
        return False, "recursion", None


def trace_stats(tr):
    """Counts of node kinds and closure reasons in a trace."""
    st = {"fire": 0, "root": 0, "split": 0, "fail": 0, "closed_unify": 0, "closed_premises": 0, "open_exc": 0}

    def walk(n):
        if n is None:
            return
        st[n["kind"]] += 1
        if n["kind"] == "fire":
            walk(n["next"])
        elif n["kind"] == "split":
            walk(n["free"])
            for e in n["exc"]:
                if e["closed"] == "unify":
                    st["closed_unify"] += 1
                elif e["closed"] == "premises":
                    st["closed_premises"] += 1
                else:
                    st["open_exc"] += 1
                    walk(e["next"])
    walk(tr)
    return st


def _ren(t, k):
    """Map clause variables (in [OFF, OFF2)) to fresh branch variables k + (v - OFF)."""
    if is_var(t):
        return k + (t - OFF) if OFF <= t < OFF2 else t
    return (_ren(t[0], k), _ren(t[1], k))


# ---------------------------------------------------------------- semantic test on concrete trees
def _subtrees(t, acc):
    acc.add(t)
    if isinstance(t, tuple):
        _subtrees(t[0], acc)
        _subtrees(t[1], acc)
    return acc


class Concrete:
    """Evaluate the clause model on concrete trees (atoms are strings).  Existential premise variables range over the
    subtrees of the inputs (exact for patterns whose witnesses are subtrees, which covers mask clauses)."""

    def __init__(self, clauses):
        self.clauses = _norm(clauses)
        self.memo = {}
        self.busy = set()

    def op(self, a, b, depth=0):
        key = (a, b)
        if key in self.memo:
            return self.memo[key]
        if key in self.busy or depth > 40:
            return (a, b)          # least fixed point: a fact cannot support itself through a cycle
        self.busy.add(key)
        try:
            return self._op(a, b, depth, key)
        finally:
            self.busy.discard(key)

    def _op(self, a, b, depth, key):
        outs = set()
        pool = sorted(_subtrees(b, _subtrees(a, set())), key=repr)
        for c in self.clauses:
            th = match((c.head[0], c.head[1]), (a, b), {})
            if th is None:
                continue
            for th2 in self._prem(c.prem, 0, th, pool, depth):
                o = subst(c.head[2], th2)
                if not _clausevars(o):
                    outs.add(o)
        if len(outs) > 1:
            raise ValueError(f"not functional at {a}, {b}: {outs}")
        r = outs.pop() if outs else (a, b)
        self.memo[key] = r
        return r

    def _prem(self, prem, i, th, pool, depth):
        if i == len(prem):
            yield th
            return
        p, q, h = prem[i]
        free = sorted(_clausevars(subst((p, (q, h)), th)))
        for vals in _assign(free, pool):
            t2 = dict(th)
            t2.update(vals)
            pp, qq, hh = subst(p, t2), subst(q, t2), subst(h, t2)
            if hh == (pp, qq) or self.op(pp, qq, depth + 1) == hh:
                yield from self._prem(prem, i + 1, t2, pool, depth)


def _assign(vs, pool):
    if not vs:
        yield {}
        return
    for t in pool:
        for rest in _assign(vs[1:], pool):
            d = {vs[0]: t}
            d.update(rest)
            yield d


def _rand_tree(rng, depth, atoms):
    if depth == 0 or rng.random() < 0.35:
        return rng.choice(atoms)
    return (_rand_tree(rng, depth - 1, atoms), _rand_tree(rng, depth - 1, atoms))


def semantic_test(law, clauses, trials=300, seed=0):
    """Evaluate the law on random assignments of concrete trees.  Returns (n_ok, n_bad, first_bad)."""
    import random
    rng = random.Random(seed)
    cm = Concrete(clauses)
    x, t = law
    nv = 1 + max(tvars(t) | {x})
    atoms = ["a", "b", "c"]
    ok = bad = 0
    first = None

    def ev(u, env):
        return env[u] if is_var(u) else cm.op(ev(u[0], env), ev(u[1], env))
    for _ in range(trials):
        env = {v: _rand_tree(rng, rng.randint(0, 3), atoms) for v in range(nv)}
        try:
            val = ev(t, env)
        except (RecursionError, ValueError) as e:
            bad += 1
            first = first or ("error", repr(e)[:120], env)
            continue
        if val == env[x]:
            ok += 1
        else:
            bad += 1
            first = first or ("mismatch", env)
    return ok, bad, first


# ---------------------------------------------------------------- Trace-Tree synthesis from a mask
def internal_nodes(t):
    out = []

    def post(u):
        if is_var(u):
            return
        post(u[0])
        post(u[1])
        out.append(u)
    post(t)
    return out


def mask_clause(law, mask):
    """mask: set of indices into the non-root internal nodes (post-order).  Returns a Clause."""
    x, t = law
    nodes = internal_nodes(t)[:-1]
    nv = 1 + max(tvars(t) | {x})
    rep = {}
    prem = []
    h_next = [nv]

    def r(u):
        if is_var(u):
            return u
        if id(u) in rep:
            return rep[id(u)]
        a, b = r(u[0]), r(u[1])
        if u in active:
            h = h_next[0]
            h_next[0] += 1
            prem.append((a, b, h))
            rep[id(u)] = h
            return h
        rep[id(u)] = (a, b)
        return (a, b)
    active = {id(nodes[i]) for i in mask}
    active = _IdSet(active)
    head = (r(t[0]), r(t[1]), x)
    return Clause(prem, head)


class _IdSet:
    def __init__(self, ids):
        self.ids = ids

    def __contains__(self, u):
        return id(u) in self.ids


def mask_search(law, max_mask: int = 4, max_branches: int = 5000):
    """Enumerate masks by size (Trace-Tree order) and return the first certified clause, or None."""
    x, t = law
    nodes = internal_nodes(t)[:-1]
    for size in range(0, min(max_mask, len(nodes)) + 1):
        for mask in combinations(range(len(nodes)), size):
            c = mask_clause(law, set(mask))
            ok, _ = check_law(law, [c], max_branches)
            if ok:
                return {"mask": list(mask), "clause": c}
    return None


def show_clause(c, names="xyzwuvabdefg"):
    def s(u):
        if is_var(u):
            return names[u] if u < len(names) else f"h{u}"
        return f"<{s(u[0])},{s(u[1])}>"
    prem = " & ".join(f"S({s(p)},{s(q)},{s(h)})" for p, q, h in c.prem)
    return (prem + " => " if prem else "") + f"C({s(c.head[0])},{s(c.head[1])},{s(c.head[2])})"
