"""Role C1 (swarm 2026-11-20): clause models BEYOND THE SINGLE MASK, by counterexample-guided synthesis (CEGIS).

General machinery, developed and tuned only on non-target laws (p8.common.dev_laws, extended firewall below); targets
are run afterwards with settings frozen in FROZEN (A1).  Human-written machinery, credited: the clause semantics and
the checker (protected.phase6.clause6, phase 6), the mask construction (Trace-Tree, arXiv 2609.05690, re-implemented
by the lab), the greedy patcher idea (clausedsl6.patch_program, phase 6) and everything in this file (role C1).

THE OBJECT.  A program P (Horn clauses over S and C) defines C_P as a least fixed point and a magma M_P on finite
binary trees over countably many atoms: a.b = o if C_P(a,b,o), else <a,b>; S(a,b,o) <=> o = <a,b> or C_P(a,b,o).
Distinct atoms are distinct elements, so M_P is nontrivial.  The law x = t holds in M_P iff t evaluates to x under
every assignment of trees.  A MASK program is the single clause mask_clause(L, m), L in {law, dual}; this module
searches programs of several clauses.

THE SYNTHESIS LOOP.  Hypothesis space H(L): programs  base + R  where base is a mask clause of L (or the union of two
mask clauses) and R is a set of repair clauses whose heads are read off counterexamples.
  * Symbolic oracle  failures(L, P): the case-split exploration of clause6.check_law, made exhaustive -- it returns
    EVERY failing root branch instead of the first (it calls clause6's own helpers _fires, _possible, _compose, _ren,
    _norm, check_F, so its branches are exactly the checker's, in the checker's order).  A failing branch is a
    symbolic counterexample: root inputs (A, B) as patterns, and the value x the law requires there.  Soundness of
    the bookkeeping: check_law explores the same tree in the same order and stops at the first failure, so "the
    oracle found a failure within N root branches" implies "check_law(max_branches >= N) rejects".
  * Concrete oracle: a failing branch's substitution, with distinct fresh atoms for its free variables, is a ground
    assignment; the independent evaluator p8.clausever.Model (own unifier and SLD solver) evaluates the law there.
    A failure is then a TRUE counterexample (P is not a model), not an artefact of the checker's incompleteness.
    Every true counterexample is kept per orientation and every later candidate is first run on all of them
    (CEGIS: a counterexample found for one candidate prunes the others).
  * Repair operators (each adds clauses C(A,B,x) with x a variable of A,B, so outputs are determined by inputs):
      batch   one patch per failing branch, all at once, premises = the branch's exceptional products that share a
              variable with the head (the patch fires only where that trace really occurs) -- or no premises;
      single  one patch for one chosen branch (the greedy patcher's move, but the branch is chosen, not the first);
      lgg     Plotkin least general generalisation of the patch heads of all failing branches that require x at the
              same input position: ONE clause covering the whole group and every instance between them (the
              inductive leap: a regress of ever deeper patches is replaced by its general term);
      union   two mask clauses of the same orientation (each covers the traces in which its inactive nodes are raw).
  * Search: beam search, programs ranked by (true counterexamples failed, symbolic failures, clauses).
Acceptance: ONLY protected.phase6.clause6.check_law(L, P, max_branches=20000, depth=2), then p8.clausever.run
re-checks (evidence, not proof).  The oracles only order and prune the search; they never accept.  A program
accepted for a law on which every mask is rejected by check_law at the same settings is a result outside the
single-mask family (recorded with the per-mask verdicts).

  python -m p8.beyondmask one --law "x = ..." [--cpu 60]
  python -m p8.beyondmask screen --tag S [--n N] [--cpu 40]       (dev: find non-target laws on which every mask fails)
  python -m p8.beyondmask compare --tag T [--cpu 60]              (dev: beyond vs the greedy arm at matched CPU)
  python -m p8.beyondmask targets --tag T                         (frozen settings; capped, resumable)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import subprocess
import sys
import threading
import time
from itertools import combinations
from pathlib import Path

from protected.phase5.rewrite5 import match, subst, unify
from protected.phase5.terms5 import class_key, dual, parse_law, show_law
from protected.phase6 import clause6 as C
from protected.phase6 import clausedsl6 as D
from p8 import common as K
from p8 import clausever as CV

OUT = K.LAB / "runs8" / "swarm" / "C1"
MB_ACCEPT = 20000          # the sweep's and clausebox's acceptance setting
DEPTH = 2

# Settings of the synthesiser.  FROZEN before any target run (A1); changed only by the dev phase, never after.
FROZEN = {
    "mb_search": 600,        # root-branch cap of the symbolic oracle during search
    "max_fail": 12,          # failing branches collected per oracle call
    "max_fail0": 1,          # ... for the masks of level 0 (the checker's own cost; the beam masks are re-run fully)
    "greedy_first": True,    # phase B: the greedy patcher's move at the search cap before the beam search
    "accept_share": 0.3,     # CPU share (of the law's cap) one deferred acceptance run may use
    "greedy_share": 0.3,     # CPU share phase B gets before the beam search (the rest of it runs afterwards)
    "call_share": 0.08,      # CPU share one search-oracle call may use (watchdog-enforced); costlier ones are dropped
    "ops": ["batch", "lgg", "single", "rlgg", "union"],      # repair operators of the beam search (ablations drop some)
    "beam": 6,               # programs kept per level
    "levels": 8,             # repair rounds per restart (restarts from the next block of masks until the CPU cap)
    "unions": 6,             # top masks per orientation whose pairwise unions are tried
    "singles": 3,            # single-branch patches tried per beam program
    "rlgg": 2,               # failing branches whose patch is generalised against every clause of the program
    "concrete": False,       # true-counterexample filter (off: p8.clausever's solver blew up exponentially inside one
                             # step on non-model programs, 2026-11-20 13:40; see the report)
    "max_clauses": 8,        # program size cap (the checker's functionality test is quadratic in clauses)
}


# ---------------------------------------------------------------- laws, masks (shared MASK FORMAT)
def orient(law, o):
    return law if o == "L" else dual(law)


def n_inner(L) -> int:
    return len(C.internal_nodes(L[1])) - 1


def mask_bits(n):
    """all masks, by size then lexicographically (Trace-Tree order); bits over internal_nodes(rhs)[:-1]"""
    for size in range(n + 1):
        for m in combinations(range(n), size):
            yield "".join("1" if i in m else "0" for i in range(n))


def mask_program(L, bits):
    return [C.mask_clause(L, {i for i, b in enumerate(bits) if b == "1"})]


def prog_text(L, prog) -> str:
    return D.show_program(prog, D.nvars(L))


def held_out(law_text: str) -> bool:
    return hashlib.sha256(str(class_key(parse_law(law_text))).encode()).hexdigest()[0] in "0123"


def canon_clause(c) -> str:
    """clause text up to renaming of variables (first occurrence order: head, then premises)"""
    m = {}

    def nm(v):
        if v not in m:
            m[v] = f"v{len(m)}"
        return m[v]

    def s(u):
        return nm(u) if isinstance(u, int) else f"<{s(u[0])},{s(u[1])}>"
    head = f"C({s(c.head[0])},{s(c.head[1])},{s(c.head[2])})"
    prem = sorted(f"S({s(p)},{s(q)},{s(h)})" for p, q, h in c.prem)
    return " & ".join(prem) + " => " + head


def canon_prog(prog) -> str:
    return " ; ".join(sorted(canon_clause(c) for c in prog))


# ---------------------------------------------------------------- the symbolic oracle
class Timeout(BaseException):
    """CPU deadline reached (BaseException: no `except Exception` on the way may swallow it)"""
    pass


class CallTimeout(BaseException):
    """one oracle or acceptance call exceeded its own CPU share (injected by the watchdog)"""
    pass


_WATCH = {"until": None}           # per-call CPU deadline read by the watchdog in _big_stack


def _capped(fn, cap, *a, **k):
    """fn(*a, **k) with at most `cap` CPU seconds (the watchdog injects CallTimeout); None on CallTimeout"""
    _WATCH["until"] = time.process_time() + cap
    try:
        return fn(*a, **k)
    except CallTimeout:
        return None
    finally:
        _WATCH["until"] = None


class _Enough(Exception):
    pass


def failures(L, prog, mb=2500, depth=DEPTH, max_fail=24, deadline=None, collect=None):
    """Every failing root branch of clause6.check_law's exploration of P (up to max_fail), in the checker's order.
    status: 'ok' (exploration complete, no failure: check_law at mb >= roots accepts), 'fails', 'F' (functionality
    check failed), 'too_many' (root cap reached; fails holds what was found before), 'recursion'."""
    x, t = L
    ok, msg = C.check_F(prog, depth)
    if not ok:
        return {"status": "F", "msg": msg, "fails": [], "roots": 0}
    nodes = C.internal_nodes(t)
    lawvars = sorted(C.tvars(t) | {x})
    clauses = C._norm(prog)
    counter, fresh, fails = [0], [C.BR], []

    def val(u, vals, sigma):
        return subst(u, sigma) if C.is_var(u) else subst(vals[id(u)], sigma)

    def explore(i, sigma, facts, vals, obl):
        n = nodes[i]
        A, B = val(n[0], vals, sigma), val(n[1], vals, sigma)
        if i == len(nodes) - 1:
            counter[0] += 1
            if counter[0] > mb:
                raise C.TooManyBranches()
            if deadline is not None and (counter[0] & 31) == 0 and time.process_time() > deadline:
                raise Timeout()
            out = C._fires(A, B, clauses, facts, sigma)
            xs = subst(x, sigma)
            if collect is not None and len(collect) < 5000:
                collect.append({v: subst(v, sigma) for v in lawvars})
            if out is None or out != xs:
                fails.append({"kind": "nofire" if out is None else "wrong", "A": A, "B": B, "x": xs, "out": out,
                              "facts": [tuple(subst(u, sigma) for u in f) for f in facts],
                              "sigma": {v: subst(v, sigma) for v in lawvars}, "root": counter[0]})
                if len(fails) >= max_fail:
                    raise _Enough()
            return
        out = C._fires(A, B, clauses, facts, sigma)
        if out is not None:
            vals2 = dict(vals)
            vals2[id(n)] = out
            explore(i + 1, sigma, facts + [(A, B, out)], vals2, obl)
            return
        vals2 = dict(vals)
        vals2[id(n)] = (A, B)
        explore(i + 1, sigma, facts + [(A, B, (A, B))], vals2, obl)
        for c in clauses:
            k = fresh[0]
            fresh[0] += 1_000
            cr = C.Clause([(C._ren(p, k), C._ren(q, k), C._ren(h, k)) for p, q, h in c.prem],
                          tuple(C._ren(u, k) for u in c.head))
            mu = unify((A, B), (cr.head[0], cr.head[1]))
            if mu is None:
                continue
            s2 = C._compose(sigma, mu)
            obl2 = tuple(obl) + tuple(cr.prem)
            if not C._possible(list(obl2), s2, clauses, depth, fresh):
                continue
            outv = subst(cr.head[2], s2)
            vals3 = dict(vals)
            vals3[id(n)] = outv
            explore(i + 1, s2, facts + [(A, B, outv)], vals3, obl2)

    status = "ok"
    try:
        explore(0, {}, [], {}, ())
        if fails:
            status = "fails"
    except _Enough:
        status = "fails"
    except C.TooManyBranches:
        status = "too_many"
    except RecursionError:
        status = "recursion"
    return {"status": status, "fails": fails, "roots": counter[0]}


# ---------------------------------------------------------------- repair operators
def _shares(f, hv):
    return (C.tvars(f[0]) | C.tvars(f[1]) | C.tvars(f[2])) & hv


def patch(f, premises=True):
    """C(A, B, x) for a failing branch whose root does not fire; None when x is not determined by A, B"""
    if f["kind"] != "nofire":
        return None
    A, B, xv = f["A"], f["B"], f["x"]
    hv = C.tvars(A) | C.tvars(B)
    if not (C.tvars(xv) <= hv):
        return None
    prem = [g for g in f["facts"] if g[2] != (g[0], g[1]) and _shares(g, hv)] if premises else []
    return C.Clause(prem, (A, B, xv))


def _paths(t, v, path=()):
    if isinstance(t, int):
        return [path] if t == v else []
    return _paths(t[0], v, path + (0,)) + _paths(t[1], v, path + (1,))


def lgg(terms):
    """Plotkin's least general generalisation of terms whose variables are disjoint across terms (rename apart first):
    each tuple of disagreeing subterms becomes one variable (the same tuple, the same variable)."""
    table = {}

    def go(ts):
        if all(isinstance(u, tuple) for u in ts):
            return (go(tuple(u[0] for u in ts)), go(tuple(u[1] for u in ts)))
        if ts not in table:
            table[ts] = len(table)
        return table[ts]
    return go(tuple(terms))


def _rename_apart(t, k):
    return t + k if isinstance(t, int) else (_rename_apart(t[0], k), _rename_apart(t[1], k))


def lgg_clause(heads):
    """the premise-free clause whose head is the LGG of the given heads (A, B, x); None when the generalised output is
    not a variable of the generalised inputs or both inputs are bare variables (C(a, b, a): a projection, which the
    law's own nontrivial models never need and which fires everywhere)"""
    terms = [_rename_apart((A, (B, X)), 1_000_000_000 * (i + 1)) for i, (A, B, X) in enumerate(heads)]
    A, (B, X) = lgg(terms)
    if not isinstance(X, int) or X not in (C.tvars(A) | C.tvars(B)):
        return None
    if isinstance(A, int) and isinstance(B, int):
        return None
    return C.Clause([], (A, B, X))


def lgg_patches(fails):
    """group the patchable failing branches by the input position of the required value x; one general clause per
    group of at least two branches (premise-free)"""
    groups = {}
    for f in fails:
        if f["kind"] != "nofire" or not isinstance(f["x"], int):
            continue
        ps = _paths((f["A"], f["B"]), f["x"])
        if not ps:
            continue
        groups.setdefault(min(ps), []).append(f)
    out = []
    for path, fs in sorted(groups.items()):
        if len(fs) < 2:
            continue
        terms = [_rename_apart(((f["A"], f["B"]), f["x"]), 1_000_000_000 * (i + 1)) for i, f in enumerate(fs)]
        (A, B), xv = lgg(terms)
        if not isinstance(xv, int) or xv not in (C.tvars(A) | C.tvars(B)):
            continue
        if isinstance(A, int) and isinstance(B, int):
            continue                        # C(a, b, a) or C(a, b, b): every product -- never a repair
        out.append(C.Clause([], (A, B, xv)))
    return out


# ---------------------------------------------------------------- the concrete oracle (p8.clausever, independent code)
def to_cv(prog):
    def t(u):
        return f"v{u}" if isinstance(u, int) else (t(u[0]), t(u[1]))
    return [([(t(p), t(q), t(h)) for p, q, h in c.prem], tuple(t(u) for u in c.head)) for c in prog]


def ground_env(sigma):
    atoms = {}

    def g(u):
        if isinstance(u, int):
            if u not in atoms:
                atoms[u] = f"a{len(atoms)}"
            return atoms[u]
        return (g(u[0]), g(u[1]))
    return {v: g(u) for v, u in sorted(sigma.items())}


class Undecided(Exception):
    pass


class NotFunctional(Exception):
    pass


def _ground(t):
    if isinstance(t, int):
        return False
    if isinstance(t, tuple):
        return _ground(t[0]) and _ground(t[1])
    return True


def _match_g(p, t, s):
    """one-way match of pattern p (int variables) against ground tree t (str atoms, tuple pairs); extends dict s"""
    if isinstance(p, int):
        b = s.get(p)
        if b is None:
            s[p] = t
            return s
        return s if b == t else None
    if isinstance(t, tuple) and isinstance(p, tuple):
        return None if _match_g(p[0], t[0], s) is None else _match_g(p[1], t[1], s)
    return None


def _inst(t, s):
    if isinstance(t, int):
        return s.get(t, t)
    if isinstance(t, str):
        return t
    return (_inst(t[0], s), _inst(t[1], s))


def _own_unify(a, b):
    """most general unifier with occurs check (ints are variables, str atoms, tuples pairs); idempotent dict or None.
    Own code, so that GroundModel shares nothing with the checker's modules."""
    s = {}

    def walk(t):
        while isinstance(t, int) and t in s:
            t = s[t]
        return t

    def occ(v, t):
        t = walk(t)
        if isinstance(t, int):
            return t == v
        return isinstance(t, tuple) and (occ(v, t[0]) or occ(v, t[1]))
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        x, y = walk(x), walk(y)
        if x == y and not isinstance(x, tuple):
            continue
        if isinstance(x, int):
            if occ(x, y):
                return None
            s[x] = y
        elif isinstance(y, int):
            if occ(y, x):
                return None
            s[y] = x
        elif isinstance(x, tuple) and isinstance(y, tuple):
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))
        elif x != y:
            return None

    def res(t):
        t = walk(t)
        return (res(t[0]), res(t[1])) if isinstance(t, tuple) else t
    return {v: res(v) for v in s}


def _own_norm(prog):
    out = []
    for c in prog:
        m = {}

        def r(u):
            if isinstance(u, int):
                if u not in m:
                    m[u] = 1_000_000 + len(m)
                return m[u]
            return (r(u[0]), r(u[1]))
        out.append(([(r(p), r(q), r(h)) for p, q, h in c.prem], tuple(r(u) for u in c.head)))
    return out


class GroundModel:
    """Exact evaluation of M_P on ground trees (role C1's own code; shares nothing with clause6's checker and nothing
    with p8.clausever's solver).  op(a, b): every clause whose head matches (a, b); premises S(p, q, h) are solved
      - with p, q determined: v = op(p, q) recursively; S holds iff h is <p, q> (raw) or v;
      - with h determined, p or q not: raw (h = <p, q>) by decomposition; the exceptional case needs an inversion,
        which is attempted only through a clause head that, unified with (p, q, h), leaves determined inputs;
      - otherwise: UNDECIDED.
    A success is a genuine derivation (S(p,q,<p,q>) holds by definition; an exceptional value is computed exactly).
    'Does not fire' is concluded only when every branch is refuted.  Reaching a pair under evaluation (a cycle),
    the step budget, or an undecidable premise makes the whole evaluation UNDECIDED, never a pass or a failure."""

    def __init__(self, prog, budget=20000):
        self.cl = _own_norm(prog)
        self.memo, self.busy = {}, set()
        self.steps, self.budget = 0, budget
        self.fresh = 6_000_000

    def op(self, a, b):
        k = (a, b)
        r = self.memo.get(k)
        if r is not None:
            return r
        if k in self.busy:
            raise Undecided("cycle")
        self.busy.add(k)
        try:
            outs = set()
            undecided = False
            for prem, head in self.cl:
                th = _match_g((head[0], head[1]), (a, b), {})
                if th is None:
                    continue
                try:
                    sol = self._solve(list(prem), th)
                except Undecided:
                    undecided = True
                    continue
                if sol is not None:
                    o = _inst(head[2], sol)
                    if not _ground(o):
                        undecided = True
                        continue
                    outs.add(o)
            if len(outs) > 1:
                raise NotFunctional(f"{len(outs)} outputs")
            if not outs and undecided:
                raise Undecided("premise")
            if outs and undecided:
                pass                              # a found output stands; another clause could only conflict (F)
            res = outs.pop() if outs else (a, b)
        finally:
            self.busy.discard(k)
        self.memo[k] = res
        return res

    def _tick(self):
        self.steps += 1
        if self.steps > self.budget:
            raise Undecided("budget")

    def _solve(self, prem, th):
        """the first substitution satisfying every premise, or None (all branches refuted); Undecided when no branch
        succeeded and some branch could not be decided"""
        if not prem:
            return th
        self._tick()
        # choose a premise with determined inputs, else one with a determined output
        idx = next((i for i, (p, q, h) in enumerate(prem) if _ground(_inst(p, th)) and _ground(_inst(q, th))), None)
        if idx is None:
            idx = next((i for i, (p, q, h) in enumerate(prem) if _ground(_inst(h, th))), None)
        if idx is None:
            raise Undecided("no determined premise")
        p, q, h = prem[idx]
        rest = prem[:idx] + prem[idx + 1:]
        pp, qq, hh = _inst(p, th), _inst(q, th), _inst(h, th)
        undecided = False
        cands = []                                   # (pattern, ground value) pairs to match
        if _ground(pp) and _ground(qq):
            v = self.op(pp, qq)                      # Undecided propagates: this premise cannot be evaluated
            cands = [(h, (pp, qq))] + ([] if v == (pp, qq) else [(h, v)])
        else:
            if isinstance(hh, tuple):                # raw: h = <p, q>
                cands.append(((p, q), hh))
            for cprem, chead in self.cl:             # exceptional: C(p', q', hh) through a clause head
                k = self.fresh
                self.fresh += 1000

                def ren(u, k=k):
                    return u + k if isinstance(u, int) else (ren(u[0]), ren(u[1]))
                mu = _own_unify((pp, (qq, hh)), (ren(chead[0]), (ren(chead[1]), ren(chead[2]))))
                if mu is None:
                    continue
                p2, q2 = _inst(pp, mu), _inst(qq, mu)
                if not (_ground(p2) and _ground(q2)):
                    undecided = True
                    continue
                try:
                    if (p2, q2) == hh or self.op(p2, q2) != hh:
                        continue
                except Undecided:
                    undecided = True
                    continue
                cands.append(((p, q), (p2, q2)))
        for pat, val in cands:
            t2 = _match_g(pat, val, dict(th))
            if t2 is None:
                continue
            try:
                r = self._solve(rest, t2)
            except Undecided:
                undecided = True
                continue
            if r is not None:
                return r
        if undecided:
            raise Undecided("premise")
        return None


def law_value(G, L, env):
    x, t = L

    def ev(u):
        return env[u] if isinstance(u, int) else G.op(ev(u[0]), ev(u[1]))
    return ev(t)


def concrete_ground(L, prog, envs, budget=20000):
    """the law on ground assignments with GroundModel: (failing indices, undecided count, nonfunctional count)"""
    bad, und, nonf = [], 0, 0
    G = GroundModel(prog, budget)
    for i, env in enumerate(envs):
        G.steps = 0
        try:
            v = law_value(G, L, env)
        except Undecided:
            und += 1
            G.memo = {k: r for k, r in G.memo.items()}    # memo holds only completed (exact) values
            continue
        except NotFunctional:
            nonf += 1
            bad.append(i)
            continue
        except RecursionError:
            und += 1
            continue
        if v != env[L[0]]:
            bad.append(i)
    return bad, und, nonf


class BModel(CV.Model):
    """p8.clausever.Model with a step budget per assignment: its SLD solver searches clause inversions to depth 8 and,
    when a head matches but the premises cannot hold, explores that whole space (minutes on 2026-11-20).  Over budget
    the answer is UNKNOWN, never a pass or a failure."""

    def __init__(self, clauses, max_depth=8, budget=4000):
        super().__init__(clauses, max_depth)
        self.steps, self.budget = 0, budget

    def _solve(self, goals, s, st):
        self.steps += 1
        if self.steps > self.budget:
            raise CV.Unknown("step budget")
        return super()._solve(goals, s, st)


def concrete(L, prog, envs, max_depth=8, budget=4000):
    """run the law on ground assignments in M_P (p8.clausever's evaluator, step-budgeted).  Returns
    (indices of failing assignments, unknown, nonfunctional, cycles)."""
    M = BModel(to_cv(prog), max_depth=max_depth, budget=budget)
    x, t = L
    bad, unk, nonf = [], 0, 0

    def ev(u, env):
        return env[u] if isinstance(u, int) else M.op(ev(u[0], env), ev(u[1], env))
    for i, env in enumerate(envs):
        M.steps = 0
        try:
            v = ev(t, env)
        except CV.Unknown:
            unk += 1
            continue
        except ValueError:
            nonf += 1
            bad.append(i)
            continue
        except RecursionError:
            unk += 1
            continue
        if v != env[x]:
            bad.append(i)
    return bad, unk, nonf, M.cycles


# ---------------------------------------------------------------- the synthesiser
class State:
    __slots__ = ("o", "prog", "kind", "res", "score", "cbad")

    def __init__(self, o, prog, kind):
        self.o, self.prog, self.kind = o, prog, kind
        self.res, self.score, self.cbad = None, None, 0


def _score(st):
    r = st.res
    if r["status"] in ("F", "recursion"):
        return None
    if any(f["kind"] == "wrong" for f in r["fails"]):
        return None                            # the root provably fires with a wrong value: no root repair helps
    nf = sum(1 for f in r["fails"] if patch(f) is not None)
    if nf < len(r["fails"]):
        return None                            # some failure cannot be repaired at the root
    if r["status"] == "expensive":
        return None
    extra = 0.5 if r["status"] == "too_many" else 0.0
    # tie-break: fewer premises first (a mask with fewer active nodes has a more specific head, fires less often)
    return (st.cbad, len(r["fails"]) + extra, len(st.prog), sum(len(c.prem) for c in st.prog))


class Synth:
    def __init__(self, law_text, cpu, cfg=None, log=None):
        self.cfg = dict(FROZEN)
        self.cfg.update(cfg or {})                 # overrides (ablations) on top of the frozen settings
        self.law_text = law_text
        self.L0 = parse_law(law_text)
        self.orient = {o: orient(self.L0, o) for o in ("L", "D") if D.x_ok(orient(self.L0, o))}
        self.t0 = time.process_time()
        self.cpu = cpu
        self.deadline = self.t0 + cpu
        self.pending = []
        self.seen = set()
        self.cex = {o: [] for o in self.orient}          # true counterexamples (ground assignments) per orientation
        self.cex_keys = {o: set() for o in self.orient}
        self.n_oracle = self.n_check = self.n_concrete = self.n_expensive = 0
        self.mask_status = {}
        self.log = log or (lambda *a: None)
        self.trace = []

    def left(self):
        return self.deadline - time.process_time()

    def oracle(self, st, max_fail=None):
        if self.left() <= 0:
            raise Timeout()
        L = self.orient[st.o]
        self.n_oracle += 1
        r = _capped(failures, self.cfg["call_share"] * self.cpu, L, st.prog, mb=self.cfg["mb_search"],
                    max_fail=max_fail or self.cfg["max_fail"], deadline=self.deadline)
        if r is None:                              # too costly to explore: dropped from the search
            self.n_expensive += 1
            r = {"status": "expensive", "fails": [], "roots": -1}
        st.res = r
        if self.cfg["concrete"]:
            self.harvest(st)
        st.score = _score(st)
        return st

    def harvest(self, st):
        """concretise the failing branches; keep those on which the independent evaluator sees the law fail"""
        L = self.orient[st.o]
        fresh = []
        for f in st.res["fails"][:8]:
            env = ground_env(f["sigma"])
            k = repr(sorted(env.items()))
            if k in self.cex_keys[st.o]:
                continue
            fresh.append((k, env))
        if not fresh:
            return
        bad, _, _, _ = concrete(L, st.prog, [e for _, e in fresh])
        for i in bad:
            k, env = fresh[i]
            self.cex_keys[st.o].add(k)
            self.cex[st.o].append(env)
        st.cbad += len(bad)

    def accept(self, st, cap=None):
        """the only acceptor: clause6.check_law at the sweep's settings.  When the search exploration was capped, the
        oracle first re-runs at the acceptance cap (interruptible, same exploration, at most `cap` CPU seconds) so
        that check_law is only called on a program it will finish"""
        L = self.orient[st.o]
        if st.res["status"] in ("too_many", "expensive"):
            self.n_oracle += 1
            cap = self.left() if cap is None else min(cap, self.left())
            r = _capped(failures, cap, L, st.prog, mb=MB_ACCEPT, max_fail=1, deadline=self.deadline)
            if r is None:
                return False, "attempt cap"
            if r["status"] != "ok":
                return False, r["status"]
        self.n_check += 1
        try:
            ok, why = C.check_law(L, st.prog, max_branches=MB_ACCEPT, depth=DEPTH)
        except RecursionError:
            ok, why = False, "recursion"
        return bool(ok), why

    def maybe_accept(self, st):
        """explorations that finished inside the search cap are accepted at once; those that hit the cap without a
        failure are queued (an acceptance run can cost a hundred times a search call)"""
        r = st.res
        if r["status"] == "ok":
            ok, why = self.accept(st)
            if ok:
                return self._done(st, why)
        elif (r["status"] == "too_many" and not r["fails"]) or (r["status"] == "expensive" and len(st.prog) == 1):
            self.pending.append(st)            # (a costly single clause: possibly a mask the sweep's caps missed)
        return None

    def try_pending(self):
        while self.pending:
            st = self.pending.pop(0)
            ok, why = self.accept(st, cap=self.cfg["accept_share"] * self.cpu)
            self.log("  pending", st.kind[-60:], ok, why)
            if ok:
                return self._done(st, why)
        return None

    def new(self, o, prog, kind):
        key = (o, canon_prog(prog))
        if key in self.seen:
            return None
        self.seen.add(key)
        return State(o, prog, kind)

    def run(self):
        res = {"law": self.law_text, "accepted": False}
        try:
            r = self._run()
            if r is not None:
                res.update(r)
        except Timeout:
            res["timeout"] = True
        except CallTimeout:                        # injected just after a capped call returned (a narrow race)
            res["timeout"] = True
            res["late_call_timeout"] = True
        res.update(cpu=round(time.process_time() - self.t0, 2), oracle_calls=self.n_oracle, checker_calls=self.n_check,
                   expensive_calls=self.n_expensive, concrete_runs=self.n_concrete,
                   true_cex={o: len(v) for o, v in self.cex.items()})
        return res

    def _done(self, st, why):
        L = self.orient[st.o]
        prog, dropped = list(st.prog), 0
        # irredundancy: drop clauses while check_law still accepts (so 'multi' means every clause is needed)
        changed = len(prog) > 1
        while changed and len(prog) > 1 and self.left() > 0:
            changed = False
            for j in range(len(prog)):
                cand = prog[:j] + prog[j + 1:]
                self.n_check += 1
                try:
                    ok, _ = C.check_law(L, cand, max_branches=MB_ACCEPT, depth=DEPTH)
                except RecursionError:
                    ok = False
                if ok:
                    prog, dropped, changed = cand, dropped + 1, True
                    break
        masks = {canon_prog(mask_program(L, b)) for b in mask_bits(n_inner(L))}
        family = "mask" if canon_prog(prog) in masks else "single-clause (not a mask)" if len(prog) == 1 else "multi-clause"
        return {"accepted": True, "kind": st.kind, "family": family, "orientation": st.o, "oriented_law": show_law(L),
                "program": prog_text(L, prog), "clauses": len(prog), "dropped_redundant": dropped,
                "search_program": prog_text(L, st.prog), "check_law": why}

    def rescore(self, sts):
        """true-counterexample counts against the current suite (cheap), then the symbolic score"""
        for st in sts:
            if self.cfg["concrete"] and self.cex[st.o]:
                self.n_concrete += 1
                st.cbad = len(concrete(self.orient[st.o], st.prog, self.cex[st.o])[0])
            if st.res is not None:
                st.score = _score(st)

    def _run(self):
        cfg = self.cfg
        # level 0: every mask of both orientations (the single-mask family)
        masks = []
        for o, L in self.orient.items():
            for bits in mask_bits(n_inner(L)):
                st = self.new(o, mask_program(L, bits), f"mask {o}:{bits}")
                if st is None:
                    continue
                self.oracle(st, max_fail=cfg["max_fail0"])
                self.mask_status[f"{o}:{bits}"] = st.res["status"]
                done = self.maybe_accept(st)
                if done:
                    return done
                if st.score is not None:
                    masks.append(st)
            self.log("orientation", o, "masks done, cpu", round(time.process_time() - self.t0, 1))
        # phase B: the greedy patcher's move, cheaply (search cap, not the acceptance cap): every repairable mask in
        # mask order plus the patch of its first failure (premises kept, then dropped), twice.  Time-sliced: it gets
        # cfg["greedy_share"] of the cap now and resumes after the beam search if time is left.
        self._gq = [(prem, st) for prem in (True, False) for st in masks] if cfg.get("greedy_first", True) else []
        done = self.phase_b(time.process_time() + cfg["greedy_share"] * self.cpu)
        if done:
            return done
        done = self.try_pending()
        if done:
            return done
        self.rescore(masks)                    # every mask against every true counterexample found meanwhile
        masks = [s for s in masks if s.score is not None]
        masks.sort(key=lambda s: s.score)
        self.log("masks", len(masks), "repairable; best", [(s.kind, s.score) for s in masks[:4]],
                 "true cex", {o: len(v) for o, v in self.cex.items()}, "cpu", round(time.process_time() - self.t0, 1))
        for st in masks[:cfg["beam"]]:         # full failure lists for the masks the beam will expand
            if len(st.res["fails"]) >= cfg["max_fail0"]:
                self.oracle(st)
        masks = [s for s in masks if s.score is not None]
        masks.sort(key=lambda s: s.score)
        # unions of the closest masks (same orientation)
        unions = []
        for o in (self.orient if "union" in cfg["ops"] else []):
            top = [s for s in masks if s.o == o][:cfg["unions"]]
            for a, b in combinations(top, 2):
                st = self.new(o, a.prog + b.prog, f"union {a.kind[5:]}+{b.kind[5:]}")
                if st is not None:
                    unions.append(st)
        starts = list(masks)
        found = self.evaluate(unions, starts, len(unions))
        if found:
            return found
        starts.sort(key=lambda s: s.score)
        # anytime beam search with restarts: the next block of starting programs once a beam dies out
        for rnd in range(10 ** 6):
            beam = starts[rnd * cfg["beam"]:(rnd + 1) * cfg["beam"]]
            if not beam:
                break
            for level in range(cfg["levels"]):
                kids = []
                for st in beam:
                    for prog, kind in self.expand(st):
                        ch = self.new(st.o, prog, f"{st.kind} | {kind}")
                        if ch is not None:
                            ch.score = st.score        # provisional (parent's), replaced by the oracle's
                            kids.append(ch)
                if not kids:
                    break
                nxt = []
                found = self.evaluate(kids, nxt, 2 * cfg["beam"])
                if found:
                    return found
                if not nxt:
                    break
                nxt.sort(key=lambda s: s.score)
                beam = nxt[:cfg["beam"]]
                self.log("round", rnd, "level", level, "kids", len(kids), "kept", len(nxt), "best",
                         [(s.kind[-48:], s.score) for s in beam[:3]], "cpu", round(time.process_time() - self.t0, 1))
            done = self.try_pending()
            if done:
                return done
        done = self.phase_b(self.deadline)          # the rest of phase B, if the beam search died out early
        return done or self.try_pending()

    def phase_b(self, until):
        while self._gq and time.process_time() < until:
            prem, st = self._gq.pop(0)
            cur = st
            for step in range(2):
                f = next((f for f in cur.res["fails"] if patch(f) is not None), None)
                if f is None:
                    break
                ch = self.new(cur.o, cur.prog + [patch(f, prem)], f"{cur.kind} | g{'+p' if prem else ''}")
                if ch is None:
                    break
                self.oracle(ch, max_fail=1)
                done = self.maybe_accept(ch)
                if done:
                    return done
                if ch.score is None:
                    break
                cur = ch
        self.log("phase B paused/done, left", len(self._gq), "cpu", round(time.process_time() - self.t0, 1),
                 "pending", len(self.pending))
        return None

    def evaluate(self, cands, into, k_eval):
        """concrete pre-ranking (true counterexamples failed, then the parent's score), then the symbolic oracle on the
        k_eval best; survivors are appended to `into`"""
        if self.cfg["concrete"]:
            for ch in cands:
                if self.cex[ch.o]:
                    self.n_concrete += 1
                    ch.cbad = len(concrete(self.orient[ch.o], ch.prog, self.cex[ch.o])[0])
        cands.sort(key=lambda s: (s.cbad, s.score[1] if s.score else 99, len(s.prog)))
        outcome = {}
        for ch in cands[:k_eval]:
            self.oracle(ch)
            done = self.maybe_accept(ch)
            if done:
                return done
            r = ch.res
            tag = r["status"] if r["status"] != "fails" else (
                "wrong" if any(f["kind"] == "wrong" for f in r["fails"]) else
                "unpatchable" if ch.score is None else "fails")
            outcome[tag] = outcome.get(tag, 0) + 1
            if ch.score is not None:
                into.append(ch)
        self.log("  evaluated", min(k_eval, len(cands)), "of", len(cands), outcome)
        return None

    def expand(self, st):
        fs = [f for f in st.res["fails"] if f["kind"] == "nofire"]
        room = self.cfg["max_clauses"] - len(st.prog)
        if not fs or room <= 0:
            return []
        out = []
        ops = self.cfg["ops"]
        for prem, tag in ((True, "batch+p"), (False, "batch")):
            if "batch" not in ops:
                break
            ps = _subsume(_dedupe([patch(f, prem) for f in fs]))[:room]
            if ps:
                out.append((st.prog + ps, f"{tag}{len(ps)}"))
        g = lgg_patches(fs) if "lgg" in ops else []
        if g:
            rest = [patch(f, True) for f in fs if not any(match((c.head[0], (c.head[1], c.head[2])),
                                                                (f["A"], (f["B"], f["x"])), {}) is not None for c in g)]
            add = (g + _subsume(_dedupe(rest)))[:room]
            out.append((st.prog + add, f"lgg{len(g)}+{len(add) - len(g)}"))
        for f in (fs[:self.cfg["singles"]] if "single" in ops else []):
            out.append((st.prog + [patch(f, True)], "single+p"))
        # regress generalisation: a patch that makes the next failure one level deeper is replaced, together with
        # that next failure's patch, by their least general generalisation (the general term of the regress);
        # against the base clause this yields a generalised base
        for f in (fs[:self.cfg["rlgg"]] if "rlgg" in ops else []):
            if patch(f) is None:
                continue
            hf = (f["A"], f["B"], f["x"])
            for j, r in enumerate(st.prog):
                g = lgg_clause([r.head, hf])
                if g is None:
                    continue
                out.append((st.prog[:j] + st.prog[j + 1:] + [g], f"rlgg{j}"))
        return out


def _dedupe(clauses):
    seen, out = set(), []
    for c in clauses:
        if c is None:
            continue
        k = canon_clause(c)
        if k not in seen:
            seen.add(k)
            out.append(c)
    return out


def _subsume(clauses):
    """drop a clause whose head and premises are an instance of another clause's (the general one fires wherever the
    specific one does, with the same output)"""
    keep = []
    for i, c in enumerate(clauses):
        hc = (c.head[0], (c.head[1], c.head[2]))
        dominated = False
        for j, d in enumerate(clauses):
            if i == j or d.prem:
                continue                       # only premise-free general clauses dominate (safe and cheap)
            if match((d.head[0], (d.head[1], d.head[2])), hc, {}) is not None:
                dominated = True               # (identical clauses were removed by _dedupe before)
                break
        if not dominated:
            keep.append(c)
    return keep


# ---------------------------------------------------------------- evidence for an accepted program
def every_mask_verdict(law_text, cpu_cap=600.0):
    """check_law (acceptance settings) on every mask of both orientations: the 'beyond the single mask' claim"""
    L0 = parse_law(law_text)
    out, t0 = {}, time.process_time()
    for o in ("L", "D"):
        L = orient(L0, o)
        if not D.x_ok(L):
            out[o] = "not x_ok"
            continue
        for bits in mask_bits(n_inner(L)):
            if time.process_time() - t0 > cpu_cap:
                out[f"{o}:{bits}"] = "not run (cap)"
                continue
            try:
                ok, why = C.check_law(L, mask_program(L, bits), max_branches=MB_ACCEPT, depth=DEPTH)
            except RecursionError:
                ok, why = False, "recursion"
            out[f"{o}:{bits}"] = "ACCEPTED" if ok else why[:60]
    return out


def _small_trees(atoms, max_nodes):
    by = {0: list(atoms)}
    for n in range(1, max_nodes + 1):
        by[n] = [(l, r) for k in range(n) for l in by[k] for r in by[n - 1 - k]]
    return [t for n in range(max_nodes + 1) for t in by[n]]


def ground_evidence(law_text, o, prog_txt, n_small=12000, seed=0):
    """Independent concrete re-check of an accepted program with GroundModel (own code): (a) assignments of small
    trees (atoms a, b, at most two inner nodes: exhaustive when there are at most n_small, else a seeded sample);
    (b) every root branch of the checker's exploration, instantiated with distinct fresh atoms (these exercise the
    exceptional products).  Counts: ok, bad, undecided, and how many evaluations fired an exceptional product."""
    import itertools
    L = orient(parse_law(law_text), o)
    prog = D.parse_program(prog_txt, D.nvars(L))
    x, t = L
    vs = sorted(C.tvars(t) | {x})
    small = _small_trees(["a", "b"], 2)
    if len(small) ** len(vs) <= n_small:
        envs_a = [dict(zip(vs, c)) for c in itertools.product(small, repeat=len(vs))]
    else:
        rng = random.Random(seed)
        envs_a = [{v: rng.choice(small) for v in vs} for _ in range(n_small)]
    col = []
    failures(L, prog, mb=MB_ACCEPT, max_fail=1, collect=col)
    envs_b = [ground_env(sg) for sg in col]
    out = {}
    for name, envs in (("small", envs_a), ("branches", envs_b)):
        G = GroundModel(prog)
        st = {"n": len(envs), "ok": 0, "bad": 0, "undecided": 0, "nonfunctional": 0, "fired": 0}
        for env in envs:
            G.steps = 0
            before = sum(1 for k, v in G.memo.items() if v != k)
            try:
                v = law_value(G, L, env)
            except Undecided:
                st["undecided"] += 1
                continue
            except NotFunctional:
                st["nonfunctional"] += 1
                continue
            except RecursionError:
                st["undecided"] += 1
                continue
            st["ok" if v == env[x] else "bad"] += 1
            if sum(1 for k, v2 in G.memo.items() if v2 != k) > before:
                st["fired"] += 1
        st["exceptional_pairs"] = sum(1 for k, v in G.memo.items() if v != k)
        out[name] = st
    out["verdict"] = ("FAIL" if any(out[k]["bad"] or out[k]["nonfunctional"] for k in ("small", "branches")) else
                      "PASS" if out["branches"]["ok"] > 0 else "UNDECIDED")
    return out


def mask_counterexamples(law_text, per_mask=8):
    """For every mask of both orientations: a TRUE counterexample (a ground assignment on which GroundModel decides
    that the law fails under that mask), searched among the concretised failing branches of the checker's
    exploration.  'none' means no decisive counterexample was found (not that the mask is a model)."""
    L0 = parse_law(law_text)
    out = {}
    for o in ("L", "D"):
        L = orient(L0, o)
        if not D.x_ok(L):
            continue
        for bits in mask_bits(n_inner(L)):
            prog = mask_program(L, bits)
            r = failures(L, prog, mb=MB_ACCEPT, max_fail=per_mask)
            if r["status"] == "F":
                out[f"{o}:{bits}"] = "not functional (check_F)"
                continue
            found = None
            G = GroundModel(prog)
            for f in r["fails"]:
                env = ground_env(f["sigma"])
                G.steps = 0
                try:
                    v = law_value(G, L, env)
                except NotFunctional:
                    found = {"env": {D.LAWNAMES[k]: CV.show(u) for k, u in env.items()}, "value": "not functional"}
                    break
                except (Undecided, RecursionError):
                    continue
                if v != env[L[0]]:
                    found = {"env": {D.LAWNAMES[k]: CV.show(u) for k, u in env.items()}, "value": CV.show(v)}
                    break
            out[f"{o}:{bits}"] = found or "none"
    return out


def recheck(rec, trials=2000):
    """p8.clausever (independent evaluator) on the accepted program"""
    try:
        r = CV.run(rec["oriented_law"], rec["program"], trials, 0)
        return {k: r[k] for k in ("verdict", "exhaustive_small", "random_adversarial", "targeted_inner", "cycles", "secs")}
    except Exception as e:                                    # evidence only; a crash is recorded, never hidden
        return {"verdict": "ERROR", "error": repr(e)[:200]}


# ---------------------------------------------------------------- the greedy arm (control), CPU-capped
class _CpuSearch:
    pass


def greedy_arm(law_text, cpu, budget=10 ** 9):
    """p8.variants.greedy through a TimedSearch whose deadline is CPU time (the machine is shared: wall time would
    favour whichever arm ran on a quieter minute).  Settings as in p8.clausebox.solve: max_branches 20000, depth 2."""
    from p8 import variants as V
    from p8.probe_depth import TimedSearch, Timeout as T2

    class CpuSearch(TimedSearch):
        def check(self, o, prog):
            if time.process_time() > self.deadline:
                raise T2()
            return V.Search.check(self, o, prog)
    t0 = time.process_time()
    L = parse_law(law_text)
    s = CpuSearch(L, MB_ACCEPT, DEPTH, t0 + cpu)
    rec = {"law": law_text, "accepted": False}
    try:
        r = V.greedy(s, budget)
    except (T2, Timeout):
        r = None
        rec["timeout"] = True
    if r is not None:
        o, prog, kind = r
        LL = s.orient[o]
        rec.update(accepted=True, kind=kind, orientation=o, oriented_law=show_law(LL), program=V.text(LL, prog),
                   clauses=len(prog))
    rec.update(cpu=round(time.process_time() - t0, 2), checker_calls=s.calls)
    return rec


# ---------------------------------------------------------------- firewall for development
def dev_firewall():
    """keys never used for development: p8.common.firewall_keys() plus every ALPS AUSTIN_PROVEN law, every ALPS-OPEN
    class (runs8/sets/open_all.json) and every hard-tier class (runs8/sets/hard_all.json)"""
    bad = set(K.firewall_keys())
    st = json.loads((K.LAB / "runs8/alps_status.json").read_text())["rows"]
    bad |= {K.key(parse_law(r["law"])) for r in st if r["status"] in ("AUSTIN_PROVEN", "OPEN", "NO_FINITE_MODEL")}
    for nm in ("open_all", "hard_all"):
        bad |= {K.key(parse_law(t)) for t in json.loads((K.LAB / f"runs8/sets/{nm}.json").read_text())["laws"].values()}
    return bad


# ---------------------------------------------------------------- workers (one law per subprocess, hard wall cap)
def _big_stack(fn, *a, cpu_cap=None):
    """run fn(*a) in a thread with a large stack.  With cpu_cap: a watchdog injects Timeout into the thread once this
    process has used cpu_cap more CPU seconds (the checker's own loops never look at a clock, so a cooperative
    deadline alone overran by minutes on 2026-11-20)."""
    import ctypes
    out = {}

    def run():
        try:
            out["r"] = fn(*a)
        except Timeout:
            out["r"] = {"timeout": True, "hard_stop": True}
        except BaseException as e:                            # recorded
            out["r"] = {"error": repr(e)[:300]}
    threading.stack_size(128 * 1024 * 1024)
    th = threading.Thread(target=run, daemon=True)
    c0 = time.process_time()
    th.start()
    fired = False
    while th.is_alive():
        th.join(0.1)
        if cpu_cap is not None and not fired and th.is_alive() and time.process_time() - c0 > cpu_cap:
            ctypes.pythonapi.PyThreadState_SetAsyncExc(ctypes.c_ulong(th.ident), ctypes.py_object(Timeout))
            fired = True
            continue
        u = _WATCH["until"]
        if u is not None and th.is_alive() and time.process_time() > u:
            _WATCH["until"] = None
            ctypes.pythonapi.PyThreadState_SetAsyncExc(ctypes.c_ulong(th.ident), ctypes.py_object(CallTimeout))
    r = out.get("r", {"error": "no result"})
    if fired and isinstance(r, dict):
        r.setdefault("hard_stop", True)
        r.setdefault("cpu", round(time.process_time() - c0, 2))
    return r


def cmd_one(a):
    # normal (default) priority: on 2026-11-20 47 of the 61 python processes on the shared machine ran at normal
    # priority and a below-normal process received about a tenth of a core
    cfg = json.loads(a.cfg) if a.cfg else None
    arms = a.arms.split(",")
    rec = {"id": a.id, "law": a.law}
    logf = open(a.log, "a") if a.log else None

    def log(*x):
        if logf:
            logf.write(time.strftime("%H:%M:%S ") + " ".join(str(u) for u in x) + "\n")
            logf.flush()
    log("START", a.id, a.law, "arms", a.arms, "cpu", a.cpu)
    for arm in arms:
        if arm == "beyond":
            r = _big_stack(lambda: Synth(a.law, a.cpu, cfg, log=log).run(), cpu_cap=a.cpu + 3)
        elif arm == "nolgg":                       # ablation: the beyond arm without the generalisation operators
            ab = dict(cfg or {}, ops=["batch", "single", "union"])
            r = _big_stack(lambda: Synth(a.law, a.cpu, ab, log=log).run(), cpu_cap=a.cpu + 3)
        elif arm == "greedy":
            r = _big_stack(greedy_arm, a.law, a.cpu, cpu_cap=a.cpu + 3)
        else:
            continue
        log(arm, json.dumps(r, default=str)[:600])
        if r.get("accepted") and a.evidence:
            o = {"law": "L", "dual": "D"}.get(r["orientation"], r["orientation"])
            r["ground"] = _big_stack(ground_evidence, a.law, o, r["program"], cpu_cap=300)
            log("ground", json.dumps(r["ground"], default=str)[:400])
            r["clausever"] = _big_stack(recheck, r, cpu_cap=300)
            log("clausever", json.dumps(r["clausever"], default=str)[:400])
            if r.get("family", "mask") != "mask":    # (f1 tested the search-path label here: a bug, see the report)
                r["every_mask"] = _big_stack(every_mask_verdict, a.law, cpu_cap=900)
                r["mask_cex"] = _big_stack(mask_counterexamples, a.law, cpu_cap=600)
                log("every_mask", sum(1 for v in r["every_mask"].values() if v == "ACCEPTED"), "accepted of",
                    len(r["every_mask"]), "| masks with a true counterexample",
                    sum(1 for v in r["mask_cex"].values() if isinstance(v, dict)) if isinstance(r["mask_cex"], dict) else r["mask_cex"])
        rec[arm] = r
    rec["proc_cpu"] = round(time.process_time(), 2)          # everything this law's process used, evidence included
    print("REC " + json.dumps(rec, default=str), flush=True)
    log("END", rec["proc_cpu"])
    return 0


def run_pool(jobs, out_path, workers, wall_cap, cpu_total=None, extra=(), reserve=0.0):
    """jobs: [(id, law_text)]; one subprocess per law (at most `workers` at a time); appends REC lines to out_path;
    resumable (ids already in out_path are skipped); stops starting new laws once cpu_total CPU-seconds were used"""
    done = set()
    used = 0.0

    def cost(r):
        """CPU seconds of a law's process (evidence included); a killed process is charged its wall time"""
        if "proc_cpu" in r:
            return r["proc_cpu"]
        if r.get("killed"):
            return r.get("wall", 0)
        return sum(r.get(k, {}).get("cpu", 0) for k in ("beyond", "greedy", "nolgg") if isinstance(r.get(k), dict))
    if out_path.exists():
        for line in out_path.read_text().splitlines():
            r = json.loads(line)
            done.add(r["id"])
            used += cost(r)
    todo = [(i, t) for i, t in jobs if i not in done]
    K.log(f"{len(todo)} laws to run of {len(jobs)}; CPU used so far {used:.0f}s")
    env = dict(os.environ)
    py = sys.executable
    running = []
    with out_path.open("a") as fh:
        while todo or running:
            if cpu_total is not None and used + reserve > cpu_total and not running:
                K.log(f"CPU cap {cpu_total}s reached ({used:.0f}s used): stopping (resumable)")
                break
            while todo and len(running) < workers and (cpu_total is None or used + (len(running) + 1) * reserve <= cpu_total):
                if not K.on_ac():
                    K.log("on battery: stopping (resumable)")
                    todo = []
                    break
                i, t = todo.pop(0)
                mod = __spec__.name if __spec__ is not None else "p8.beyondmask"    # a frozen copy runs itself
                logdir = out_path.parent / "logs" / out_path.stem
                logdir.mkdir(parents=True, exist_ok=True)
                cmd = [py, "-m", mod, "one", "--id", i, "--law", t, "--log",
                       str(logdir / (i.replace(":", "_") + ".log"))] + list(extra)
                p = subprocess.Popen(cmd, cwd=str(K.LAB), env=env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
                running.append((p, i, t, time.time()))
            time.sleep(0.5)
            for item in list(running):
                p, i, t, ts = item
                if p.poll() is None and time.time() - ts < wall_cap:
                    continue
                if p.poll() is None:
                    p.kill()
                    p.wait()
                    rec = {"id": i, "law": t, "killed": True, "wall": round(time.time() - ts, 1)}
                else:
                    outp = p.stdout.read()
                    lines = [l for l in outp.splitlines() if l.startswith("REC ")]
                    rec = json.loads(lines[-1][4:]) if lines else {"id": i, "law": t, "error": "no REC", "rc": p.returncode}
                    rec["wall"] = round(time.time() - ts, 1)
                running.remove(item)
                used += cost(rec)
                fh.write(json.dumps(rec, default=str) + "\n")
                fh.flush()
                b, g = rec.get("beyond", {}), rec.get("greedy", {})
                K.log(f"{i}: beyond {'OK ' + b.get('kind', '')[:50] if b.get('accepted') else 'no'} ({b.get('cpu')}s)"
                      f" | greedy {'OK ' + g.get('kind', '') if g.get('accepted') else 'no'} ({g.get('cpu')}s)"
                      f" | wall {rec['wall']}s | CPU used {used:.0f}s")
    return used


def dev_jobs(split="train", which="heldout", n=None, seed="C1|dev"):
    """non-target development laws: dev_laws(split, HARD) minus the extended firewall; 'heldout' = the sha256 rule's
    held-out laws (evaluation), 'tuning' = the others.  Fixed random order."""
    fw = dev_firewall()
    pool = [t for _, t in K.dev_laws(split, ("HARD",)) if K.key(parse_law(t)) not in fw]
    pool = [t for t in pool if held_out(t) == (which == "heldout")]
    random.Random(seed).shuffle(pool)
    pool = pool[:n] if n else pool
    return [(f"dev:{split}:{hashlib.sha256(t.encode()).hexdigest()[:10]}", t) for t in pool]


def target_jobs():
    """hard-tier laws the 2026-11-16 sweep did not accept and the budget probe did not accept, minus laws accepted
    anywhere else in the lab's clause records (runs8/clause/r10_s0_vet.jsonl, open_probe.jsonl).  Order fixed in
    advance: stratum 1 = sweep rows that spent their call budget without a timeout (every tried mask failed fast),
    stratum 2 = timed-out or killed rows; seeded random order inside each stratum."""
    ol = {e["id"]: e["law"] for e in K.open_list()["entries"]}
    sw = [json.loads(x) for x in (K.LAB / "runs8/sweep/clause.jsonl").read_text().splitlines()]
    bp = {json.loads(x)["id"]: json.loads(x) for x in (K.LAB / "runs8/sweep/budget_probe.jsonl").read_text().splitlines()}
    settled = set()
    for p in ("runs8/clause/r10_s0_vet.jsonl", "runs8/clause/open_probe.jsonl"):
        f = K.LAB / p
        if f.exists():
            for x in f.read_text().splitlines():
                r = json.loads(x)
                if r.get("accepted") or (r.get("check_law") or [False])[0]:
                    settled.add(r["id"].split(":")[-1])
    rows = [r for r in sw if r["id"].startswith("H") and not r["accepted"] and not bp.get(r["id"], {}).get("accepted")
            and r["id"] not in settled]
    s1 = sorted(r["id"] for r in rows if not r.get("timeout") and not r.get("killed"))
    s2 = sorted(r["id"] for r in rows if r.get("timeout") or r.get("killed"))
    random.Random("C1|targets|s1").shuffle(s1)
    random.Random("C1|targets|s2").shuffle(s2)
    return [(i, ol[i]) for i in s1 + s2]


def cmd_compare(a):
    """dev: both arms on each law, the same CPU cap per arm (CPU seconds of the law's own process)"""
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    jobs = dev_jobs(a.split, a.which, a.n)
    out = OUT / f"compare_{a.tag}.jsonl"
    OUT.mkdir(parents=True, exist_ok=True)
    meta = OUT / f"compare_{a.tag}.meta.json"
    if not meta.exists():
        meta.write_text(json.dumps({"started": K.now(), "cfg": json.loads(a.cfg) if a.cfg else FROZEN, "cpu_per_arm": a.cpu,
                                    "split": a.split, "which": a.which, "n": a.n, "laws": jobs,
                                    "code_sha256": K.sha_file(Path(__file__))}, indent=1))
    extra = ["--cpu", str(a.cpu), "--arms", a.arms] + (["--cfg", a.cfg] if a.cfg else [])
    run_pool(jobs, out, a.workers, wall_cap=a.wall, extra=extra)
    return 0


def cmd_list(a):
    """laws from a JSON file [[id, law], ...] (development lists only)"""
    jobs = [tuple(x) for x in json.loads(Path(a.file).read_text())]
    fw = dev_firewall()
    bad = [i for i, t in jobs if K.key(parse_law(t)) in fw]
    if bad:
        K.log("refusing: firewall laws in the list", bad[:5])
        return 2
    out = OUT / f"list_{a.tag}.jsonl"
    OUT.mkdir(parents=True, exist_ok=True)
    extra = ["--cpu", str(a.cpu), "--arms", a.arms] + (["--cfg", a.cfg] if a.cfg else []) + (["--evidence"] if a.evidence else [])
    run_pool(jobs, out, a.workers, wall_cap=a.wall, extra=extra)
    return 0


def cmd_targets(a):
    """frozen settings (FROZEN), capped at a.cpu_total CPU-seconds in total (resumable)"""
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    jobs = target_jobs()
    if a.n:
        jobs = jobs[:a.n]
    out = OUT / f"targets_{a.tag}.jsonl"
    OUT.mkdir(parents=True, exist_ok=True)
    meta = OUT / f"targets_{a.tag}.meta.json"
    if not meta.exists():
        meta.write_text(json.dumps({"started": K.now(), "cfg": FROZEN, "cpu_per_law": a.cpu, "cpu_total": a.cpu_total,
                                    "open_list_sha256": K.sha_file(K.OPEN_LIST), "code_sha256": K.sha_file(Path(__file__)),
                                    "n_jobs": len(jobs), "order": [i for i, _ in jobs]}, indent=1))
    run_pool(jobs, out, a.workers, wall_cap=a.wall, cpu_total=a.cpu_total,
             extra=["--cpu", str(a.cpu), "--arms", "beyond"] + ([] if a.no_evidence else ["--evidence"]), reserve=a.cpu)
    return 0


def cmd_evidence(a):
    """post-hoc evidence for accepted non-mask records of a run file: check_law on every mask of both orientations
    (acceptance settings) and true counterexamples per mask (GroundModel).  Appends to evidence_<tag>.jsonl."""
    src = [json.loads(x) for x in Path(a.file).read_text().splitlines()]
    out = OUT / f"evidence_{a.tag}.jsonl"
    done = {json.loads(x)["id"] for x in out.read_text().splitlines()} if out.exists() else set()
    with out.open("a") as fh:
        for r in src:
            for arm in ("beyond", "greedy", "nolgg"):
                x = r.get(arm)
                if not isinstance(x, dict) or _fam(x) in (None, "mask") or f"{r['id']}|{arm}" in done:
                    continue
                if not K.on_ac():
                    K.log("on battery: stopping (resumable)")
                    return 2
                c0 = time.process_time()
                em = _big_stack(every_mask_verdict, r["law"], cpu_cap=a.cpu)
                mc = _big_stack(mask_counterexamples, r["law"], cpu_cap=a.cpu)
                rec = {"id": f"{r['id']}|{arm}", "law": r["law"], "program": x.get("program"),
                       "orientation": x.get("orientation"), "every_mask": em, "mask_cex": mc,
                       "cpu": round(time.process_time() - c0, 2), "written": K.now()}
                fh.write(json.dumps(rec, default=str) + "\n")
                fh.flush()
                acc = sum(1 for v in em.values() if v == "ACCEPTED") if isinstance(em, dict) else em
                cex = sum(1 for v in mc.values() if isinstance(v, dict)) if isinstance(mc, dict) else mc
                K.log(f"{rec['id']}: masks accepted {acc} of {len(em) if isinstance(em, dict) else '?'}; "
                      f"masks with a true counterexample {cex}; cpu {rec['cpu']}")
    return 0


# ---------------------------------------------------------------- after the restart of 2026-11-20 (added 16:05)
# Evidence and kernel replay for the accepted programs of a run file.  Nothing here searches: the programs are the
# stored outputs of the frozen run; every number goes to runs8/swarm/C1/*.jsonl.
def parse_long(text, nv):
    """clausedsl6's own grammar (its _P parser) without parse_program's 600-character limit: accepted programs of
    several clauses are longer (H2060's first evidence attempt failed on that limit)"""
    s = (text or "").strip().split("\n")[0].strip().rstrip(".")
    return D._P(D._tokens(s), nv).program()


def _check_acc(L, prog):
    try:
        return C.check_law(L, prog, max_branches=MB_ACCEPT, depth=DEPTH)
    except RecursionError:
        return False, "recursion"


def every_mask_capped(law_text, per_mask=30.0, total=900.0):
    """check_law at the acceptance setting on every mask of both orientations; each call capped at per_mask CPU
    seconds by the watchdog (run inside _big_stack); a capped call is recorded 'undecided (cap)' and partial results
    survive.  Returns {mask: verdict}, {mask: cpu}."""
    L0 = parse_law(law_text)
    out, cpu, t0 = {}, {}, time.process_time()
    for o in ("L", "D"):
        L = orient(L0, o)
        if not D.x_ok(L):
            out[o] = "not x_ok"
            continue
        for bits in mask_bits(n_inner(L)):
            k = f"{o}:{bits}"
            left = total - (time.process_time() - t0)
            if left <= 0:
                out[k] = "not run (total cap)"
                continue
            c0 = time.process_time()
            r = _capped(_check_acc, min(per_mask, left), L, mask_program(L, bits))
            cpu[k] = round(time.process_time() - c0, 2)
            out[k] = "undecided (cap)" if r is None else ("ACCEPTED" if r[0] else str(r[1])[:60])
    return out, cpu


def mask_cex_capped(law_text, per_mask=8, cap=10.0, total=600.0):
    """mask_counterexamples with the exploration of each mask capped (cap CPU seconds) and a total cap"""
    L0 = parse_law(law_text)
    out, t0 = {}, time.process_time()
    for o in ("L", "D"):
        L = orient(L0, o)
        if not D.x_ok(L):
            continue
        for bits in mask_bits(n_inner(L)):
            k = f"{o}:{bits}"
            left = total - (time.process_time() - t0)
            if left <= 0:
                out[k] = "not run (total cap)"
                continue
            prog = mask_program(L, bits)
            r = _capped(failures, min(cap, left), L, prog, mb=MB_ACCEPT, max_fail=per_mask)
            if r is None:
                out[k] = "exploration capped"
                continue
            if r["status"] == "F":
                out[k] = "not functional (check_F)"
                continue
            found = None
            G = GroundModel(prog)
            for f in r["fails"]:
                env = ground_env(f["sigma"])
                G.steps = 0
                try:
                    v = law_value(G, L, env)
                except NotFunctional:
                    found = {"env": {D.LAWNAMES[q]: CV.show(u) for q, u in env.items()}, "value": "not functional"}
                    break
                except (Undecided, RecursionError):
                    continue
                if v != env[L[0]]:
                    found = {"env": {D.LAWNAMES[q]: CV.show(u) for q, u in env.items()}, "value": CV.show(v)}
                    break
            out[k] = found or ("none (exploration found no failure)" if not r["fails"] else "none decided")
    return out


def ground_evidence_long(law_text, o, prog_txt, n_small=12000, seed=0, branch_cap=60.0):
    """ground_evidence with parse_long and a capped branch collection (same counts and verdict rule)"""
    import itertools
    L = orient(parse_law(law_text), o)
    prog = parse_long(prog_txt, D.nvars(L))
    x, t = L
    vs = sorted(C.tvars(t) | {x})
    small = _small_trees(["a", "b"], 2)
    if len(small) ** len(vs) <= n_small:
        envs_a = [dict(zip(vs, c)) for c in itertools.product(small, repeat=len(vs))]
    else:
        rng = random.Random(seed)
        envs_a = [{v: rng.choice(small) for v in vs} for _ in range(n_small)]
    col = []
    _capped(failures, branch_cap, L, prog, mb=MB_ACCEPT, max_fail=1, collect=col)
    envs_b = [ground_env(sg) for sg in col]
    out = {"branch_collection": len(col)}
    for name, envs in (("small", envs_a), ("branches", envs_b)):
        G = GroundModel(prog)
        st = {"n": len(envs), "ok": 0, "bad": 0, "undecided": 0, "nonfunctional": 0, "fired": 0}
        for env in envs:
            G.steps = 0
            before = sum(1 for k, v in G.memo.items() if v != k)
            try:
                v = law_value(G, L, env)
            except (Undecided, RecursionError):
                st["undecided"] += 1
                continue
            except NotFunctional:
                st["nonfunctional"] += 1
                continue
            st["ok" if v == env[x] else "bad"] += 1
            if sum(1 for k, v2 in G.memo.items() if v2 != k) > before:
                st["fired"] += 1
        st["exceptional_pairs"] = sum(1 for k, v in G.memo.items() if v != k)
        out[name] = st
    out["verdict"] = ("FAIL" if any(out[k]["bad"] or out[k]["nonfunctional"] for k in ("small", "branches")) else
                      "PASS" if out["branches"]["ok"] > 0 else "UNDECIDED")
    return out


def cmd_evidence2(a):
    """post-hoc evidence for the accepted records of a run file (capped, resumable, one record per hit):
    non-mask families: check_law on every mask of both orientations (per-mask cap) and true counterexamples per
    mask; every family: the independent re-checks (GroundModel with parse_long, p8.clausever) when the run's record
    lacks them or holds an error.  Appends to evidence2_<tag>.jsonl."""
    src = [json.loads(x) for x in Path(a.file).read_text().splitlines()]
    out = OUT / f"evidence2_{a.tag}.jsonl"
    done = {json.loads(x)["id"] for x in out.read_text().splitlines()} if out.exists() else set()
    only = set(a.ids.split(",")) if a.ids else None
    with out.open("a") as fh:
        for r in src:
            x = r.get("beyond")
            fam = _fam(x)
            if fam is None or r["id"] in done or (only is not None and r["id"] not in only):
                continue
            if not K.on_ac():
                K.log("on battery: stopping (resumable)")
                return 2
            o = {"law": "L", "dual": "D"}.get(x["orientation"], x["orientation"])
            c0 = time.process_time()
            rec = {"id": r["id"], "law": r["law"], "family": fam, "orientation": o, "program": x["program"],
                   "started": K.now()}
            if fam != "mask":
                em = _big_stack(every_mask_capped, r["law"], a.per_mask, a.cpu)
                rec["every_mask"], rec["every_mask_cpu"] = em if isinstance(em, tuple) else (em, None)
                rec["mask_cex"] = _big_stack(mask_cex_capped, r["law"], 8, 10.0, a.cpu)
            g = x.get("ground")
            if not (isinstance(g, dict) and g.get("verdict") in ("PASS", "FAIL", "UNDECIDED")):
                rec["ground"] = _big_stack(ground_evidence_long, r["law"], o, x["program"])
            cv = x.get("clausever")
            if not (isinstance(cv, dict) and cv.get("verdict") in ("PASS", "FAIL")):
                rec["clausever"] = _big_stack(recheck, x, cpu_cap=a.cpu)
            rec["cpu"] = round(time.process_time() - c0, 2)
            rec["written"] = K.now()
            fh.write(json.dumps(rec, default=str) + "\n")
            fh.flush()
            em = rec.get("every_mask")
            if isinstance(em, dict):
                acc = sum(1 for v in em.values() if v == "ACCEPTED")
                und = sum(1 for v in em.values() if "undecided" in str(v) or "not run" in str(v))
                cex = sum(1 for v in rec["mask_cex"].values() if isinstance(v, dict)) \
                    if isinstance(rec.get("mask_cex"), dict) else rec.get("mask_cex")
                K.log(f"{r['id']}: masks accepted {acc} of {len(em)}; undecided {und}; true counterexamples {cex}")
            K.log(f"{r['id']}: ground {(rec.get('ground') or {}).get('verdict', 'on record')}; clausever "
                  f"{(rec.get('clausever') or {}).get('verdict', 'on record')}; cpu {rec['cpu']}")
    return 0


def cmd_lean(a):
    """Lean 4 kernel certificates for the accepted programs of a run file, with role B2's reflective checker
    (p8.clausereflect: certificate search and Lean emission; ClauseReflect.lean v2: the soundness theorem).  B2's
    files are used read only; their sha256 are recorded.  ClauseReflect is compiled by this command into my own
    folder (runs8/swarm/C1/lean/build), one Lean file per law is written to runs8/swarm/C1/lean/, compiled, and
    accepted only with exit 0, no sorry/native_decide/error in the output, and '#print axioms' listing exactly
    propext, Classical.choice, Quot.sound."""
    import p8.clausereflect as CR
    ldir = OUT / "lean"
    build = ldir / "build"
    build.mkdir(parents=True, exist_ok=True)
    ledger = OUT / f"lean_{a.tag}.jsonl"
    env = dict(os.environ)
    env["LEAN_PATH"] = str(build)
    shas = {"p8/clausereflect.py": K.sha_file(Path(CR.__file__))}

    def lean_run(args, timeout):
        t0 = time.time()
        try:
            p = subprocess.run([CR.LEAN, CR.TOOLCHAIN, "-j", "1"] + args, capture_output=True, text=True,
                               timeout=timeout, env=env, cwd=str(K.LAB), encoding="utf-8", errors="replace")
            return p.returncode, (p.stdout or "") + (p.stderr or ""), round(time.time() - t0, 2)
        except subprocess.TimeoutExpired:
            return -1, "TIMEOUT", round(time.time() - t0, 2)
    for mod in ("ClauseReflect", "ClauseReflectF"):
        srcf = CR.LEANDIR / f"{mod}.lean"
        shas[f"{mod}.lean"] = K.sha_file(srcf)
        if not (build / f"{mod}.olean").exists():
            code, outp, secs = lean_run(["-o", str(build / f"{mod}.olean"), "-i", str(build / f"{mod}.ilean"),
                                         str(srcf)], 1800)
            K.log(f"compiled {mod}: exit {code} in {secs}s {outp[:300]}")
            if code != 0:
                return 2
        shas[f"build/{mod}.olean"] = K.sha_file(build / f"{mod}.olean")
    K.log("trust base sha256:", shas)
    done = {json.loads(x)["id"] for x in ledger.read_text().splitlines()} if ledger.exists() else set()
    src = [json.loads(x) for x in Path(a.file).read_text().splitlines()]
    only = set(a.ids.split(",")) if a.ids else None
    with ledger.open("a") as fh:
        for r in src:
            x = r.get("beyond")
            if _fam(x) is None or r["id"] in done or (only is not None and r["id"] not in only):
                continue
            orientation = "law" if x["orientation"] in ("L", "law") else "dual"
            rec = {"id": r["id"], "law": r["law"], "family": _fam(x), "orientation": orientation,
                   "program": x["program"], "trust_base_sha256": shas, "time": K.now()}
            try:
                law_entry = parse_law(r["law"])
                law_or, ren = CR._orient(law_entry, orientation)
                P = parse_long(x["program"], D.nvars(law_or))
                t0 = time.time()
                cert, st = CR.certify(law_or, P, CR.SEARCH_NODES, use_f=False)
                use_f = False
                if cert is None and not st.get("func", True):
                    cert, st = CR.certify(law_or, P, CR.SEARCH_NODES, use_f=True)
                    use_f = cert is not None
                rec.update(search_secs=round(time.time() - t0, 2), stats=st, use_f=use_f)
                if cert is None:
                    rec["status"] = "no_certificate"
                else:
                    prov = f"runs8/swarm/C1/{Path(a.file).name} (id {r['id']}, role C1 beyond-mask search, kind {x.get('kind')})"
                    blk, nm = CR.lean_block(r["id"], r["law"], x["program"], orientation, law_entry, law_or, ren, P,
                                            cert, prov)
                    body = CR.lean_file([(blk, nm)], f"C1 {r['id']}", use_f)
                    fname = ldir / f"C1_{r['id']}.lean"
                    fname.write_text(body, encoding="utf-8")
                    code, outp, secs = lean_run([str(fname)], a.timeout)
                    good = f"'{nm}.model' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    bad_words = [w for w in ("sorry", "native_decide", "ofReduceBool", "error") if w in outp]
                    stmt = next((ln.strip() for ln in body.splitlines() if ln.strip().startswith("∀")), None)
                    rec.update(file=str(fname.relative_to(K.LAB)), sha256=K.sha_file(fname), theorem=nm + ".model",
                               lean_exit=code, lean_secs=secs, axioms_line=next((ln for ln in outp.splitlines()
                                                                                 if "depends on axioms" in ln), None),
                               statement=stmt, bad_words=bad_words)
                    rec["status"] = "verified" if (code == 0 and good in outp and not bad_words) else "lean_failed"
                    if rec["status"] != "verified":
                        rec["lean_out"] = outp[:1500]
            except Exception as e:                                # recorded, never hidden
                rec["status"] = "error"
                rec["error"] = repr(e)[:300]
            fh.write(json.dumps(rec, default=str) + "\n")
            fh.flush()
            K.log(f"{r['id']} ({rec['family']}): {rec['status']} {rec.get('lean_secs', '')} {rec.get('error', '')}")
    return 0


def cmd_lean_b1(a):
    """Lean 4 kernel certificates with role B1's generator p8.clauselean (v3, frozen by B1 at 14:46; read only, its
    sha256 is recorded).  It replays clause6.check_law's own case analysis (free nodes that fire included), so it
    covers multi-clause programs, which B2's reflective criterion does not (one root clause, free nodes never
    fire).  One file per law in runs8/swarm/C1/lean_b1/, compiled by B1's compile_lean in this process; accepted
    only with exit 0, no error, no banned token, '#print axioms solution' within propext, Classical.choice,
    Quot.sound.  The theorem `solution : Problem.AustinGoal` states, in plain Lean, a magma with two distinct
    elements satisfying the law AS WRITTEN (ALPS's header).
    Runtime substitution (documented): B1's module-level name parse_program is replaced, in this process only, by
    parse_long (the same clausedsl6 grammar without the 600-character limit) so that long accepted programs parse."""
    import p8.clauselean as CL
    CL.parse_program = parse_long
    ldir = OUT / "lean_b1"
    ldir.mkdir(parents=True, exist_ok=True)
    ledger = OUT / f"lean_b1_{a.tag}.jsonl"
    done = {json.loads(x)["id"] for x in ledger.read_text().splitlines()} if ledger.exists() else set()
    src = [json.loads(x) for x in Path(a.file).read_text().splitlines()]
    only = set(a.ids.split(",")) if a.ids else None
    gen_sha = K.sha_file(Path(CL.__file__))
    K.log("generator", CL.GEN_VERSION, "sha256", gen_sha)
    with ledger.open("a") as fh:
        for r in src:
            x = r.get("beyond")
            if _fam(x) is None or r["id"] in done or (only is not None and r["id"] not in only):
                continue
            if not K.on_ac():
                K.log("on battery: stopping (resumable)")
                return 2
            orientation = "law" if x["orientation"] in ("L", "law") else "dual"
            c0 = time.process_time()
            try:
                tag = "C1_" + "".join(ch if ch.isalnum() else "_" for ch in r["id"])   # no ':' (NTFS streams)
                rec = CL.certify(r["law"], x["program"], str(ldir), orientation, tag, int(a.timeout))
            except Exception as e:                                # recorded, never hidden
                rec = {"ok": False, "why": "exception " + repr(e)[:300]}
            rec.update(id=r["id"], family=_fam(x), requested_orientation=orientation, gen_file_sha256=gen_sha,
                       driver_cpu=round(time.process_time() - c0, 2), time=K.now())
            fh.write(json.dumps(rec, default=str) + "\n")
            fh.flush()
            K.log(f"{r['id']} ({rec['family']}): ok={rec.get('ok')} lean_secs={rec.get('lean_secs')} "
                  f"axioms={rec.get('axioms')} why={str(rec.get('why', ''))[:160]}")
    return 0


def _lean_term(s):
    """parse ALPS-header Lean syntax: a variable name or (op A B); returns nested tuples of names"""
    toks = s.replace("(", " ( ").replace(")", " ) ").split()
    pos = [0]

    def go():
        t = toks[pos[0]]
        pos[0] += 1
        if t != "(":
            return t
        assert toks[pos[0]] == "op", toks[pos[0]]
        pos[0] += 1
        a_ = go()
        b_ = go()
        assert toks[pos[0]] == ")"
        pos[0] += 1
        return (a_, b_)
    t = go()
    assert pos[0] == len(toks), "trailing tokens"
    return t


def _law_text_term(s):
    """parse a law text 'x = t' with infix *, independently of protected.phase5 (own recursive descent)"""
    s = s.replace(" ", "")
    lhs, rhs = s.split("=", 1)
    pos = [0]

    def atom():
        if rhs[pos[0]] == "(":
            pos[0] += 1
            t = expr()
            assert rhs[pos[0]] == ")"
            pos[0] += 1
            return t
        c = rhs[pos[0]]
        pos[0] += 1
        return c

    def expr():
        t = atom()
        while pos[0] < len(rhs) and rhs[pos[0]] == "*":
            pos[0] += 1
            t = (t, atom())                                   # left associative (texts are parenthesised anyway)
        return t
    t = expr()
    assert pos[0] == len(rhs)
    return lhs, t


def _alpha_eq(a, b, m=None, mi=None):
    """equal up to a bijective renaming of variable names"""
    m = {} if m is None else m
    mi = {} if mi is None else mi
    if isinstance(a, str) and isinstance(b, str):
        if m.setdefault(a, b) != b or mi.setdefault(b, a) != a:
            return False
        return True
    if isinstance(a, tuple) and isinstance(b, tuple):
        return _alpha_eq(a[0], b[0], m, mi) and _alpha_eq(a[1], b[1], m, mi)
    return False


def cmd_leancheck(a):
    """independent audit of the Lean files of a lean_b1 ledger: recompile each file with lean.exe (this process),
    record sha256, exit code and '#print axioms solution'; scan the code (comments removed) for sorry, admit,
    native_decide, axiom declarations; check that Problem.Law states the law AS WRITTEN (own parsers of both sides,
    equality up to a bijective renaming of variables) and that `solution : Problem.AustinGoal` is the theorem.
    Appends to leancheck_<tag>.jsonl."""
    import re
    rows = [json.loads(x) for x in Path(a.file).read_text().splitlines()]
    out = OUT / f"leancheck_{a.tag}.jsonl"
    lean = [r"C:\Users\dimen\.elan\bin\lean.exe", "+leanprover/lean4:v4.35.0", "-j", "1"]
    with out.open("a") as fh:
        for r in rows:
            if not r.get("lean"):
                continue
            path = K.LAB / r["lean"]
            text = path.read_text(encoding="utf-8")
            code_only = re.sub(r"--[^\n]*", " ", re.sub(r"/-.*?-/", " ", text, flags=re.DOTALL))
            banned = [w for w in ("sorry", "admit", "native_decide", "axiom ", "unsafe", "implemented_by", "extern")
                      if w in code_only]
            mm = re.search(r"def Law \{M : Type\} \(op : M → M → M\) : Prop :=\s*∀ ([a-z ]+) : M, (\w) = (.*)\n", text)
            stmt_ok, why = False, ""
            if mm:
                try:
                    lhs, t = _law_text_term(r["law"])
                    lt_ = _lean_term(mm.group(3).strip())
                    stmt_ok = _alpha_eq((lhs, t), (mm.group(2), lt_))
                    why = "" if stmt_ok else "statement differs from the law"
                except Exception as e:
                    why = "parse " + repr(e)[:100]
            else:
                why = "no Law definition found"
            goal_ok = bool(re.search(r"def AustinGoal : Prop :=\s*∃ \(M : Type\) \(op : M → M → M\), \(∃ a b : M, a ≠ b\) ∧ Law op", text)) \
                and "theorem solution : Problem.AustinGoal" in text
            t0 = time.time()
            p = subprocess.run(lean + [str(path)], capture_output=True, text=True, encoding="utf-8", errors="replace",
                               timeout=a.timeout, cwd=str(K.LAB))
            outp = (p.stdout or "") + (p.stderr or "")
            ax = next((ln for ln in outp.splitlines() if ln.startswith("'solution' depends on axioms")), None)
            ax_ok = ax is not None and ax.strip().endswith("[propext, Classical.choice, Quot.sound]") or \
                (ax is not None and set(s.strip() for s in ax.split("[")[1].rstrip("]").split(",")) <=
                 {"propext", "Classical.choice", "Quot.sound"})
            rec = {"id": r["id"], "law": r["law"], "file": r["lean"], "sha256": K.sha_file(path),
                   "lean_exit": p.returncode, "lean_secs": round(time.time() - t0, 2), "axioms_line": ax,
                   "axioms_ok": bool(ax_ok), "banned": banned, "statement_ok": stmt_ok, "goal_ok": goal_ok,
                   "why": why, "errors": [ln for ln in outp.splitlines() if "error" in ln][:3], "time": K.now()}
            rec["verified"] = (p.returncode == 0 and rec["axioms_ok"] and not banned and stmt_ok and goal_ok
                               and not rec["errors"])
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            K.log(f"{r['id']}: verified={rec['verified']} exit={p.returncode} axioms={ax} stmt={stmt_ok} "
                  f"goal={goal_ok} banned={banned} {rec['lean_secs']}s sha256={rec['sha256'][:16]}")
    return 0


def cmd_serendip(a):
    """A6 serendipity channel for the accepted programs of a run file, by instance closure (logic, no checker):
    if M_P |= (x = t) then M_P |= (x' = t sigma) for every substitution sigma with sigma(x) = x' a variable.  Every
    entry of the frozen open list and every class of runs8/sets/open_all.json is tested in both orientations
    against each home law in its accepted orientation (one-way matching with x fixed to the entry's x').  An entry
    matched in orientation D has the opposite magma as model.  Writes serendip_<tag>.json."""
    rows = [json.loads(x) for x in Path(a.file).read_text().splitlines()]
    homes = []
    for r in rows:
        x = r.get("beyond")
        if _fam(x):
            o = {"law": "L", "dual": "D"}.get(x["orientation"], x["orientation"])
            homes.append((r["id"], o, orient(parse_law(r["law"]), o), K.key(parse_law(r["law"]))))
    ents = [(e["id"], e["law"]) for e in K.open_list()["entries"]]
    ents += sorted(json.loads((K.LAB / "runs8/sets/open_all.json").read_text())["laws"].items())
    out = []
    for hid, ho, H, hkey in homes:
        hx, ht = H
        for eid, etext in ents:
            E = parse_law(etext)
            if K.key(E) == hkey:
                continue
            for eo in ("L", "D"):
                Le = orient(E, eo)
                if not isinstance(Le[0], int):
                    continue
                s = match(ht, Le[1], {hx: Le[0]})
                if s is not None:
                    out.append({"home": hid, "home_orientation": ho, "home_law": show_law(H), "entry": eid,
                                "entry_law": etext, "entry_orientation": eo, "instance": show_law(Le),
                                "class_key": K.key(E), "sigma": {str(k): str(v) for k, v in s.items()}})
    res = {"written": K.now(), "file": str(a.file), "homes": [h[0] for h in homes], "entries_tested": len(ents),
           "open_list_sha256": K.sha_file(K.OPEN_LIST), "incidences": out,
           "classes": sorted({i["class_key"] for i in out})}
    (OUT / f"serendip_{a.tag}.json").write_text(json.dumps(res, indent=1))
    K.log(f"homes {len(homes)}; entries tested {len(ents)}; incidences {len(out)}; classes {len(res['classes'])}")
    for i in out:
        K.log(f"  {i['home']} ({i['home_orientation']}) -> {i['entry']} ({i['entry_orientation']}): {i['entry_law']}")
    return 0


def cmd_serendip_status(a):
    """lab status of each incidence class of serendip_<tag>.json before this role: role B4's union ledger
    (runs8/swarm/B4/ledger.jsonl, finished 2026-11-20; best state per class), role D3's Level-3 rows
    (runs8/swarm/D3/main/level3.json, instance closure of the sweep's programs), the sweep and the budget probe
    (accepted rows), the ALPS status label.  Writes serendip_status_<tag>.json."""
    s = json.loads((OUT / f"serendip_{a.tag}.json").read_text())
    b4 = {}
    for x in (K.LAB / "runs8/swarm/B4/ledger.jsonl").read_text(encoding="utf-8").splitlines():
        r = json.loads(x)
        b4[r["class_key"]] = r
    d3 = {}
    for r in json.loads((K.LAB / "runs8/swarm/D3/main/level3.json").read_text(encoding="utf-8"))["rows"]:
        d3.setdefault(r["class_key"], []).append(r.get("pid"))
    acc = set()
    for p in ("runs8/sweep/clause.jsonl", "runs8/sweep/budget_probe.jsonl"):
        for x in (K.LAB / p).read_text().splitlines():
            r = json.loads(x)
            if r.get("accepted"):
                acc.add(K.key(parse_law(r["law"])))
    alps = {}
    for r in json.loads((K.LAB / "runs8/alps_status.json").read_text())["rows"]:
        alps.setdefault(K.key(parse_law(r["law"])), set()).add(r["status"])
    rows = []
    for ck in s["classes"]:
        inc = [i for i in s["incidences"] if i["class_key"] == ck]
        b = b4.get(ck)
        rows.append({"class_key": ck, "entries": sorted({i["entry"] for i in inc}), "homes": sorted({i["home"] for i in inc}),
                     "alps": sorted(alps.get(ck, [])), "sweep_or_budget_accepted": ck in acc,
                     "d3_level3_programs": d3.get(ck, []),
                     "b4_best_state": b.get("best_state") if b else None,
                     "b4_methods": b.get("methods") if b else None,
                     "new_to_lab_before_C1": not (ck in acc or ck in d3 or b is not None)})
    homes = []
    for x in Path(s["file"]).read_text().splitlines():
        r = json.loads(x)
        if _fam(r.get("beyond")):
            ck = K.key(parse_law(r["law"]))
            b = b4.get(ck)
            homes.append({"id": r["id"], "family": _fam(r["beyond"]), "class_key": ck, "alps": sorted(alps.get(ck, [])),
                          "sweep_or_budget_accepted": ck in acc, "d3_level3_programs": d3.get(ck, []),
                          "b4_best_state": b.get("best_state") if b else None,
                          "new_to_lab_before_C1": not (ck in acc or ck in d3 or b is not None)})
            K.log(f"home {r['id']} ({homes[-1]['family']}): alps {homes[-1]['alps']} | sweep/budget {ck in acc} | "
                  f"D3 {len(d3.get(ck, []))} | B4 {homes[-1]['b4_best_state']} | new {homes[-1]['new_to_lab_before_C1']}")
    res = {"written": K.now(), "source": f"serendip_{a.tag}.json", "rows": rows, "homes": homes,
           "new_classes": sum(1 for r in rows if r["new_to_lab_before_C1"]),
           "new_home_classes": sum(1 for r in homes if r["new_to_lab_before_C1"])}
    (OUT / f"serendip_status_{a.tag}.json").write_text(json.dumps(res, indent=1))
    for r in rows:
        K.log(f"{','.join(r['entries'])}: alps {r['alps']} | sweep/budget {r['sweep_or_budget_accepted']} | D3 "
              f"{len(r['d3_level3_programs'])} | B4 {r['b4_best_state']} | new {r['new_to_lab_before_C1']}")
    K.log(f"classes {len(rows)}; new to the lab before C1: {res['new_classes']}")
    return 0


LEAN_NAMES = "xyzwuv"


def _ltm(t, op="op"):
    return LEAN_NAMES[t] if isinstance(t, int) else f"({op} {_ltm(t[0], op)} {_ltm(t[1], op)})"


def inst_lean(home_file_text, home_law_text, entry_text, eo, tag):
    """Lean text: the home's kernel-checked certificate file (theorem `solution` for the home law as written,
    certified in orientation L) followed by the entry law (as written, ALPS header form) and its proof by
    instantiation.  eo = orientation in which the entry is an instance of the home law ('L': the entry itself;
    'D': dual(entry), so the opposite magma is the model).  sigma is computed here by one-way matching; None when
    the entry is not an instance."""
    from protected.phase5.terms5 import var_list
    H = parse_law(home_law_text)
    E = parse_law(entry_text)
    Le = orient(E, eo)
    s = match(H[1], Le[1], {H[0]: Le[0]})
    if s is None:
        return None, None
    if eo == "L":
        back = {v: v for v in C.tvars(E[1]) | {E[0]}}
        opx = "op"
    else:
        order_ = var_list(_mirror(E[1]), var_list(E[0]))        # dual(E) = canon(mirror(E)): this renaming
        m = {v: i for i, v in enumerate(order_)}
        back = {i: v for v, i in m.items()}                     # Le variable -> entry variable
        opx = "(fun a b => op b a)"

    def ren(t):
        return back[t] if isinstance(t, int) else (ren(t[0]), ren(t[1]))
    nv_h = 1 + max(C.tvars(H[1]) | {H[0]})
    nv_e = 1 + max(C.tvars(E[1]) | {E[0]})
    args = " ".join(_ltm(ren(subst(v, s))) for v in range(nv_h))
    binders = " ".join(LEAN_NAMES[:nv_e])
    tail = "\n".join([
        "",
        f"/-! Instance (role C1, serendipity channel by instance closure): entry {tag}, law as written:",
        f"  {entry_text}",
        f"  is, in orientation {eo}, a substitution instance of the home law {home_law_text}",
        "  (sigma computed by one-way matching; the proof applies the home theorem to the sigma-images). -/",
        "namespace Inst",
        "",
        "def Law {M : Type} (op : M → M → M) : Prop :=",
        f"  ∀ {binders} : M, {LEAN_NAMES[E[0]]} = {_ltm(E[1])}",
        "",
        "def Goal : Prop :=",
        "  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op",
        "",
        "end Inst",
        "",
        "theorem inst_solution : Inst.Goal :=",
        "  match solution with",
        f"  | ⟨M, op, hne, hlaw⟩ => ⟨M, {opx}, hne, fun {binders} => hlaw {args}⟩",
        "",
        "#print axioms inst_solution",
        ""])
    from protected.phase5.terms5 import show
    return home_file_text.rstrip("\n") + "\n" + tail, {str(k): show(v) for k, v in s.items()}


def _mirror(t):
    return t if isinstance(t, int) else (_mirror(t[1]), _mirror(t[0]))


def _audit_inst(text, entry_text):
    """the Inst.Law line states the entry law as written (own parsers, up to renaming); the goal has the
    nontrivial-magma form; the theorem is inst_solution : Inst.Goal"""
    import re
    mm = re.search(r"namespace Inst\s+def Law \{M : Type\} \(op : M → M → M\) : Prop :=\s*∀ ([a-z ]+) : M, (\w) = (.*)\n",
                   text)
    if not mm:
        return False, "no Inst.Law"
    lhs, t = _law_text_term(entry_text.replace("◇", "*"))
    ok = _alpha_eq((lhs, t), (mm.group(2), _lean_term(mm.group(3).strip())))
    goal = bool(re.search(r"namespace Inst[\s\S]*def Goal : Prop :=\s*∃ \(M : Type\) \(op : M → M → M\), \(∃ a b : M, a ≠ b\) ∧ Law op",
                          text)) and "theorem inst_solution : Inst.Goal :=" in text
    return ok and goal, ("" if ok else "statement differs; ") + ("" if goal else "goal form differs")


def _compile_audit(path, theorem, timeout):
    import re
    lean = [r"C:\Users\dimen\.elan\bin\lean.exe", "+leanprover/lean4:v4.35.0", "-j", "1"]
    text = path.read_text(encoding="utf-8")
    code_only = re.sub(r"--[^\n]*", " ", re.sub(r"/-.*?-/", " ", text, flags=re.DOTALL))
    banned = [w for w in ("sorry", "admit", "native_decide", "axiom ", "unsafe", "implemented_by", "extern")
              if w in code_only]
    t0 = time.time()
    try:
        p = subprocess.run(lean + [str(path)], capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=timeout, cwd=str(K.LAB))
        outp, code = (p.stdout or "") + (p.stderr or ""), p.returncode
    except subprocess.TimeoutExpired:
        outp, code = "TIMEOUT", -9
    ax = next((ln for ln in outp.splitlines() if ln.startswith(f"'{theorem}' depends on axioms")), None)
    ax_ok = ax is not None and set(q.strip() for q in ax.split("[", 1)[1].rstrip("]").split(",")) <= \
        {"propext", "Classical.choice", "Quot.sound"}
    errors = [ln for ln in outp.splitlines() if "error" in ln][:3]
    return {"lean_exit": code, "lean_secs": round(time.time() - t0, 2), "axioms_line": ax, "axioms_ok": ax_ok,
            "banned": banned, "errors": errors, "sha256": K.sha_file(path),
            "compiled_ok": code == 0 and ax_ok and not banned and not errors}


def cmd_lean_inst(a):
    """kernel certificates for serendipity incidences by instantiation (see inst_lean).  --dev: plumbing test on the
    lean_b1 ledger of the tuning list: for each certified dev home law, machine-made instances (the home's last
    variable v replaced by v*x, the law then dualised for the D test), never open-list laws."""
    ldir = OUT / "lean_inst"
    ldir.mkdir(parents=True, exist_ok=True)
    if a.dev:
        homes = [json.loads(x) for x in (OUT / "lean_b1_dev_tune2c_v2.jsonl").read_text().splitlines()]
        fw = dev_firewall()
        tasks = []
        for h in homes:
            if not h.get("ok") or h.get("orientation") != "law":
                continue
            H = parse_law(h["law"])
            v = max(C.tvars(H[1]) | {H[0]})
            inst = (H[0], subst(H[1], {v: (v, H[0])}))
            for eo, law in (("L", inst), ("D", dual(inst))):
                if K.key(law) in fw:
                    continue
                tasks.append((h, show_law(law), eo, f"dev_{h['id'].replace(':', '_')}_{eo}"))
        ledger = OUT / "lean_inst_dev.jsonl"
    else:
        s = json.loads((OUT / f"serendip_{a.tag}.json").read_text())
        hl = {json.loads(x)["id"]: json.loads(x) for x in (OUT / f"lean_b1_{a.tag}.jsonl").read_text().splitlines()}
        tasks = []
        for i in s["incidences"]:
            h = hl.get(i["home"])
            if h is None or not h.get("ok") or h.get("orientation") != "law" or i["home_orientation"] != "L":
                continue
            tasks.append((h, i["entry_law"], i["entry_orientation"], f"{i['home']}_to_{i['entry']}_{i['entry_orientation']}"))
        ledger = OUT / f"lean_inst_{a.tag}.jsonl"
    done = {json.loads(x)["tag"] for x in ledger.read_text().splitlines()} if ledger.exists() else set()
    with ledger.open("a") as fh:
        for h, etext, eo, tag in tasks:
            if tag in done:
                continue
            home_text = (K.LAB / h["lean"]).read_text(encoding="utf-8")
            text, sig = inst_lean(home_text, h["law"], etext, eo, tag)
            rec = {"tag": tag, "home": h["id"], "home_law": h["law"], "home_lean_sha256": K.sha_file(K.LAB / h["lean"]),
                   "entry_law": etext, "entry_orientation": eo, "time": K.now()}
            if text is None:
                rec.update(status="not an instance")
            else:
                f = ldir / f"C1_inst_{tag}.lean"
                f.write_text(text, encoding="utf-8")
                st_ok, why = _audit_inst(text, etext)
                res = _compile_audit(f, "inst_solution", a.timeout)
                rec.update(sigma=sig, file=str(f.relative_to(K.LAB)), statement_ok=st_ok, statement_why=why, **res)
                rec["status"] = "verified" if (st_ok and res["compiled_ok"]) else "failed"
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            K.log(f"{tag}: {rec['status']} {rec.get('lean_secs', '')}s axioms={rec.get('axioms_line')} "
                  f"{rec.get('statement_why', '')} {rec.get('errors', '')}")
    return 0


def _fam(r):
    if not isinstance(r, dict) or not r.get("accepted"):
        return None
    if "family" in r:
        return r["family"]
    return "mask" if r.get("kind") == "mask" else "multi-clause" if r.get("clauses", 1) > 1 else "single"


def cmd_report(a):
    """tables from stored run files (every number in the report comes from here)"""
    p = Path(a.file)
    rows = [json.loads(x) for x in p.read_text().splitlines()]
    arms = [k for k in ("beyond", "greedy", "nolgg") if any(k in r for r in rows)]
    print(f"file {p} | rows {len(rows)} | arms {arms}")
    cpu = {k: sum(r.get(k, {}).get("cpu", 0) or 0 for r in rows) for k in arms}
    print("CPU seconds by arm:", {k: round(v, 1) for k, v in cpu.items()},
          "| process CPU total:", round(sum(r.get("proc_cpu", 0) for r in rows), 1),
          "| killed:", sum(1 for r in rows if r.get("killed")), "| errors:",
          sum(1 for r in rows for k in arms if isinstance(r.get(k), dict) and "error" in r[k]))
    print(f"{'id':22} " + " ".join(f"{k:>34}" for k in arms))
    tally = {k: {} for k in arms}
    masked = set()
    for r in rows:
        cells = []
        for k in arms:
            x = r.get(k, {})
            f = _fam(x)
            tally[k][f or "none"] = tally[k].get(f or "none", 0) + 1
            if f == "mask":
                masked.add(r["id"])
            cells.append(f"{(f or ('timeout' if x.get('timeout') else 'no'))[:22]:>22} {x.get('cpu', '-')!s:>8}s")
        print(f"{r['id'][:22]:22} " + " ".join(f"{c:>34}" for c in cells))
    print("families by arm:", tally)
    if len(arms) > 1:
        nm = [r for r in rows if r["id"] not in masked and not r.get("killed")]
        print(f"laws with no accepted mask (any arm): {len(nm)} of {len(rows)}")
        for k in arms:
            print(f"  {k}: accepted {sum(1 for r in nm if _fam(r.get(k)))} | non-mask families "
                  f"{sum(1 for r in nm if _fam(r.get(k)) not in (None, 'mask'))}")
        if "beyond" in arms and "greedy" in arms:
            b = {r["id"] for r in nm if _fam(r.get("beyond"))}
            g = {r["id"] for r in nm if _fam(r.get("greedy"))}
            print(f"  beyond only {len(b - g)} | greedy only {len(g - b)} | both {len(b & g)}")
    for r in rows:
        for k in arms:
            x = r.get(k, {})
            if _fam(x) and _fam(x) != "mask":
                em = x.get("every_mask")
                mc = x.get("mask_cex")
                print(f"\n{r['id']} [{k}] {_fam(x)} | {x.get('orientation')} | {x.get('oriented_law')}\n   {x.get('program')}"
                      f"\n   search path: {x.get('kind')} | cpu {x.get('cpu')}")
                if isinstance(em, dict):
                    print(f"   every mask (check_law, max_branches 20000): accepted {sum(1 for v in em.values() if v == 'ACCEPTED')}"
                          f" of {len(em)}; not run {sum(1 for v in em.values() if 'not run' in str(v))}")
                if isinstance(mc, dict):
                    print(f"   masks with a true counterexample (GroundModel): {sum(1 for v in mc.values() if isinstance(v, dict))}"
                          f" of {len(mc)}")
                if isinstance(x.get("ground"), dict):
                    gd = x["ground"]
                    print(f"   GroundModel re-check: {gd.get('verdict')} small {gd.get('small')} branches {gd.get('branches')}")
                if isinstance(x.get("clausever"), dict):
                    print(f"   clausever: {x['clausever'].get('verdict')} {str(x['clausever'])[:200]}")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["one", "compare", "targets", "list", "report", "evidence", "evidence2", "lean",
                                    "lean_b1", "leancheck", "serendip", "serendip_status", "lean_inst"])
    ap.add_argument("--dev", action="store_true", help="lean_inst: plumbing test on non-target dev instances")
    ap.add_argument("--ids", default="", help="evidence2/lean: comma-separated ids (default: every accepted row)")
    ap.add_argument("--per-mask", dest="per_mask", type=float, default=30.0)
    ap.add_argument("--timeout", type=float, default=900.0)
    ap.add_argument("--file", default="")
    ap.add_argument("--id", default="")
    ap.add_argument("--law", default="")
    ap.add_argument("--cpu", type=float, default=60.0)
    ap.add_argument("--arms", default="beyond")
    ap.add_argument("--cfg", default="")
    ap.add_argument("--evidence", action="store_true")
    ap.add_argument("--no-evidence", dest="no_evidence", action="store_true",
                    help="targets: no evidence inside the run (computed afterwards by the evidence command)")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--log", default="")
    ap.add_argument("--tag", default="a")
    ap.add_argument("--split", default="train")
    ap.add_argument("--which", default="heldout", choices=["heldout", "tuning"])
    ap.add_argument("--n", type=int, default=0)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--wall", type=float, default=900.0)
    ap.add_argument("--cpu-total", dest="cpu_total", type=float, default=1500.0)
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
