"""p9.wcheck: witness-aware clause-model checker (phase 9, UAA workstation, 2026-11-30).

WHY.  protected/phase6/clause6.check_law explores the evaluation of a law x = t in a clause model M_P by case splits
and accepts when, in every branch, the root PROVABLY FIRES with output x.  Its notion of provable firing is one-way
matching: every premise S(p,q,h) of the firing clause must be Raw with determined inputs, or one of the products
already computed in the branch.  D3 (2026-11-20) measured the consequence: 0 of 3,367 non-instance survivors accepted,
every rejection reading "root does not provably fire" (the premises hold through existential witnesses that are not
products of the branch).  4,008 open-entry pairs pass every exact test and are uncertified.

WHAT.  The same exploration as clause6 (same functionality check, same splits, same closing of impossible branches,
done by clause6's own functions), with ONE notion replaced: "some clause provably fires on (A, B)" now means that
C(A, B, o) has a Horn derivation, found by SLD resolution in which the branch's variables are RIGID (constants) and
only the variables of the clause instances used in the derivation are bound.

SOUNDNESS (statement A of the chalkboard answer of 2026-11-23, inside a branch).  A branch beta of the exploration
carries a substitution sigma, facts F = {(a, b, v)} (the products computed so far) and obligations O (the premises
of every clause assumed to fire in an exceptional split, their existential variables renamed to branch variables).
Invariant of clause6's exploration (unchanged here): for every assignment tau of trees to the law's variables whose
evaluation follows beta there is an extension of tau to the branch variables, compatible with sigma, such that
    S_P(a, b, v) holds for every fact, C_P(a, b, v) for every fact that came from a firing, and
    S_P(p, q, h) holds for every obligation
(a free split has v = <a,b>, which is Raw; an exceptional split assumes exactly that the renamed clause instance
fires, and the most general unifier of its head with (A, B) factors every such instance).
A derivation D of C(A, B, o)theta from  P's clauses, Raw: S(p,q,<p,q>), C => S, F and O  that binds no branch
variable is valid under every such tau (C_P is closed under P's clauses; leftover clause variables may take any
value), so C_P(tau A, tau B, tau o) and, by functionality (clause6.check_F, run first), tau A . tau B = tau o.
Hence replacing "fires by matching" with "fires by derivation" keeps every step of clause6's argument.  Depth and step
bounds only make the search give up: they never produce an acceptance.

Two further sound changes, both about completeness only:
  (1) a product whose inputs are syntactically equal (under sigma) to the inputs of a product already computed in
      the branch takes that product's value (same inputs, same product) instead of being split again;
  (2) the obligations of the branch are available to the derivation as hypotheses.

LABEL.  An acceptance by this module is "checker-accepted (wcheck)".  It is not a kernel certificate.  The derivations
are returned so that an independent verifier (p9.wverify) and, later, a Lean replay can check them.

Human-written machinery (credit, rule A1): this module (Claude, lab agent, 2026-11-30) on top of clause6 (phase 6).
It was written and fixed on development material before it touched any target (hash in the notebook).
"""
from __future__ import annotations

import sys

from protected.phase5.rewrite5 import unify, subst
from protected.phase6.clause6 import (BR, OFF, OFF2, Clause, TooManyBranches, _compose, _norm, _possible, _ren,
                                      check_F, is_var, tvars)

sys.setrecursionlimit(20000)

FLEX = 1 << 40          # prover (flexible) variables live at and above FLEX; everything below is rigid for the prover

DEFAULTS = {"max_branches": 20000, "depth": 2,             # clause6's own settings
            "sld_depth": 3,                                # nesting of clause instances in one derivation
            "sld_steps_root": 20000, "sld_steps_inner": 2000,
            "inner_depth": 2}


class Budget(Exception):
    pass


# ----------------------------------------------------------------------------------------------- flexible unification
def _walk(t, s):
    while isinstance(t, int) and t >= FLEX:
        u = s.get(t)
        if u is None:
            return t
        t = u
    return t


def _occurs(v, t, s):
    t = _walk(t, s)
    if isinstance(t, int):
        return t == v
    return _occurs(v, t[0], s) or _occurs(v, t[1], s)


def funify(a, b, s):
    """Unifier extending s that binds flexible variables only (rigid variables are constants), or None.
    s is not modified."""
    out = None
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        cur = s if out is None else out
        x, y = _walk(x, cur), _walk(y, cur)
        if x is y or x == y:
            continue
        if isinstance(x, int) and x >= FLEX:
            if _occurs(x, y, cur):
                return None
            if out is None:
                out = dict(s)
            out[x] = y
        elif isinstance(y, int) and y >= FLEX:
            if _occurs(y, x, cur):
                return None
            if out is None:
                out = dict(s)
            out[y] = x
        elif isinstance(x, int) or isinstance(y, int):
            return None                               # a rigid variable against a different term
        else:
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))
    return s if out is None else out


def fresolve(t, s):
    t = _walk(t, s)
    if isinstance(t, int):
        return t
    return (fresolve(t[0], s), fresolve(t[1], s))


def has_flex(t):
    if isinstance(t, int):
        return t >= FLEX
    return has_flex(t[0]) or has_flex(t[1])


def _fvars(t, s, acc):
    t = _walk(t, s)
    if isinstance(t, int):
        if t >= FLEX:
            acc.add(t)
    else:
        _fvars(t[0], s, acc)
        _fvars(t[1], s, acc)
    return acc


# ----------------------------------------------------------------------------------------------------------- prover
class Prover:
    """SLD resolution for C(A, B, o) over P's clauses, Raw, and the branch's hypotheses.

    hyps: list of (kind, a, b, v) with kind 'S' or 'C' (a 'C' hypothesis also serves S-goals); their terms contain
    rigid variables only.  A solution is (substitution, proof); a proof node is
        ('raw',)                      S(p, q, <p,q>)
        ('hyp', j)                    hypothesis j
        ('cl', i, base, [subproofs])  clause i renamed with flexible variables base + (v - OFF), one subproof per
                                      premise in the clause's own order
    """

    def __init__(self, clauses, max_steps):
        self.clauses = clauses                      # normalised (variables in [OFF, OFF2))
        self.max_steps = max_steps
        self.steps = 0
        self.fresh = FLEX

    def _rename(self, c):
        base = self.fresh
        self.fresh += 1000

        def r(t):
            if isinstance(t, int):
                return base + (t - OFF) if OFF <= t < OFF2 else t
            return (r(t[0]), r(t[1]))
        return base, [(r(p), r(q), r(h)) for p, q, h in c.prem], tuple(r(u) for u in c.head)

    def prove(self, A, B, O, hyps, depth):
        """First derivation of C(A, B, O) with clause nesting <= depth, or None.  O may be a flexible variable."""
        self.hyps = hyps
        goal = {"kind": "C", "p": A, "q": B, "h": O, "d": depth, "slot": [None]}
        r = self._solve([goal], {})
        if r is None:
            return None
        return r, goal["slot"][0]

    # a goal is a dict: kind, p, q, h, d (clause nesting still allowed below it), slot (one-element list for its proof)
    def _alts(self, g, s):
        """Every way to resolve goal g under s: [(s1, proof-node or None, new goals)]."""
        p, q, h = g["p"], g["q"], g["h"]
        out = []
        if g["kind"] == "S":
            s1 = funify(h, (p, q), s)
            if s1 is not None:
                out.append((s1, ("raw",), []))
        target = (p, (q, h))
        for j, (kind, a, b, v) in enumerate(self.hyps):
            if g["kind"] == "C" and kind != "C":
                continue
            s1 = funify(target, (a, (b, v)), s)
            if s1 is not None:
                out.append((s1, ("hyp", j), []))
        if g["d"] > 0:
            for i, c in enumerate(self.clauses):
                base, prem, head = self._rename(c)
                s1 = funify(target, (head[0], (head[1], head[2])), s)
                if s1 is None:
                    continue
                new = [{"kind": "S", "p": pp, "q": qq, "h": hh, "d": g["d"] - 1, "slot": [None]} for pp, qq, hh in prem]
                out.append((s1, ("cl", i, base, new), new))
        return out

    def _solve(self, goals, s):
        self.steps += 1
        if self.steps > self.max_steps:
            raise Budget()
        if not goals:
            return s
        # (a) free premises: S(p, q, h) with h an unbound flexible variable that occurs in no other goal and not in
        #     p, q is satisfied by Raw without constraining anything else (complete, as in serendip10.Model._solve)
        goals = list(goals)
        changed = True
        while changed and goals:
            changed = False
            gv = [_fvars((g["p"], (g["q"], g["h"])), s, set()) for g in goals]
            for i, g in enumerate(goals):
                if g["kind"] != "S":
                    continue
                h = _walk(g["h"], s)
                if not (isinstance(h, int) and h >= FLEX):
                    continue
                if h in _fvars((g["p"], g["q"]), s, set()):
                    continue
                if any(h in gv[j] for j in range(len(goals)) if j != i):
                    continue
                s = dict(s)
                s[h] = (g["p"], g["q"])
                g["slot"][0] = ("raw",)
                goals.pop(i)
                changed = True
                break
        if not goals:
            return s
        # (b) first-fail selection: the goal with the fewest alternatives
        best, best_alts = None, None
        for i, g in enumerate(goals):
            alts = self._alts(g, s)
            if not alts:
                return None
            if best_alts is None or len(alts) < len(best_alts):
                best, best_alts = i, alts
                if len(alts) == 1:
                    break
        g = goals[best]
        rest = goals[:best] + goals[best + 1:]
        for s1, node, new in best_alts:
            if node[0] == "cl":
                g["slot"][0] = ("cl", node[1], node[2], [n["slot"] for n in new])
            else:
                g["slot"][0] = node
            r = self._solve(new + rest, s1)
            if r is not None:
                return r
        g["slot"][0] = None
        return None


def _freeze(node):
    """Resolve the one-element slots of a proof into a plain nested tuple."""
    if node is None:
        return None
    if node[0] == "cl":
        return ("cl", node[1], node[2], tuple(_freeze(sl[0]) for sl in node[3]))
    return node


def fires(A, B, want, clauses, hyps, depth, max_steps):
    """Derivation of C(A, B, o).  want = required output (a rigid term) or None for any fully determined output.
    Returns (o, proof, instance substitution restricted to what the proof uses) or None.  Iterative deepening."""
    for d in range(1, depth + 1):
        pr = Prover(clauses, max_steps)
        O = want if want is not None else pr.fresh
        if want is None:
            pr.fresh += 1000
        try:
            r = pr.prove(A, B, O, hyps, d)
        except Budget:
            return None
        if r is None:
            continue
        s, proof = r
        out = fresolve(O, s)
        if has_flex(out):
            continue                                   # output not determined by the derivation: not used
        return out, _freeze(proof), s
    return None


# ---------------------------------------------------------------------------------------------------------- checker
FAIL: dict = {}      # details of the last failing branch (root inputs A, B; required output x; branch products)


def wcheck(law, clauses, **kw):
    """Certify that the law x = t holds in the clause model.  Returns (ok, info, cert).
    cert (on acceptance): list of branches, each {'facts': [...], 'root': (A, B), 'proof': ..., 'subst': {...}}."""
    cfg = dict(DEFAULTS)
    cfg.update(kw)
    x, t = law
    if not is_var(x) or is_var(t):
        return False, "law must have the shape x = T", None
    if any(v >= OFF for v in tvars(t) | {x}):
        return False, "law variables must be small integers", None
    # v3 (2026-11-30 14:5x): a caller that has already run clause6.check_F on this program with the same depth may
    # pass assume_functional=True to avoid running it again (p9.joint runs it once for two home laws).  Soundness
    # needs functionality: an acceptance obtained with this flag counts only together with the caller's check_F.
    if not cfg.get("assume_functional"):
        ok, msg = check_F(clauses, cfg["depth"])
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
    clauses = _norm(clauses)
    cert = []
    stats = {"branches": 0, "sld_calls": 0, "reused": 0}

    def val(u, vals, sigma):
        return subst(u, sigma) if is_var(u) else subst(vals[id(u)], sigma)

    def hyps_of(facts, obl, sigma):
        hy = []
        for a, b, v, kind in facts:
            hy.append((kind, subst(a, sigma), subst(b, sigma), subst(v, sigma)))
        for p, q, h in obl:
            hy.append(("S", subst(p, sigma), subst(q, sigma), subst(h, sigma)))
        return hy

    def explore(i, sigma, facts, vals, obl):
        n = nodes[i]
        A, B = val(n[0], vals, sigma), val(n[1], vals, sigma)
        root = i == len(nodes) - 1
        hy = hyps_of(facts, obl, sigma)
        if root:
            counter[0] += 1
            stats["branches"] = counter[0]
            if counter[0] > cfg["max_branches"]:
                raise TooManyBranches()
            stats["sld_calls"] += 1
            xs = subst(x, sigma)
            r = fires(A, B, xs, clauses, hy, cfg["sld_depth"], cfg["sld_steps_root"])
            if r is None:
                # v2 (2026-11-30 14:3x): the failing branch is recorded for repair proposers, in the format of
                # clause6.FAIL (root inputs, required output, the branch's products).  Nothing else changed.
                FAIL.clear()
                FAIL.update(A=A, B=B, x=xs, facts=[(subst(a, sigma), subst(b, sigma), subst(v, sigma))
                                                   for a, b, v, _ in facts])
                return False, f"root not derivable: inputs {A} , {B} ; output {xs}"
            cert.append({"root": (A, B), "out": xs, "hyps": hy, "proof": r[1]})
            return True, "ok"
        # (1) same inputs as a product of this branch: same value
        for a, b, v, kind in facts:
            if subst(a, sigma) == A and subst(b, sigma) == B:
                stats["reused"] += 1
                vals2 = dict(vals)
                vals2[id(n)] = v
                return explore(i + 1, sigma, facts, vals2, obl)
        stats["sld_calls"] += 1
        r = fires(A, B, None, clauses, hy, cfg["inner_depth"], cfg["sld_steps_inner"])
        if r is not None:
            vals2 = dict(vals)
            vals2[id(n)] = r[0]
            return explore(i + 1, sigma, facts + [(A, B, r[0], "C")], vals2, obl)
        # free branch
        vals2 = dict(vals)
        vals2[id(n)] = (A, B)
        ok, why = explore(i + 1, sigma, facts + [(A, B, (A, B), "S")], vals2, obl)
        if not ok:
            return ok, why
        # exceptional branches: a clause fires here; its premises join the branch's joint obligations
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
            if not _possible(list(obl2), s2, clauses, cfg["depth"], fresh):
                continue                                  # these clause firings cannot all happen: branch closed
            outv = subst(cr.head[2], s2)
            vals3 = dict(vals)
            vals3[id(n)] = outv
            ok, why = explore(i + 1, s2, facts + [(A, B, outv, "C")], vals3, obl2)
            if not ok:
                return ok, why
        return True, "ok"

    FAIL.clear()
    try:
        ok, why = explore(0, {}, [], {}, ())
    except TooManyBranches:
        return False, "too many branches", None
    except RecursionError:
        return False, "recursion", None
    if not ok:
        return False, why, None
    return True, f"ok branches={stats['branches']} sld_calls={stats['sld_calls']}", cert
