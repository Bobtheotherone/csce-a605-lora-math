"""Phase 8: Lean 4 certificates for the collapse channel, generated from Vampire's proofs.

Statement proved (ALPS's own format, external/ALPS/judge/answer_spec.py, generated here from the law):
    Problem.TrivialGoal : forall (M : Type) (op : M -> M -> M), Problem.Law op -> forall a b : M, a = b
The proof is a chain  law |- W1,  law, W1 |- W2,  ...,  law, W1..Wk |- x = y.  Each link is one Vampire refutation.
Every inference of a refutation is re-derived here (a single superposition / demodulation / resolution step between
unit clauses, found by unification), and written as explicit instances of the parent clauses followed by `grind`,
which then only has to do ground congruence closure.  Core Lean only: no imports, no custom tactics, so the file is
also a valid submission body for ALPS's judge.  The Lean kernel is the acceptor; this generator is untrusted.
"""
from __future__ import annotations

from protected.phase5.rewrite5 import unify, subst, match
from protected.phase5.terms5 import variables
from p8 import tptp as T

PRE = {"file", "introduced", "cnf_transformation", "negated_conjecture", "ennf_transformation", "rectify",
       "flattening", "skolemisation", "skolemize", "nnf_transformation", "choice_axiom", "pure_predicate_removal",
       "true_and_false_elimination", "definition_unfolding", "definition_folding"}


class CertError(Exception):
    pass


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    elif isinstance(t, tuple):
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


def lean_term(t) -> str:
    if isinstance(t, int):
        return f"X{t}"
    if isinstance(t, str):
        return t
    return f"(op {lean_term(t[0])} {lean_term(t[1])})"


def shift(t, k):
    if isinstance(t, int):
        return t + k
    if isinstance(t, str):
        return t
    return (shift(t[0], k), shift(t[1], k))


def positions(t, p=()):
    """non-variable positions"""
    if isinstance(t, tuple):
        yield p
        yield from positions(t[0], p + (0,))
        yield from positions(t[1], p + (1,))
    elif isinstance(t, str):
        yield p


def at(t, p):
    for i in p:
        t = t[i]
    return t


def put(t, p, u):
    if not p:
        return u
    return (put(t[0], p[1:], u), t[1]) if p[0] == 0 else (t[0], put(t[1], p[1:], u))


def replace_all(t, old, new):
    """every occurrence of the subterm `old` in t replaced by `new` (Vampire's simultaneous superposition and
    demodulation rewrite all occurrences of the instantiated term in the clause)."""
    if t == old:
        return new
    if isinstance(t, tuple):
        return (replace_all(t[0], old, new), replace_all(t[1], old, new))
    return t


def rewrites(side, other, a, b):
    """all ways to rewrite with a -> b inside (side, other) at a non-variable position of `side`:
    yields (unifier, (new side, new other)) for the one-position and for the all-occurrences reading."""
    for p in positions(side):
        sig = unify(a, at(side, p))
        if sig is None:
            continue
        yield sig, (subst(put(side, p, b), sig), subst(other, sig))
        old, new = subst(at(side, p), sig), subst(b, sig)
        if old != new:
            yield sig, (replace_all(subst(side, sig), old, new), replace_all(subst(other, sig), old, new))


class Clause:
    """unit clause: lhs = rhs (pos) or lhs != rhs (neg); variables are universally quantified."""

    def __init__(self, name, lhs, rhs, pos):
        self.name, self.lhs, self.rhs, self.pos = name, lhs, rhs, pos
        self.vars = sorted(tvars(lhs) | tvars(rhs))

    def stmt(self) -> str:
        q = f"∀ {' '.join('X%d' % v for v in self.vars)} : M, " if self.vars else ""
        return f"{q}{lean_term(self.lhs)} {'=' if self.pos else '≠'} {lean_term(self.rhs)}"

    def inst(self, sub, default) -> str:
        """Lean term: this clause applied to the instance of its variables given by sub (missing -> default)."""
        if not self.vars:
            return self.name
        return "(" + self.name + " " + " ".join(lean_term(sub.get(v, default)) for v in self.vars) + ")"


def _same(res, concl):
    """theta with res.theta == concl as (lhs, rhs) pairs up to symmetry, or None.  res variables are patterns."""
    for a, b in ((concl[0], concl[1]), (concl[1], concl[0])):
        th = match((res[0], res[1]), (a, b), {})
        if th is not None:
            return th
    return None


def explain(parents, concl):
    """parents: list of Clause; concl: (lhs, rhs, pos) or None for $false.
    Returns [(clause, substitution over the conclusion's variables)] such that the conclusion follows from these
    instances by ground congruence closure, or None."""
    P = []
    for i, c in enumerate(parents):
        k = 100000 * (i + 1)
        P.append((c, shift(c.lhs, k), shift(c.rhs, k), k))

    def back(c, k, sig, th):
        out = {}
        for v in c.vars:
            t = subst(v + k, sig)
            if th is not None:
                t = subst(t, th)
            out[v] = _ground_fix(t)
        return out

    if concl is None:
        negs = [p for p in P if not p[0].pos]
        poss = [p for p in P if p[0].pos]
        for c, l, r, k in negs:                                     # s != t with s, t unifiable
            sig = unify(l, r)
            if sig is not None:
                return [(c, back(c, k, sig, None))]
        for c, l, r, k in negs:                                     # s != t against an instance of l = r
            for c2, l2, r2, k2 in poss:
                for a, b in ((l2, r2), (r2, l2)):
                    sig = unify((l, r), (a, b))
                    if sig is not None:
                        return [(c, back(c, k, sig, None)), (c2, back(c2, k2, sig, None))]
        # one rewrite inside the negative clause, then trivial
        for c, l, r, k in negs:
            for c2, l2, r2, k2 in poss:
                for a, b in ((l2, r2), (r2, l2)):
                    for side, other in ((l, r), (r, l)):
                        for sig, (ns, no) in rewrites(side, other, a, b):
                            s2 = unify(ns, no)
                            if s2 is not None:
                                comp = {v: subst(t, s2) for v, t in sig.items()}
                                comp.update({v: t for v, t in s2.items() if v not in comp})
                                return [(c, back(c, k, comp, None)), (c2, back(c2, k2, comp, None))]
        return None
    cl, cr, cpos = concl
    if len(P) == 1:                                                 # an instance / variant of the parent
        c, l, r, k = P[0]
        if c.pos != cpos:
            return None
        th = _same((l, r), (cl, cr))
        return None if th is None else [(c, back(c, k, {}, th))]
    for fi, (cf, lf, rf, kf) in enumerate(P):                      # rewrite with an instance of cf inside ci
        if not cf.pos:
            continue
        for ii, (ci, li, ri, ki) in enumerate(P):
            if ii == fi or ci.pos != cpos:
                continue
            for a, b in ((lf, rf), (rf, lf)):
                for side, other in ((li, ri), (ri, li)):
                    for sig, res in rewrites(side, other, a, b):
                        th = _same(res, (cl, cr))
                        if th is not None:
                            return [(cf, back(cf, kf, sig, th)), (ci, back(ci, ki, sig, th))]
    return None


def _ground_fix(t):
    return t


def _default_of(concl_vars, skolems):
    if concl_vars:
        return concl_vars[0]
    if skolems:
        return skolems[0]
    raise CertError("no inhabitant available for an unconstrained variable")


def _fix_free(sub, allowed, default):
    """replace variables that are not variables of the conclusion (unconstrained) by the default term."""
    def f(t):
        if isinstance(t, int):
            return t if t in allowed else default
        if isinstance(t, str):
            return t
        return (f(t[0]), f(t[1]))
    return {v: f(t) for v, t in sub.items()}


def link_to_lean(axioms, goal, proof_text, indent="  ") -> list:
    """Lean tactic lines proving `goal` (an equation (lhs, rhs) or None for x = y) from `axioms` ([(lean name,
    (lhs, rhs))]), following one Vampire refutation.  The lines assume the goal's variables have been introduced
    as sK0, sK1, ... (in the order of `goal_vars(goal)`) and end by closing the goal `lhs = rhs`."""
    steps = T.proof_steps(proof_text)
    if not steps:
        raise CertError("no proof steps parsed")
    ax = [Clause(n, e[0], e[1], True) for n, e in axioms]
    gl, gr = (0, 1) if goal is None else goal
    gvars = sorted(tvars(gl) | tvars(gr))
    steps = T.refutation_core(steps)
    # only the input formulas that later inferences actually use are clauses of the refutation
    used = {p for _, _, rule, parents in steps if rule not in PRE for p in parents}
    steps = [s for s in steps if s[2] not in PRE or s[0] in used]
    # the negated conjecture clause tells which Skolem constant stands for which goal variable
    neg_inputs = []
    for name, f, rule, parents in steps:
        u = T.parse_unit(f)
        if u is not None and not u[2] and rule in PRE:
            neg_inputs.append(u)
    sk_map = None
    for (l, r, _) in neg_inputs:
        for a, b in ((gl, gr), (gr, gl)):
            th = match((a, b), (l, r), {})
            if th is not None and all(isinstance(t, str) for t in th.values()) and len(set(th.values())) == len(th):
                sk_map = th
                break
        if sk_map:
            break
    if sk_map is None:
        raise CertError("negated conjecture not recognised")
    for v in gvars:
        sk_map.setdefault(v, f"sKfree{v}")
    skolems = [sk_map[v] for v in gvars]
    g_l, g_r = subst(gl, sk_map), subst(gr, sk_map)
    out = [f"{indent}refine Classical.byContradiction (fun nh => ?_)"]
    known = {}
    closed = False
    for name, f, rule, parents in steps:
        if f.strip() == "$false":
            ps = [known[p] for p in parents if p in known]
            ex = explain(ps, None)
            if ex is None:
                raise CertError(f"cannot re-derive $false at {name} [{rule}]")
            negs = [(c, s) for c, s in ex if not c.pos]
            poss = [(c, s) for c, s in ex if c.pos]
            d = _default_of([], skolems)
            c, s = negs[0]
            haves = "; ".join(f"have h{i} := {pc.inst(_fix_free(ps_, set(), d), d)}" for i, (pc, ps_) in enumerate(poss))
            out.append(f"{indent}exact {c.inst(_fix_free(s, set(), d), d)} (by {haves + '; ' if haves else ''}grind)")
            closed = True
            break
        u = T.parse_unit(f)
        if u is None:
            continue                                               # non-clausal preprocessing formula
        l, r, pos = u
        c = Clause(name, l, r, pos)
        d = _default_of(c.vars, skolems)
        allowed = set(c.vars)
        if rule in PRE:
            if pos:                                                # a variant of an axiom
                ex = None
                for a in ax:
                    ex = explain([a], (l, r, True))
                    if ex:
                        break
                if not ex:
                    raise CertError(f"input clause {name} is not an axiom instance")
                pc, s = ex[0]
                body = f"have h0 := {pc.inst(_fix_free(s, allowed, d), d)}; grind"
            else:                                                  # the negated conjecture
                body = None
        else:
            ps = [known[p] for p in parents if p in known]
            ex = explain(ps, (l, r, pos))
            if ex is None:
                raise CertError(f"cannot re-derive {name} [{rule}] from {parents}")
            if pos:
                body = "; ".join(f"have h{i} := {pc.inst(_fix_free(s, allowed, d), d)}" for i, (pc, s) in enumerate(ex)) + "; grind"
            else:
                negs = [(pc, s) for pc, s in ex if not pc.pos]
                poss = [(pc, s) for pc, s in ex if pc.pos]
                pc, s = negs[0]
                haves = "; ".join(f"have h{i} := {qc.inst(_fix_free(qs, allowed, d), d)}" for i, (qc, qs) in enumerate(poss))
                body = f"exact {pc.inst(_fix_free(s, allowed, d), d)} (by {haves + '; ' if haves else ''}grind)"
        intro = ("intro " + " ".join(f"X{v}" for v in c.vars) + "; ") if c.vars else ""
        if pos:
            out.append(f"{indent}have {name} : {c.stmt()} := by {intro}{body}")
        elif body is None:
            out.append(f"{indent}have {name} : {c.stmt()} := by {intro}intro heq; exact nh (by grind)")
        else:
            out.append(f"{indent}have {name} : {c.stmt()} := by {intro}intro heq; {body}")
        known[name] = c
    if not closed:
        raise CertError("the refutation has no final $false step")
    return out, skolems, (g_l, g_r)


def certificate(law, chain) -> str:
    """law: canonical (lhs, rhs) with lhs the variable 0.  chain: [(goal equation or None, proof text)], each link
    proved from the law and the goals of the earlier links.  Returns the submission body (theorem solution)."""
    nv = len(variables(law[0]) | variables(law[1]))
    vs = " ".join(f"X{i}" for i in range(nv))
    lines = ["theorem solution : Problem.TrivialGoal := by",
             "  intro M op h",
             f"  have ax0 : ∀ {vs} : M, {lean_term(law[0])} = {lean_term(law[1])} := fun {vs} => h {vs}"]
    axioms = [("ax0", law)]
    for i, (goal, proof) in enumerate(chain):
        body, skolems, (g_l, g_r) = link_to_lean(axioms, goal, proof, indent="    " if goal is not None else "  ")
        if goal is None:
            sk = [s for s in skolems]
            lines.append(f"  intro {' '.join(sk)}")
            lines += body
        else:
            name = f"lem{i + 1}"
            c = Clause(name, goal[0], goal[1], True)
            lines.append(f"  have {name} : {c.stmt()} := by")
            lines.append(f"    intro {' '.join(skolems)}")
            lines += body
            axioms.append((name, goal))
    if not chain or chain[-1][0] is not None:                      # B4 (2026-11-16): an empty chain raised IndexError
        raise CertError("the last link must prove x = y")
    return "\n".join(lines) + "\n"


def problem_header(law) -> str:
    """ALPS's generated statement (same text as external/ALPS/judge/answer_spec.problem_header, binders in
    first-seen order x, then the other variables as they appear)."""
    names = "xyzwuv"
    nv = len(variables(law[0]) | variables(law[1]))
    if nv > len(names):                                             # B5 (2026-11-16): was an IndexError
        raise CertError(f"problem_header: {nv} variables; ALPS's names beyond {names!r} are not known here")

    def tm(t):
        return names[t] if isinstance(t, int) else f"(op {tm(t[0])} {tm(t[1])})"
    binders = " ".join(names[:nv])
    return (f"namespace Problem\n\ndef Law {{M : Type}} (op : M → M → M) : Prop :=\n  ∀ {binders} : M, {tm(law[0])} = {tm(law[1])}\n\n"
            "def AustinGoal : Prop :=\n  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op\n\n"
            "def TrivialGoal : Prop :=\n  ∀ (M : Type) (op : M → M → M), Law op → ∀ a b : M, a = b\n\nend Problem\n\n")


FOOTER = "\nexample : Problem.TrivialGoal := solution\n\n#print axioms solution\n"


def full_file(law, chain) -> str:
    return problem_header(law) + certificate(law, chain) + FOOTER
