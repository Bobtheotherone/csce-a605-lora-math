"""Phase 8: Lean 4 certificates for the collapse channel, generated from Vampire's proofs (general version).

Extension of p8/lean_cert.py (same statement, same interface: certificate / full_file / link_to_lean / CertError).
Statement proved (ALPS's own format, external/ALPS/judge/answer_spec.py, generated here from the law):
    Problem.TrivialGoal : forall (M : Type) (op : M -> M -> M), Problem.Law op -> forall a b : M, a = b
The proof is a chain  law |- W1,  law, W1 |- W2,  ...,  law, W1..Wk |- x = y.  Each link is one Vampire refutation.

What is new against lean_cert.py (needed for refutations of Vampire's portfolio mode):
  (a) terms over arbitrary function symbols and constants: variable = int, constant = str, application = tuple
      (symbol, arg1, ..., argn); the binary operation is ('m', a, b).  Own unify / match / subst: a symbol is only ever
      compared with a symbol, so sF3(a, b) cannot be confused with m(a, b).
  (b) 'introduced' definitions (sF5 = m(sK0,sK0), sF2(X0) = m(X0,X0)) become local Lean objects:
          have ⟨sF2, f8⟩ : ∃ sF2 : M → M, ∀ X0 : M, (sF2 X0) = (op X0 X0) := ⟨fun X0 => (op X0 X0), fun X0 => rfl⟩
  (c) reorient_equations (a variant of the parent), definition_folding / definition_unfolding (both sides are
      unfolded to definition-free terms; the instances of the definitions met on the way plus one instance of the
      main parent are given to grind, which only has to do ground congruence closure).
  (d) AVATAR, for components that are unit clauses: a split name spl stands for the Lean proposition of its
      definition; a clause  U | spl_a | ~spl_b  is the Lean statement  ¬D_a → D_b → U ; the final propositional
      refutation is replayed as a by_cases tree over the split propositions.  Any other AVATAR shape (a component
      with two or more literals) raises CertError('avatar ...') so that callers can fall back.
Core Lean only: no imports, no custom tactics.  The Lean kernel is the acceptor; this generator is untrusted.
"""
from __future__ import annotations

import re

from protected.phase5.terms5 import variables

PRE = {"file", "cnf_transformation", "negated_conjecture", "ennf_transformation", "rectify",
       "flattening", "skolemisation", "skolemize", "nnf_transformation", "choice_axiom", "pure_predicate_removal",
       "true_and_false_elimination"}
DEFRULES = {"definition_folding", "definition_unfolding"}
SAME = {"avatar_contradiction_clause", "sat_conversion"}          # the conclusion is the parent clause itself


try:                                                               # one exception type for both generators, so that
    from p8.lean_cert import CertError                             # `except lean_cert.CertError` also catches ours
except Exception:                                                  # pragma: no cover
    class CertError(Exception):
        pass


# ------------------------------------------------------------------ terms (n-ary)
def conv(t):
    """a phase-5 term (variable int, product 2-tuple) as an n-ary term."""
    return t if isinstance(t, int) else ("m", conv(t[0]), conv(t[1]))


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, int):
        acc.add(t)
    elif isinstance(t, tuple):
        for a in t[1:]:
            tvars(a, acc)
    return acc


def lean_term(t) -> str:
    if isinstance(t, int):
        return f"X{t}"
    if isinstance(t, str):
        return t
    return "(" + ("op" if t[0] == "m" else t[0]) + " " + " ".join(lean_term(a) for a in t[1:]) + ")"


def shift(t, k):
    if isinstance(t, int):
        return t + k
    if isinstance(t, str):
        return t
    return (t[0],) + tuple(shift(a, k) for a in t[1:])


def subst(t, s):
    """apply the (idempotent) substitution s."""
    if isinstance(t, int):
        return s.get(t, t)
    if isinstance(t, tuple):
        return (t[0],) + tuple(subst(a, s) for a in t[1:])
    return t


def _walk(t, s):
    while isinstance(t, int) and t in s:
        t = s[t]
    return t


def _occurs(v, t, s):
    t = _walk(t, s)
    if isinstance(t, int):
        return t == v
    if isinstance(t, tuple):
        return any(_occurs(v, a, s) for a in t[1:])
    return False


def _resolve(t, s):
    t = _walk(t, s)
    if isinstance(t, tuple):
        return (t[0],) + tuple(_resolve(a, s) for a in t[1:])
    return t


def unify(a, b):
    """most general unifier (idempotent dict) or None."""
    s, stack = {}, [(a, b)]
    while stack:
        x, y = stack.pop()
        x, y = _walk(x, s), _walk(y, s)
        if isinstance(x, int):
            if x == y:
                continue
            if _occurs(x, y, s):
                return None
            s[x] = y
        elif isinstance(y, int):
            if _occurs(y, x, s):
                return None
            s[y] = x
        elif isinstance(x, tuple) and isinstance(y, tuple):
            if x[0] != y[0] or len(x) != len(y):
                return None
            stack.extend(zip(x[1:], y[1:]))
        elif x != y:                                                # two constants, or a constant and an application
            return None
    return {v: _resolve(t, s) for v, t in s.items()}


def match(p, t, th):
    """theta extending th with p.theta == t (the variables of t are constants), or None."""
    th, stack = dict(th), [(p, t)]
    while stack:
        x, y = stack.pop()
        if isinstance(x, int):
            if x in th:
                if th[x] != y:
                    return None
            else:
                th[x] = y
        elif isinstance(x, tuple):
            if not isinstance(y, tuple) or x[0] != y[0] or len(x) != len(y):
                return None
            stack.extend(zip(x[1:], y[1:]))
        elif x != y:
            return None
    return th


def positions(t, p=()):
    """non-variable positions"""
    if isinstance(t, tuple):
        yield p
        for i in range(1, len(t)):
            yield from positions(t[i], p + (i,))
    elif isinstance(t, str):
        yield p


def at(t, p):
    for i in p:
        t = t[i]
    return t


def put(t, p, u):
    if not p:
        return u
    i = p[0]
    return t[:i] + (put(t[i], p[1:], u),) + t[i + 1:]


def replace_all(t, old, new):
    """every occurrence of the subterm `old` in t replaced by `new` (Vampire's simultaneous superposition and
    demodulation rewrite all occurrences of the instantiated term in the clause)."""
    if t == old:
        return new
    if isinstance(t, tuple):
        return (t[0],) + tuple(replace_all(a, old, new) for a in t[1:])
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


# ------------------------------------------------------------------ parsing Vampire's proof
_VAR = re.compile(r"X(\d+)")
_NAME = re.compile(r"[a-z][A-Za-z0-9_]*")
_SPL = re.compile(r"^(~?)(spl\d+_\d+)$")
_SRC = re.compile(r",\s*(inference|file|introduced)\(")


def parse_term(s, i=0):
    """X12 / sK0 / f(t1,...,tn) starting at s[i] (no blanks); returns (term, next index)."""
    m = _VAR.match(s, i)
    if m:
        return int(m.group(1)), m.end()
    m = _NAME.match(s, i)
    if not m:
        raise ValueError(s[i:i + 20])
    name, i = m.group(0), m.end()
    if i < len(s) and s[i] == "(":
        args = []
        i += 1
        while True:
            a, i = parse_term(s, i)
            args.append(a)
            if s[i] == ",":
                i += 1
            elif s[i] == ")":
                i += 1
                break
            else:
                raise ValueError(s[i:i + 20])
        if name == "m" and len(args) != 2:
            raise ValueError("m is binary")
        return (name,) + tuple(args), i
    return name, i


def _balanced(s):
    d = 0
    for ch in s:
        d += ch in "(["
        d -= ch in ")]"
        if d < 0:
            return False
    return d == 0


def _strip(s):
    s = s.strip()
    while s.startswith("(") and s.endswith(")") and _balanced(s[1:-1]):
        s = s[1:-1].strip()
    return s


def _split_or(s):
    s = _strip(s)
    parts, d, k = [], 0, 0
    for i, ch in enumerate(s):
        d += ch in "(["
        d -= ch in ")]"
        if ch == "|" and d == 0:
            parts.append(s[k:i])
            k = i + 1
    parts.append(s[k:])
    if len(parts) == 1:
        return [s]
    return [q for p in parts for q in _split_or(p)]


def _top_level(f, op):
    d = 0
    for i, ch in enumerate(f):
        d += ch == "("
        d -= ch == ")"
        if d == 0 and f.startswith(op, i) and (op == "!=" or (i == 0 or f[i - 1] != "!")):
            return i
    return -1


def parse_literal(s):
    """(lhs, rhs, positive) of an equational literal without blanks, or None."""
    for op, pos in (("!=", False), ("=", True)):
        k = _top_level(s, op)
        if k >= 0:
            try:
                a, i = parse_term(s, 0)
                if i != k:
                    return None
                b, j = parse_term(s, k + len(op))
                if j != len(s):
                    return None
                return a, b, pos
            except (ValueError, IndexError):
                return None
    return None


def parse_clause(formula: str):
    """a clause  [! [..] :] L1 | ... | Lk  ->  (unit, splits): unit is (lhs, rhs, positive) or None ($false);
    splits is [(split name, positive literal?)].  None if the formula is not a clause (preprocessing formulas).
    Raises CertError for a clause with two or more equational literals."""
    s = formula.strip()
    if "?" in s or "<=>" in s or "=>" in s or "&" in s or re.search(r"~\s*[!(?]", s):
        return None
    s = re.sub(r"!\s*\[[^\]]*\]\s*:", " ", s)
    unit, splits, n = None, [], 0
    for lit in _split_or(s):
        lit = _strip(lit).replace(" ", "")
        if lit == "$false":
            continue
        m = _SPL.match(lit)
        if m:
            splits.append((m.group(2), m.group(1) == ""))
            continue
        u = parse_literal(lit)
        if u is None:
            return None
        unit = u
        n += 1
    if n > 1:
        raise CertError("avatar or non-unit clause: " + formula.strip()[:80])
    return unit, splits


def proof_steps(proof_text: str) -> list:
    """[(name, formula text, rule, [parent names], source text)] of the last proof in the text; fof(fN,..) steps and
    the cnf(sN,..) steps of AVATAR's SAT refutation."""
    k = proof_text.rfind("SZS output start Proof")
    body = proof_text[k:] if k >= 0 else proof_text
    out = []
    for chunk in re.split(r"(?m)^(?=(?:fof|cnf)\()", body):
        chunk = "\n".join(ln for ln in chunk.splitlines() if not ln.startswith("%")).strip()
        m = re.match(r"^(?:fof|cnf)\(\s*(\w+)\s*,\s*(\w+)\s*,(.*)\)\.$", chunk, re.DOTALL)
        if not m:
            continue
        name, role, rest = m.groups()
        cut = next((x for x in _SRC.finditer(rest) if _balanced(rest[:x.start()])), None)
        if cut is None:
            continue
        formula, src = _strip(rest[:cut.start()]), rest[cut.start(1):]
        kind = cut.group(1)
        if kind == "inference":
            rule = src[len("inference("):].split(",", 1)[0].strip()
            parents = re.findall(r"\b[fs]\d+\b", src.rsplit("[", 1)[-1])
        else:
            rule, parents = kind, []
        out.append((name, formula, rule, parents, src))
    return out


def refutation_core(steps: list) -> list:
    """the steps that the final $false depends on (in the original order)."""
    by = {s[0]: s for s in steps}
    last = next((s for s in reversed(steps) if s[1].strip() == "$false"), None)
    if last is None:
        return steps
    keep, stack = set(), [last[0]]
    while stack:
        n = stack.pop()
        if n in keep or n not in by:
            continue
        keep.add(n)
        stack.extend(by[n][3])
    return [s for s in steps if s[0] in keep]


def features(proof_text: str) -> dict:
    """instrumentation: what the refutation core contains (for logs; it decides nothing)."""
    core = refutation_core(proof_steps(proof_text))
    rules = {}
    for s in core:
        rules[s[2]] = rules.get(s[2], 0) + 1
    return {"steps": len(core),
            "definitions": sum(1 for s in core if s[2] == "introduced" and "avatar_definition" not in s[4]),
            "splits": sum(1 for s in core if s[2] == "introduced" and "avatar_definition" in s[4]),
            "avatar": any(r.startswith("avatar") for r in rules), "rules": rules}


# ------------------------------------------------------------------ clauses
class Clause:
    """unit clause under split assumptions:  body | spl_a | ~spl_b  with body  lhs = rhs / lhs != rhs / $false
    (lhs None); variables are universally quantified.  Lean statement:  ¬D_a → D_b → ∀ X.. : M, body."""

    def __init__(self, name, lhs, rhs, pos, splits=(), env=None):
        self.name, self.lhs, self.rhs, self.pos = name, lhs, rhs, pos
        self.false = lhs is None
        self.vars = [] if self.false else sorted(tvars(lhs) | tvars(rhs))
        self.splits = list(splits)
        self.env = env or {}

    def body(self) -> str:
        if self.false:
            return "False"
        q = f"∀ {' '.join('X%d' % v for v in self.vars)} : M, " if self.vars else ""
        return f"{q}{lean_term(self.lhs)} {'=' if self.pos else '≠'} {lean_term(self.rhs)}"

    def stmt(self) -> str:
        pre = ""
        for s, p in self.splits:
            if s not in self.env:
                raise CertError(f"avatar: split name {s} has no definition")
            pre += ("¬" if p else "") + self.env[s] + " → "
        return pre + self.body()

    def hyps(self) -> list:
        return [f"h{s}{'p' if p else 'n'}" for s, p in self.splits]

    def intro(self) -> str:
        names = self.hyps() + [f"X{v}" for v in self.vars]
        return ("intro " + " ".join(names) + "; ") if names else ""

    def inst(self, sub, default) -> str:
        """Lean term: this clause applied to its split assumptions (hypotheses of the same names must be in scope)
        and to the instance of its variables given by sub (missing -> default)."""
        args = self.hyps() + [lean_term(sub.get(v, default)) for v in self.vars]
        return self.name if not args else "(" + self.name + " " + " ".join(args) + ")"


def _same(res, concl):
    """theta with res.theta == concl as (lhs, rhs) pairs up to symmetry, or None.  res variables are patterns."""
    for a, b in ((concl[0], concl[1]), (concl[1], concl[0])):
        th = match(("=", res[0], res[1]), ("=", a, b), {})
        if th is not None:
            return th
    return None


def explain(parents, concl):
    """parents: list of Clause (unit bodies); concl: (lhs, rhs, pos) or None for $false.
    Returns [(clause, substitution over the conclusion's variables)] such that the conclusion follows from these
    instances by ground congruence closure, or None."""
    P = []
    for i, c in enumerate(parents):
        if c.false:
            continue
        k = 100000 * (i + 1)
        P.append((c, shift(c.lhs, k), shift(c.rhs, k), k))

    def back(c, k, sig, th):
        out = {}
        for v in c.vars:
            t = subst(v + k, sig)
            if th is not None:
                t = subst(t, th)
            out[v] = t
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
                    sig = unify(("=", l, r), ("=", a, b))
                    if sig is not None:
                        return [(c, back(c, k, sig, None)), (c2, back(c2, k2, sig, None))]
        for c, l, r, k in negs:                                     # one rewrite inside the negative clause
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


def unfold(t, defs, acc):
    """t with every defined symbol replaced by its definition (innermost first); the definition instances used are
    appended to acc as (definition clause, substitution)."""
    if isinstance(t, tuple):
        t = (t[0],) + tuple(unfold(a, defs, acc) for a in t[1:])
        if t[0] in defs and len(defs[t[0]][1]) == len(t) - 1:
            dc, args, body = defs[t[0]]
            sub = dict(zip(args, t[1:]))
            acc.append((dc, sub))
            return unfold(subst(body, sub), defs, acc)
        return t
    if isinstance(t, str) and t in defs and not defs[t][1]:
        dc, args, body = defs[t]
        acc.append((dc, {}))
        return unfold(body, defs, acc)
    return t


def explain_defs(parents, concl, defs):
    """definition folding / unfolding: both the conclusion and one parent are unfolded to definition-free terms;
    if the unfolded parent matches the unfolded conclusion, the conclusion follows by ground congruence closure
    from that instance of the parent and the definition instances met while unfolding."""
    cl, cr, cpos = concl
    cacc = []
    ucl, ucr = unfold(cl, defs, cacc), unfold(cr, defs, cacc)
    for i, c in enumerate(parents):
        if c.false or c.pos != cpos:
            continue
        k = 100000 * (i + 1)
        pacc = []
        ul, ur = unfold(shift(c.lhs, k), defs, pacc), unfold(shift(c.rhs, k), defs, pacc)
        th = _same((ul, ur), (ucl, ucr))
        if th is None:
            continue
        out = [(c, {v: subst(v + k, th) for v in c.vars})]
        out += [(dc, {v: subst(t, th) for v, t in sub.items()}) for dc, sub in pacc]
        out += cacc
        seen, uniq = set(), []
        for dc, sub in out:
            key = (dc.name, tuple(sorted(sub.items(), key=lambda kv: kv[0])))
            if key not in seen:
                seen.add(key)
                uniq.append((dc, sub))
        return uniq
    return None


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
        return (t[0],) + tuple(f(a) for a in t[1:])
    return {v: f(t) for v, t in sub.items()}


def _definition(name, formula, src, known_syms, indent):
    """an 'introduced' definition of a function or constant: (Lean line, clause, symbol, argument variables, body)."""
    cl = parse_clause(formula)
    if cl is None or cl[0] is None or not cl[0][2] or cl[1]:
        raise CertError(f"definition {name} not understood")
    l, r, _ = cl[0]
    m = re.search(r"new_symbols\(\w+,\[([^\]]*)\]", src)
    new = [x.strip() for x in m.group(1).split(",")] if m else []

    def head(t):
        return t[0] if isinstance(t, tuple) else (t if isinstance(t, str) else None)
    for a, b in ((l, r), (r, l)):
        sym = head(a)
        if sym is None or sym == "m" or sym in known_syms or (new and sym not in new):
            continue
        args = list(a[1:]) if isinstance(a, tuple) else []
        if not all(isinstance(x, int) for x in args) or len(set(args)) != len(args):
            continue
        if not tvars(b) <= set(args) or sym in _symbols(b):
            continue
        c = Clause(name, l, r, True)
        ty = " → ".join(["M"] * (len(args) + 1))
        if args:
            fun = "fun " + " ".join(f"X{v}" for v in args) + " => " + lean_term(b)
            prf = "fun " + " ".join(f"X{v}" for v in c.vars) + " => rfl"
        else:
            fun, prf = lean_term(b), "rfl"
        line = f"{indent}have ⟨{sym}, {name}⟩ : ∃ {sym} : {ty}, {c.body()} := ⟨{fun}, {prf}⟩"
        return line, c, sym, args, b
    raise CertError(f"definition {name} not understood")


def _symbols(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, tuple):
        acc.add(t[0])
        for a in t[1:]:
            _symbols(a, acc)
    elif isinstance(t, str):
        acc.add(t)
    return acc


def _sat_tree(clauses, env, assign, indent, budget):
    """Lean lines closing the goal False from split-only clauses, by case distinction on the split propositions.
    A clause whose literals are all false under the assignment is applied to the case hypotheses."""
    for c in clauses:
        if all(assign.get(s) == (not p) for s, p in c.splits):
            return [f"{indent}exact {c.name}" + "".join(f" hc{s}" for s, _ in c.splits)]
    free = [s for c in clauses for s, _ in c.splits if s not in assign]
    if not free:
        raise CertError("avatar: the propositional refutation was not reproduced")
    budget[0] -= 1
    if budget[0] < 0:
        raise CertError("avatar: propositional case tree too large")
    # the split name that occurs most often among the clauses still open
    s = max(sorted(set(free)), key=free.count)
    out = [f"{indent}refine (Classical.em {env[s]}).elim (fun hc{s} => ?_) (fun hc{s} => ?_)"]
    for val in (True, False):
        sub = _sat_tree(clauses, env, {**assign, s: val}, indent + "  ", budget)
        out.append(f"{indent}· " + sub[0].strip())
        out += sub[1:]
    return out


def link_to_lean(axioms, goal, proof_text, indent="  ") -> list:
    """Lean tactic lines proving `goal` (an equation (lhs, rhs) in phase-5 terms, or None for x = y) from `axioms`
    ([(lean name, (lhs, rhs))]), following one Vampire refutation.  The lines assume the goal's variables have
    been introduced as sK0, sK1, ... and end by closing the goal `lhs = rhs`."""
    steps = proof_steps(proof_text)
    if not steps:
        raise CertError("no proof steps parsed")
    ax = [Clause(n, conv(e[0]), conv(e[1]), True) for n, e in axioms]
    gl, gr = (0, 1) if goal is None else (conv(goal[0]), conv(goal[1]))
    gvars = sorted(tvars(gl) | tvars(gr))
    steps = refutation_core(steps)
    # only the input formulas that later inferences actually use are clauses of the refutation
    used = {p for s in steps if s[2] not in PRE for p in s[3]}
    steps = [s for s in steps if s[2] not in PRE or s[0] in used]
    # the negated conjecture clause tells which Skolem constant stands for which goal variable
    sk_map = None
    for name, f, rule, parents, src in steps:
        if rule not in PRE:
            continue
        cl = parse_clause(f)
        if cl is None or cl[0] is None or cl[0][2] or cl[1]:
            continue
        l, r, _ = cl[0]
        for a, b in ((gl, gr), (gr, gl)):
            th = match(("=", a, b), ("=", l, r), {})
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
    known, defs, env, sat = {}, {}, {}, []
    syms = set(skolems) | {"m"}
    closed = False

    def neg_body(ex, allowed, d):
        negs = [(pc, s) for pc, s in ex if not pc.pos]
        poss = [(pc, s) for pc, s in ex if pc.pos]
        pc, s = negs[0]
        haves = "; ".join(f"have h{i} := {qc.inst(_fix_free(qs, allowed, d), d)}" for i, (qc, qs) in enumerate(poss))
        return f"exact {pc.inst(_fix_free(s, allowed, d), d)} (by {haves + '; ' if haves else ''}grind)"

    for name, f, rule, parents, src in steps:
        if rule == "introduced":
            if "avatar_definition" in src:
                m = re.match(r"^\s*(spl\d+_\d+)\s*<=>\s*(.*)$", f.strip(), re.DOTALL)
                cl = parse_clause(m.group(2)) if m else None
                if cl is None or cl[0] is None or cl[1]:
                    raise CertError(f"avatar: definition {name} is not a unit component")
                env[m.group(1)] = "(" + Clause(name, cl[0][0], cl[0][1], cl[0][2]).body() + ")"
                continue
            line, c, sym, args, body = _definition(name, f, src, syms, indent)
            out.append(line)
            known[name] = c
            defs[sym] = (c, args, body)
            syms.add(sym)
            continue
        if name.startswith("s") and rule != "sat_conversion":
            continue                                               # inner steps of the SAT refutation: replayed below
        if rule == "avatar_sat_refutation":
            if not sat:
                raise CertError("avatar: no propositional clauses for the final refutation")
            out += _sat_tree(sat, env, {}, indent, [64])
            closed = True
            break
        cl = parse_clause(f)
        if cl is None:
            continue                                               # non-clausal preprocessing formula
        unit, splits = cl
        if unit is None:
            c = Clause(name, None, None, True, splits, env)
        else:
            c = Clause(name, unit[0], unit[1], unit[2], splits, env)
        ps = [known[p] for p in parents if p in known]
        if rule in SAME:                                           # the same clause under another name
            if len(ps) != 1 or set(ps[0].splits) != set(c.splits) or not c.false or not ps[0].false:
                raise CertError(f"avatar: {name} [{rule}] not understood")
            known[name] = ps[0]
            if rule == "sat_conversion":
                sat.append(ps[0])
            continue
        if rule == "avatar_split_clause":
            if not c.false or not ps or any(p.splits for p in ps):
                raise CertError(f"avatar: split clause {name} not understood")
            alts = ""
            if len(ps) == 1 and len(c.splits) == 1:               # the split name is the parent clause or its negation
                hy = c.hyps()[0]
                alts = f"exact {ps[0].name} {hy} | exact {hy} {ps[0].name} | "
            out.append(f"{indent}have {name} : {c.stmt()} := by {c.intro()}first | {alts}grind")
            known[name] = c
            continue
        if rule == "avatar_component_clause":
            if c.false:
                raise CertError(f"avatar: component clause {name} not understood")
            alts = ""
            if len(c.splits) == 1:                                 # the assumption is the component itself
                alts = "exact " + " ".join(c.hyps() + [f"X{v}" for v in c.vars]) + " | "
            out.append(f"{indent}have {name} : {c.stmt()} := by {c.intro()}first | {alts}grind")
            known[name] = c
            continue
        if rule.startswith("avatar"):
            raise CertError(f"avatar: rule {rule} not handled")
        if rule not in PRE:
            for p in ps:
                if not set(p.splits) <= set(c.splits):
                    raise CertError(f"avatar: an assumption of {p.name} is missing in {name}")
                if p.false:
                    raise CertError(f"avatar: propositional parent {p.name} of {name} [{rule}]")
        if c.false:                                                # $false, possibly under split assumptions
            ex = explain(ps, None)
            if ex is None:
                raise CertError(f"cannot re-derive $false at {name} [{rule}]")
            d = _default_of([], skolems)
            body = neg_body(ex, set(), d)
            if c.splits:
                out.append(f"{indent}have {name} : {c.stmt()} := by {c.intro()}{body}")
                known[name] = c
                continue
            out.append(f"{indent}{body}")
            closed = True
            break
        l, r, pos = unit
        d = _default_of(c.vars, skolems)
        allowed = set(c.vars)
        if rule in PRE:
            if splits:
                raise CertError(f"avatar: input clause {name} with split literals")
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
            ex = None if rule in DEFRULES else explain(ps, (l, r, pos))
            if ex is None and defs:
                ex = explain_defs(ps, (l, r, pos), defs)
            if ex is None and rule in DEFRULES:
                ex = explain(ps, (l, r, pos))
            if ex is None:
                raise CertError(f"cannot re-derive {name} [{rule}] from {parents}")
            if pos:
                body = "; ".join(f"have h{i} := {pc.inst(_fix_free(s, allowed, d), d)}" for i, (pc, s) in enumerate(ex)) + "; grind"
            else:
                body = neg_body(ex, allowed, d)
        if pos:
            out.append(f"{indent}have {name} : {c.stmt()} := by {c.intro()}{body}")
        elif body is None:
            out.append(f"{indent}have {name} : {c.stmt()} := by {c.intro()}intro heq; exact nh (by grind)")
        else:
            out.append(f"{indent}have {name} : {c.stmt()} := by {c.intro()}intro heq; {body}")
        known[name] = c
    if not closed:
        raise CertError("the refutation has no final $false step")
    return out, skolems, (g_l, g_r)


def certificate(law, chain) -> str:
    """law: canonical (lhs, rhs) with lhs the variable 0 (phase-5 terms).  chain: [(goal equation or None, proof
    text)], each link proved from the law and the goals of the earlier links.  Returns the submission body."""
    nv = len(variables(law[0]) | variables(law[1]))
    vs = " ".join(f"X{i}" for i in range(nv))
    lines = ["theorem solution : Problem.TrivialGoal := by",
             "  intro M op h",
             f"  have ax0 : ∀ {vs} : M, {lean_term(conv(law[0]))} = {lean_term(conv(law[1]))} := fun {vs} => h {vs}"]
    axioms = [("ax0", law)]
    for i, (goal, proof) in enumerate(chain):
        body, skolems, (g_l, g_r) = link_to_lean(axioms, goal, proof, indent="    " if goal is not None else "  ")
        if goal is None:
            lines.append(f"  intro {' '.join(skolems)}")
            lines += body
        else:
            name = f"lem{i + 1}"
            c = Clause(name, conv(goal[0]), conv(goal[1]), True)
            lines.append(f"  have {name} : {c.stmt()} := by")
            lines.append(f"    intro {' '.join(skolems)}")
            lines += body
            axioms.append((name, goal))
    if chain[-1][0] is not None:
        raise CertError("the last link must prove x = y")
    return "\n".join(lines) + "\n"


def problem_header(law) -> str:
    """ALPS's generated statement (same text as external/ALPS/judge/answer_spec.problem_header, binders in
    first-seen order x, then the other variables as they appear).  Variable names are those of
    protected.phase5.terms5.show_law (26 letters; p8.lean_cert's copy has only 'xyzwuv' and raises IndexError for a
    law with seven or more variables: fixed here, reviewer 2026-11-16)."""
    from protected.phase5.terms5 import NAMES as names
    nv = len(variables(law[0]) | variables(law[1]))
    if nv > len(names):
        raise CertError(f"a law with {nv} variables has no single-letter names")

    def tm(t):
        return names[t] if isinstance(t, int) else f"(op {tm(t[0])} {tm(t[1])})"
    binders = " ".join(names[:nv])
    return (f"namespace Problem\n\ndef Law {{M : Type}} (op : M → M → M) : Prop :=\n  ∀ {binders} : M, {tm(law[0])} = {tm(law[1])}\n\n"
            "def AustinGoal : Prop :=\n  ∃ (M : Type) (op : M → M → M), (∃ a b : M, a ≠ b) ∧ Law op\n\n"
            "def TrivialGoal : Prop :=\n  ∀ (M : Type) (op : M → M → M), Law op → ∀ a b : M, a = b\n\nend Problem\n\n")


FOOTER = "\nexample : Problem.TrivialGoal := solution\n\n#print axioms solution\n"


def full_file(law, chain) -> str:
    return problem_header(law) + certificate(law, chain) + FOOTER
