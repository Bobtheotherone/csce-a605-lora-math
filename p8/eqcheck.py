"""Phase 8: an independent checker of collapse chains (INVARIANTS A2: a second checker in different code).

A collapse chain is: a law, lemmas W1 .. Wk and the final goal x = y, with one Vampire refutation per link.  Link i
claims  law, W1 .. W(i-1) |= Wi  (the last link: |= x = y).  This module re-checks every link WITHOUT Lean, without
p8.lean_cert and without protected.phase5 (no term, unification or rewriting code is shared).  The only import is
p8.tptp.proof_steps, which splits the proof text into (name, formula text, rule, parents); the formulas are parsed
here.

What is checked for one refutation (check_leg):
  1. step names are unique, every parent is defined EARLIER in the text (no cyclic justification), and a `$false`
     step exists; only the steps that `$false` depends on are checked (the others cannot matter);
  2. INPUT CLAUSES (preprocessing steps that an inference uses as a parent).  A positive one must be a variant, up to
     the symmetry of =, of a stated axiom.  A negative one must be the stated goal with its variables replaced
     one-to-one by Skolem constants, and the refutation may use only one such clause.  The preprocessing steps above
     an input clause (negated_conjecture, skolemize, ...) are NOT trusted and not needed: the two conditions are by
     themselves what "refute the axioms plus the negated goal" requires;
  3. INFERENCES (every other step, whatever its rule name).  The search proposes a single paramodulation step (one
     unifier of a side of one parent with a non-variable subterm of the other parent; superposition, forward and
     backward demodulation are instances), with Vampire's all-occurrences replacement, or an instance / symmetry
     step, or the final resolution of a negative unit against a positive unit.  A proposal is accepted only if
       (a) the result is a variant of the stated conclusion (strict=True; an instance with strict=False), and
       (b) the TRUSTED test passes: with the conclusion's variables read as constants, the ground congruence closure
           of the instantiated parents contains the conclusion (for a negative conclusion u != v: the closure of the
           instantiated positive parent and u = v contains the instantiated negative parent's two sides).
     Soundness rests on (b), on the parser and on the input-clause test; the search (a) only finds the instance.

check_chain walks the links, adds each proved lemma to the axioms of the next link and requires that the last link
proves x = y with two different variables.  The verdict names the first failing link and step.

Terms here: a variable is a str starting with an upper-case letter, a (Skolem) constant a str starting with a
lower-case letter, a product a 2-tuple.
"""
from __future__ import annotations

import json
import re
import sys

from p8.tptp import proof_steps

sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))

PRE = {"file", "introduced", "negated_conjecture", "ennf_transformation", "nnf_transformation", "skolemize",
       "skolemisation", "flattening", "rectify", "cnf_transformation", "pure_predicate_removal",
       "true_and_false_elimination"}


class Reject(Exception):
    pass


# ------------------------------------------------------------------ terms
def is_var(t) -> bool:
    return isinstance(t, str) and t[:1].isupper()


def tvars(t, acc=None) -> set:
    acc = set() if acc is None else acc
    stack = [t]
    while stack:
        u = stack.pop()
        if isinstance(u, tuple):
            stack.extend(u)
        elif is_var(u):
            acc.add(u)
    return acc


def subst(t, th: dict):
    """uniform replacement of variables (and of nothing else) by th; variables outside th stay."""
    if isinstance(t, tuple):
        return (subst(t[0], th), subst(t[1], th))
    return th.get(t, t) if is_var(t) else t


def rename(t, prefix: str):
    if isinstance(t, tuple):
        return (rename(t[0], prefix), rename(t[1], prefix))
    return prefix + t if is_var(t) else t


def nonvar_positions(t, p=()):
    """(position, subterm) of every subterm that is not a variable."""
    if is_var(t):
        return
    yield p, t
    if isinstance(t, tuple):
        yield from nonvar_positions(t[0], p + (0,))
        yield from nonvar_positions(t[1], p + (1,))


def put(t, p, u):
    if not p:
        return u
    return (put(t[0], p[1:], u), t[1]) if p[0] == 0 else (t[0], put(t[1], p[1:], u))


def replace_all(t, old, new):
    if t == old:
        return new
    if isinstance(t, tuple):
        return (replace_all(t[0], old, new), replace_all(t[1], old, new))
    return t


# ------------------------------------------------------------------ parsing
_TOK = re.compile(r"\s*(\$false|!=|[A-Za-z_][A-Za-z_0-9]*|[()\[\],=!:~?|&])")


def _toks(s: str) -> list:
    s, out, i = s.strip(), [], 0
    while i < len(s):
        m = _TOK.match(s, i)
        if not m:
            raise Reject(f"cannot tokenise {s[i:i + 20]!r}")
        out.append(m.group(1))
        i = m.end()
    return out


def _term(tk, i):
    if i >= len(tk):
        raise Reject("term expected at the end")
    t = tk[i]
    if t == "m":
        if tk[i + 1:i + 2] != ["("]:
            raise Reject("( expected after m")
        a, i = _term(tk, i + 2)
        if tk[i:i + 1] != [","]:
            raise Reject(", expected")
        b, i = _term(tk, i + 1)
        if tk[i:i + 1] != [")"]:
            raise Reject(") expected")
        return (a, b), i + 1
    if re.fullmatch(r"X\d+", t) or re.fullmatch(r"sK\d+", t):
        return t, i + 1
    raise Reject(f"unexpected token {t!r} in a term")


def parse_clause(text: str):
    """TPTP text of a unit clause -> ("F",) for $false, or (positive, lhs, rhs).  Raises Reject for anything else
    (quantifier alternations, negation signs, disjunctions, unknown symbols, variables that are not quantified)."""
    tk = _toks(text)
    lo, hi, bound = 0, len(tk), set()
    while lo < hi:
        if tk[lo] == "(":
            d, j = 0, lo
            while j < hi:
                d += tk[j] == "("
                d -= tk[j] == ")"
                if d == 0:
                    break
                j += 1
            if j != hi - 1:
                raise Reject("not a unit clause (parentheses)")
            lo, hi = lo + 1, hi - 1
        elif tk[lo] == "!":
            if tk[lo + 1:lo + 2] != ["["]:
                raise Reject("[ expected after !")
            j = lo + 2
            while j < hi and tk[j] != "]":
                if tk[j] != ",":
                    if not re.fullmatch(r"X\d+", tk[j]):
                        raise Reject("bad quantified variable")
                    bound.add(tk[j])
                j += 1
            if tk[j + 1:j + 2] != [":"]:
                raise Reject(": expected after the quantifier")
            lo = j + 2
        else:
            break
    if tk[lo:hi] == ["$false"]:
        return ("F",)
    a, i = _term(tk[:hi], lo)
    if tk[i:i + 1] not in (["="], ["!="]) or i >= hi:
        raise Reject("= or != expected")
    b, j = _term(tk[:hi], i + 1)
    if j != hi:
        raise Reject("trailing tokens after the equation")
    if not (tvars(a) | tvars(b)) <= bound:
        raise Reject("a variable is not quantified")
    return (tk[i] == "=", a, b)


_LTOK = re.compile(r"\s*([A-Za-z][0-9]*|\*|◇|⋄|\(|\)|=|≃)")


def parse_eq(s):
    """a stated equation: lab text 'x*y = (y*x)*x', a pair of lab terms (int / 2-tuple or list), or None for
    x = y.  Returns (lhs, rhs) in this module's terms (variables 'V...')."""
    if s is None:
        return ("Vx", "Vy")
    if not isinstance(s, str):
        def conv(t):
            if isinstance(t, bool) or not isinstance(t, (int, tuple, list)):
                raise Reject(f"bad term {t!r}")
            if isinstance(t, int):
                return f"V{t}"
            if len(t) != 2:
                raise Reject(f"bad term {t!r}")
            return (conv(t[0]), conv(t[1]))
        if len(s) != 2:
            raise Reject("an equation is a pair")
        return (conv(s[0]), conv(s[1]))
    tk, i, s = [], 0, s.strip()
    while i < len(s):
        m = _LTOK.match(s, i)
        if not m:
            raise Reject(f"cannot tokenise the equation at {s[i:i + 10]!r}")
        tk.append(m.group(1))
        i = m.end()
    eqs = [k for k, t in enumerate(tk) if t in ("=", "≃")]
    if len(eqs) != 1:
        raise Reject("exactly one = expected")

    def atom(part, i):
        if i >= len(part):
            raise Reject("unexpected end of the equation")
        if part[i] == "(":
            t, i = expr(part, i + 1)
            if part[i:i + 1] != [")"]:
                raise Reject("missing )")
            return t, i + 1
        if part[i][0].isalpha():
            return "V" + part[i], i + 1
        raise Reject(f"unexpected token {part[i]!r}")

    def expr(part, i):
        t, i = atom(part, i)
        while i < len(part) and part[i] in ("*", "◇", "⋄"):
            u, i = atom(part, i + 1)
            t = (t, u)
        return t, i

    sides = []
    for part in (tk[:eqs[0]], tk[eqs[0] + 1:]):
        t, i = expr(part, 0)
        if i != len(part):
            raise Reject("trailing tokens in the equation")
        sides.append(t)
    return (sides[0], sides[1])


# ------------------------------------------------------------------ unification and matching (the search side)
def _walk(t, s):
    while isinstance(t, str) and t in s:
        t = s[t]
    return t


def _occurs(v, t, s) -> bool:
    stack = [t]
    while stack:
        u = _walk(stack.pop(), s)
        if u == v:
            return True
        if isinstance(u, tuple):
            stack.extend(u)
    return False


def unify(pairs, s=None):
    """most general unifier of the pairs as a triangular substitution, or None."""
    s = dict(s or {})
    stack = list(pairs)
    while stack:
        x, y = stack.pop()
        x, y = _walk(x, s), _walk(y, s)
        if x is y or (isinstance(x, str) and x == y):
            continue
        if is_var(x) and is_var(y) and x[:1] != "A" and y[:1] == "A":
            x, y = y, x                     # bind the variable of the equation: a demodulation leaves B untouched
        if is_var(x):
            if _occurs(x, y, s):
                return None
            s[x] = y
        elif is_var(y):
            if _occurs(y, x, s):
                return None
            s[y] = x
        elif isinstance(x, tuple) and isinstance(y, tuple):
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))
        else:
            return None
    return s


def resolve(t, s):
    t = _walk(t, s)
    if isinstance(t, tuple):
        return (resolve(t[0], s), resolve(t[1], s))
    return t


def match_pair(a, b, bijective: bool):
    """th with a th == b for the pairs a, b (same orientation): a one-way match, or a variable renaming that is
    one-to-one when bijective.  None if there is none."""
    fwd, bwd = {}, {}
    stack = [(a[0], b[0]), (a[1], b[1])]
    while stack:
        x, y = stack.pop()
        if is_var(x):
            if bijective and not is_var(y):
                return None
            if fwd.setdefault(x, y) != y:
                return None
            if bijective and bwd.setdefault(y, x) != x:
                return None
        elif isinstance(x, tuple):
            if not isinstance(y, tuple):
                return None
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))
        elif x != y:
            return None
    return fwd


def skolem_instance(goal, clause) -> bool:
    """clause (lhs, rhs) is the goal with its variables replaced one-to-one by constants (either orientation)."""
    for c in (clause, (clause[1], clause[0])):
        fwd, bwd, ok = {}, {}, True
        stack = [(goal[0], c[0]), (goal[1], c[1])]
        while stack and ok:
            x, y = stack.pop()
            if is_var(x):
                ok = isinstance(y, str) and not is_var(y) and fwd.setdefault(x, y) == y and bwd.setdefault(y, x) == x
            elif isinstance(x, tuple):
                ok = isinstance(y, tuple)
                if ok:
                    stack.append((x[0], y[0]))
                    stack.append((x[1], y[1]))
            else:
                ok = False          # a stated goal has no constants
        if ok:
            return True
    return False


# ------------------------------------------------------------------ ground congruence closure (the trusted side)
class Closure:
    def __init__(self):
        self.ids, self.up, self.apps = {}, [], []

    def node(self, t) -> int:
        k = self.ids.get(t)
        if k is None:
            if isinstance(t, tuple):
                a, b = self.node(t[0]), self.node(t[1])
                k = len(self.up)
                self.apps.append((k, a, b))
            else:
                k = len(self.up)
            self.up.append(k)
            self.ids[t] = k
        return k

    def find(self, k: int) -> int:
        while self.up[k] != k:
            self.up[k] = self.up[self.up[k]]
            k = self.up[k]
        return k

    def union(self, a: int, b: int) -> bool:
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.up[a] = b
        return True

    def close(self):
        changed = True
        while changed:
            changed, sig = False, {}
            for k, a, b in self.apps:
                key = (self.find(a), self.find(b))
                j = sig.setdefault(key, k)
                if j != k and self.union(j, k):
                    changed = True


def entails(eqs, goal) -> bool:
    """do the ground equations (every atom, variables included, is read as a constant) entail goal[0] = goal[1]?"""
    cc = Closure()
    ga, gb = cc.node(goal[0]), cc.node(goal[1])
    for a, b in eqs:
        cc.union(cc.node(a), cc.node(b))
    cc.close()
    return cc.find(ga) == cc.find(gb)


# ------------------------------------------------------------------ one inference
def _trusted(a_inst, b_inst, b_pos, concl) -> bool:
    """a_inst: an instance of the positive parent; b_inst: an instance of the other parent (b_pos: its sign);
    concl: (lhs, rhs) of the conclusion, which has the sign of b."""
    if b_pos:
        return entails([a_inst, b_inst], concl)
    return entails([a_inst, concl], b_inst)


def _paramodulants(A, B, partial: bool = False):
    """A = (l, r) positive, B = (s, t), variable-disjoint (A's variables start with 'A', B's with 'B').  Yields
    (instance of A, instance of B, result pair) for the single paramodulation steps from A into a non-variable
    subterm of B.  partial=False: every occurrence of the instantiated side of A is replaced in the whole literal
    (Vampire's EqHelper::replace), so one candidate per distinct subterm suffices.  partial=True: the other
    candidates, where only the occurrences in one side of B, or only the one at the position, are replaced."""
    for l, r in ((A[0], A[1]), (A[1], A[0])):
        done = set()
        for side in (0, 1):
            for p, sub in nonvar_positions(B[side]):
                if not partial:
                    if sub in done:
                        continue
                    done.add(sub)
                s = unify([(l, sub)])
                if s is None:
                    continue
                ls, rs = resolve(l, s), resolve(r, s)
                if ls == rs:
                    continue
                bs = (resolve(B[0], s), resolve(B[1], s)) if any(k[:1] == "B" for k in s) else B
                full = (replace_all(bs[0], ls, rs), replace_all(bs[1], ls, rs))
                if not partial:
                    yield (ls, rs), bs, full
                    continue
                one_side = (full[0], bs[1]) if side == 0 else (bs[0], full[1])
                one_pos = (put(bs[0], p, rs), bs[1]) if side == 0 else (bs[0], put(bs[1], p, rs))
                if one_side != full:
                    yield (ls, rs), bs, one_side
                if one_pos != full and one_pos != one_side:
                    yield (ls, rs), bs, one_pos


def check_inference(parents: list, concl, strict: bool = True) -> str:
    """parents: parsed clauses; concl: a parsed clause.  Returns the kind of justification, or raises Reject."""
    if any(p[0] == "F" for p in parents):
        raise Reject("a parent is $false")
    if len(parents) == 1:
        pos, s, t = parents[0]
        if concl[0] == "F":
            if pos:
                raise Reject("$false from one positive clause")
            u = unify([(s, t)])
            if u is not None and entails([], (resolve(s, u), resolve(t, u))):
                return "trivial inequality"
            raise Reject("the two sides of the negative parent do not unify")
        if concl[0] != pos:
            raise Reject("sign change in a one-parent step")
        for c in ((concl[1], concl[2]), (concl[2], concl[1])):
            th = match_pair((s, t), c, False)
            if th is not None and (subst(s, th), subst(t, th)) == c:
                return "instance"
        raise Reject("the conclusion is not an instance of its parent")
    if len(parents) != 2:
        raise Reject(f"{len(parents)} parents: not a unit paramodulation step")
    # Vampire writes the rewritten clause first and the equation second, so that assignment of roles is tried first;
    # the all-occurrences replacement is tried for both assignments before the partial replacements.
    for partial in (False, True):
        for i, j in ((1, 0), (0, 1)):
            if not parents[i][0]:
                continue
            A = (rename(parents[i][1], "A"), rename(parents[i][2], "A"))
            B = (rename(parents[j][1], "B"), rename(parents[j][2], "B"))
            b_pos = parents[j][0]
            if concl[0] == "F":
                if b_pos:
                    continue
                if not partial:
                    for l, r in ((A[0], A[1]), (A[1], A[0])):          # unit resolution of the negative literal
                        u = unify([(l, B[0]), (r, B[1])])
                        if u is not None and entails([(resolve(l, u), resolve(r, u))],
                                                     (resolve(B[0], u), resolve(B[1], u))):
                            return "unit resolution"
                for a_inst, b_inst, res in _paramodulants(A, B, partial):    # one rewrite, then a trivial inequality
                    u = unify([(res[0], res[1])])
                    if u is not None and entails([(resolve(a_inst[0], u), resolve(a_inst[1], u))],
                                                 (resolve(b_inst[0], u), resolve(b_inst[1], u))):
                        return "paramodulation + trivial inequality"
                continue
            if concl[0] != b_pos:
                continue
            for a_inst, b_inst, res in _paramodulants(A, B, partial):
                for c in ((concl[1], concl[2]), (concl[2], concl[1])):
                    th = match_pair(res, c, strict)
                    if th is None:
                        continue
                    at = (subst(a_inst[0], th), subst(a_inst[1], th))
                    bt = (subst(b_inst[0], th), subst(b_inst[1], th))
                    if _trusted(at, bt, b_pos, c):
                        return "paramodulation (partial replacement)" if partial else "paramodulation"
    raise Reject("no single paramodulation / demodulation / resolution step of the parents gives the conclusion")


# ------------------------------------------------------------------ one refutation
def check_leg(axioms: list, goal, proof, strict: bool = True) -> dict:
    """axioms: stated equations (parse_eq forms); goal: the stated goal (None = x = y); proof: Vampire's TPTP proof
    text, or the list of steps (name, formula text, rule, parents).
    Returns {"ok", "fail": None | {"step", "rule", "reason"}, "steps", "inferences", "inputs", "kinds"}."""
    out = {"ok": False, "fail": None, "steps": 0, "inferences": 0, "inputs": 0, "kinds": {}}

    def fail(step, rule, reason):
        out["fail"] = {"step": step, "rule": rule, "reason": reason}
        return out
    try:
        ax = [parse_eq(a) for a in axioms]
        g = parse_eq(goal)
    except Reject as e:
        return fail(None, None, f"stated axioms / goal: {e}")
    if any(not is_var(v) for e in ax + [g] for v in _atoms(e)):
        return fail(None, None, "a stated axiom or goal contains a constant")
    steps = proof_steps(proof) if isinstance(proof, str) else [tuple(s) for s in proof]
    index = {}
    for k, (name, f, rule, ps) in enumerate(steps):
        if name in index:
            return fail(name, rule, "duplicate step name")
        index[name] = k
    root = next((s for s in reversed(steps) if s[1].strip() == "$false"), None)
    if root is None:
        return fail(None, None, "no $false step")
    core, stack = set(), [root[0]]
    while stack:
        n = stack.pop()
        if n in core:
            continue
        core.add(n)
        for p in steps[index[n]][3]:
            if p not in index:
                return fail(n, steps[index[n]][2], f"unknown parent {p}")
            if index[p] >= index[n]:
                return fail(n, steps[index[n]][2], f"parent {p} is not an earlier step")
            stack.append(p)
    used_by_inference = {p for n in core if steps[index[n]][2] not in PRE for p in steps[index[n]][3]}
    clause, negatives = {}, []
    for name, f, rule, ps in steps:
        if name not in core:
            continue
        out["steps"] += 1
        if rule in PRE:
            if name not in used_by_inference:
                continue                       # above the input clauses: neither trusted nor needed
            try:
                c = parse_clause(f)
            except Reject as e:
                return fail(name, rule, f"input clause: {e}")
            if c[0] == "F":
                return fail(name, rule, "input clause is $false")
            pair = (c[1], c[2])
            if c[0]:
                if not any(match_pair(pair, a, True) is not None or match_pair(pair, (a[1], a[0]), True) is not None
                           for a in ax):
                    return fail(name, rule, "positive input clause is not one of the stated axioms")
            else:
                if not skolem_instance(g, pair):
                    return fail(name, rule, "negative input clause is not the negation of the stated goal")
                if negatives and pair not in negatives and (pair[1], pair[0]) not in negatives:
                    return fail(name, rule, "a second, different negated goal")
                negatives.append(pair)
            clause[name] = c
            out["inputs"] += 1
            continue
        try:
            c = parse_clause(f)
            for p in ps:
                if p not in clause:
                    raise Reject(f"parent {p} is not a checked clause")
            kind = check_inference([clause[p] for p in ps], c, strict)
        except Reject as e:
            return fail(name, rule, str(e))
        except RecursionError:
            return fail(name, rule, "term too deep")
        clause[name] = c
        out["inferences"] += 1
        out["kinds"][kind] = out["kinds"].get(kind, 0) + 1
    if root[2] in PRE:
        return fail(root[0], root[2], "$false is not derived by an inference")
    out["ok"] = True
    return out


def _atoms(e):
    stack, acc = [e], []
    while stack:
        u = stack.pop()
        if isinstance(u, tuple):
            stack.extend(u)
        else:
            acc.append(u)
    return acc


# ------------------------------------------------------------------ a chain
def check_chain(law, chain: list, strict: bool = True) -> dict:
    """chain: [(goal, proof)] in order; goal is a lemma (text or pair of lab terms) or None for x = y; link i may use
    the law and the goals of the links before it.  The last link has to prove x = y.
    Returns {"ok", "links": [per-link verdicts], "fail": None | {"link", "step", "rule", "reason"}}."""
    out = {"ok": False, "links": [], "fail": None}
    if not chain:
        out["fail"] = {"link": None, "step": None, "rule": None, "reason": "empty chain"}
        return out
    try:
        last = parse_eq(chain[-1][0])
    except Reject as e:
        out["fail"] = {"link": len(chain) - 1, "step": None, "rule": None, "reason": f"last goal: {e}"}
        return out
    if not (is_var(last[0]) and is_var(last[1]) and last[0] != last[1]):
        out["fail"] = {"link": len(chain) - 1, "step": None, "rule": None, "reason": "the last link does not prove x = y"}
        return out
    axioms = [law]
    for k, (goal, proof) in enumerate(chain):
        v = check_leg(axioms, goal, proof, strict)
        out["links"].append(v)
        if not v["ok"]:
            out["fail"] = dict(v["fail"], link=k)
            return out
        axioms.append(goal)
    out["ok"] = True
    return out


def main(argv=None):
    """python -m p8.eqcheck <states.json> [<out.json>]: checks every solved state of a p8.chain.dump_states file
    ({id: {"law": text, "proofs": [[goal text or null, proof text], ...], "solved": bool}}) and prints one line per
    law."""
    argv = sys.argv[1:] if argv is None else argv
    if not argv:
        print(main.__doc__)
        return 2
    states = json.load(open(argv[0], encoding="utf-8"))
    items = states.items() if isinstance(states, dict) else enumerate(states)
    res = {}
    for key, s in items:
        if not s.get("solved", True):
            continue
        v = check_chain(s["law"], [(g, p) for g, p in s["proofs"]])
        res[str(key)] = {"ok": v["ok"], "fail": v["fail"], "links": len(v["links"])}
        print(key, "ACCEPT" if v["ok"] else f"REJECT {v['fail']}")
    print(f"accepted {sum(r['ok'] for r in res.values())} of {len(res)}")
    if len(argv) > 1:
        json.dump(res, open(argv[1], "w", encoding="utf-8"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
