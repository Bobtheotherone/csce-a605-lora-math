"""p8/treemodel.py -- TM: ordered guarded rewrite rules for a magma operation on finite binary trees.

Human-written machinery (credit: lab agent 'treemodel', 2026-11-13); general, written without looking at any target law.

CARRIER   finite binary trees over atoms: an atom is a string ('a', 'b', ...), a free pair is a 2-tuple (l, r).
PROGRAM   an ordered list of rules, separated by ';' on one line:

              PA, PB | LIT & LIT & ... -> RESULT          (the guard '| ...' is optional)

          PA, PB, RESULT and all terms are built from variable names and free pairs <t,t>.  A variable may repeat
          (nonlinear pattern = equality test).  Guard literals, read left to right:
              t == p         t is fully bound; p is matched against it (binds p's new variables, tests the others)
              t != p         both fully bound; true when the trees differ
              op(u,v) == p   RECURSIVE call: the value of op(u, v) is matched against p (binding allowed)
              op(u,v) != p   the value of op(u, v) differs from p (all bound)
              op(u,v) ~ p    p matches op(u, v) OR the free pair <u,v>   (this is the clause format's S(u, v, p))
              atom(t)        t is an atom               pair(t)   t is a pair
SEMANTICS op(a, b) = RESULT of the first rule whose patterns match (a, b) and whose guard holds; default = the free
          pair <a, b>.  Measure: m(a, b) = max(size a, size b), size = number of nodes.  A recursive call op(u, v)
          inside the evaluation of op(a, b) is LEGAL only when m(u, v) < m(a, b); a literal with an illegal call is
          false (for '~' only the free-pair alternative remains).  It is always legal when u and v are proper
          subterms of the inputs.  Hence EVERY program denotes a total operation and evaluation terminates.
CHECK     bounded_check(law, rules): exhaustive over all assignments of trees with at most n pairings over the atoms
          (a, b), in order of total size, then adversarial assignments built from the rule patterns nested into
          themselves and each other.  A pass is a BOUNDED fact (INVARIANTS A2/I5), never an entailment.
          On failure: the smallest failing assignment with its evaluation trace, as a short text (obstruction).
BRIDGES   from_clauses: clause programs of protected/phase6 (forward-translatable ones) -> TM rules.
          to_lean: TM rules -> Lean 4 definition (structural recursion on a fuel argument; core Lean only).

CLI       python -m p8.treemodel check "x = (x*y)*y" "<A,A>, A -> A ; A, B | A != B -> A"
          python -m p8.treemodel crosscheck --out runs8/agents/treemodel/crosscheck.jsonl [--start 0 --stop 402]
          python -m p8.treemodel lean --out runs8/agents/treemodel/lean
"""
from __future__ import annotations

import itertools
import json
import random
import re
import sys
import time
from functools import lru_cache

from protected.phase5.terms5 import parse_law, show_law, show as show_term, variables, NAMES, dual


class TMError(ValueError):
    pass


class NotTranslatable(TMError):
    pass


# ---------------------------------------------------------------- trees and terms
@lru_cache(maxsize=None)
def tsize(t) -> int:
    """Number of nodes (atoms and pairs)."""
    return 1 if isinstance(t, str) else 1 + tsize(t[0]) + tsize(t[1])


def tvars(t, acc=None) -> set:
    acc = set() if acc is None else acc
    if isinstance(t, str):
        acc.add(t)
    else:
        tvars(t[0], acc)
        tvars(t[1], acc)
    return acc


def tmatch(p, t, env):
    """One-way matching of pattern p against the tree t; env is extended in place (pass a copy)."""
    if isinstance(p, str):
        if p in env:
            return env if env[p] == t else None
        env[p] = t
        return env
    if isinstance(t, str):
        return None
    if tmatch(p[0], t[0], env) is None:
        return None
    return tmatch(p[1], t[1], env)


def tinst(p, env):
    return env[p] if isinstance(p, str) else (tinst(p[0], env), tinst(p[1], env))


def show_tree(t) -> str:
    return t if isinstance(t, str) else f"<{show_tree(t[0])},{show_tree(t[1])}>"


# ---------------------------------------------------------------- rules, parser, printer
class Rule:
    __slots__ = ("pa", "pb", "guard", "res")

    def __init__(self, pa, pb, guard, res):
        self.pa, self.pb, self.guard, self.res = pa, pb, [tuple(g) for g in guard], res
        self.check()

    def check(self):
        """Binding discipline: every term that is read must be bound by the patterns or by an earlier literal."""
        bound = tvars(self.pa) | tvars(self.pb)

        def need(t, what):
            miss = tvars(t) - bound
            if miss:
                raise TMError(f"unbound variable {sorted(miss)[0]!r} in {what}")
        for g in self.guard:
            k = g[0]
            if k == "eq":
                need(g[1], "left side of ==")
                bound |= tvars(g[2])
            elif k == "ne":
                need(g[1], "!=")
                need(g[2], "!=")
            elif k in ("call", "S"):
                need(g[1], "op(...) argument")
                need(g[2], "op(...) argument")
                bound |= tvars(g[3])
            elif k == "ncall":
                for u in g[1:]:
                    need(u, "op(...) !=")
            elif k in ("atom", "pair"):
                need(g[1], k)
            else:
                raise TMError(f"unknown literal kind {k!r}")
        need(self.res, "result")

    def key(self):
        return (self.pa, self.pb, tuple(self.guard), self.res)

    def __eq__(self, other):
        return isinstance(other, Rule) and self.key() == other.key()

    def __hash__(self):
        return hash(self.key())


_TOK = re.compile(r"\s*(->|==|!=|=|[A-Za-z_][A-Za-z0-9_']*|[<>(),;|&~])")
_RESERVED = ("op", "atom", "pair")


def _tokens(s):
    pos, out = 0, []
    s = s.strip()
    while pos < len(s):
        m = _TOK.match(s, pos)
        if not m:
            raise TMError(f"bad character at {pos}: {s[pos:pos + 8]!r}")
        out.append(m.group(1))
        pos = m.end()
    return out


class _P:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def eat(self, tok=None):
        if self.i >= len(self.t):
            raise TMError("unexpected end")
        x = self.t[self.i]
        if tok is not None and x != tok:
            raise TMError(f"expected {tok!r}, got {x!r}")
        self.i += 1
        return x

    def term(self):
        if self.peek() == "<":
            self.eat("<")
            a = self.term()
            self.eat(",")
            b = self.term()
            self.eat(">")
            return (a, b)
        name = self.eat()
        if not re.match(r"[A-Za-z_]", name):
            raise TMError(f"bad term {name!r}")
        if name in _RESERVED:
            raise TMError(f"reserved word {name!r} used as a variable")
        return name

    def lit(self):
        if self.peek() == "op" and self.peek(1) == "(":
            self.eat()
            self.eat("(")
            u = self.term()
            self.eat(",")
            v = self.term()
            self.eat(")")
            o = self.eat()
            if o not in ("==", "=", "!=", "~"):
                raise TMError(f"expected ==, != or ~ after op(...), got {o!r}")
            return ({"==": "call", "=": "call", "!=": "ncall", "~": "S"}[o], u, v, self.term())
        if self.peek() in ("atom", "pair") and self.peek(1) == "(":
            k = self.eat()
            self.eat("(")
            u = self.term()
            self.eat(")")
            return (k, u)
        u = self.term()
        o = self.eat()
        if o not in ("==", "=", "!="):
            raise TMError(f"expected == or !=, got {o!r}")
        return ("ne" if o == "!=" else "eq", u, self.term())

    def rule(self):
        if self.peek() == "op" and self.peek(1) == "(":       # lenient: 'op(PA, PB) ...'
            self.eat()
            self.eat("(")
            pa = self.term()
            self.eat(",")
            pb = self.term()
            self.eat(")")
        else:
            pa = self.term()
            self.eat(",")
            pb = self.term()
        guard = []
        if self.peek() == "|":
            self.eat("|")
            guard.append(self.lit())
            while self.peek() == "&":
                self.eat("&")
                guard.append(self.lit())
        self.eat("->")
        return Rule(pa, pb, guard, self.term())

    def program(self):
        rules = [self.rule()]
        while self.peek() == ";":
            self.eat(";")
            if self.peek() is None:
                break
            rules.append(self.rule())
        if self.peek() is not None:
            raise TMError(f"trailing token {self.peek()!r}")
        return rules


def parse_program(text: str, max_len: int = 800):
    """One line of text -> list of Rule.  The empty program 'free' is the free magma."""
    s = (text or "").strip().split("\n")[0].strip().rstrip(".")
    if s == "free":
        return []
    if not s or len(s) > max_len:
        raise TMError("empty or too long")
    return _P(_tokens(s)).program()


def show_lit(g) -> str:
    k = g[0]
    if k == "eq":
        return f"{show_tree(g[1])} == {show_tree(g[2])}"
    if k == "ne":
        return f"{show_tree(g[1])} != {show_tree(g[2])}"
    if k in ("atom", "pair"):
        return f"{k}({show_tree(g[1])})"
    o = {"call": "==", "ncall": "!=", "S": "~"}[k]
    return f"op({show_tree(g[1])},{show_tree(g[2])}) {o} {show_tree(g[3])}"


def show_rule(r: Rule) -> str:
    g = (" | " + " & ".join(show_lit(x) for x in r.guard)) if r.guard else ""
    return f"{show_tree(r.pa)}, {show_tree(r.pb)}{g} -> {show_tree(r.res)}"


def show_program(rules) -> str:
    return " ; ".join(show_rule(r) for r in rules) if rules else "free"


# ---------------------------------------------------------------- evaluator
class Model:
    """The operation denoted by a rule list.  memo: (a, b) -> (value, index of the rule that fired, or -1)."""

    def __init__(self, rules):
        self.rules = list(rules)
        self.memo = {}

    def op(self, a, b):
        key = (a, b)
        r = self.memo.get(key)
        if r is None:
            r = self._eval(a, b)
            self.memo[key] = r
        return r[0]

    def fired(self, a, b) -> int:
        self.op(a, b)
        return self.memo[(a, b)][1]

    def _eval(self, a, b):
        m = max(tsize(a), tsize(b))
        for k, rule in enumerate(self.rules):
            env = tmatch(rule.pa, a, {})
            if env is None or tmatch(rule.pb, b, env) is None:
                continue
            env = self._guard(rule.guard, 0, env, m)
            if env is not None:
                return tinst(rule.res, env), k
        return (a, b), -1

    def _guard(self, lits, i, env, m):
        if i == len(lits):
            return env
        g = lits[i]
        k = g[0]
        if k == "eq":
            e2 = tmatch(g[2], tinst(g[1], env), dict(env))
            return None if e2 is None else self._guard(lits, i + 1, e2, m)
        if k == "ne":
            return None if tinst(g[1], env) == tinst(g[2], env) else self._guard(lits, i + 1, env, m)
        if k == "atom":
            return self._guard(lits, i + 1, env, m) if isinstance(tinst(g[1], env), str) else None
        if k == "pair":
            return None if isinstance(tinst(g[1], env), str) else self._guard(lits, i + 1, env, m)
        u, v = tinst(g[1], env), tinst(g[2], env)
        legal = max(tsize(u), tsize(v)) < m
        if k == "ncall":
            if not legal or self.op(u, v) == tinst(g[3], env):
                return None
            return self._guard(lits, i + 1, env, m)
        cands = [self.op(u, v)] if legal else []
        if k == "S" and (u, v) not in cands:
            cands.append((u, v))
        for c in cands:
            e2 = tmatch(g[3], c, dict(env))
            if e2 is not None:
                r = self._guard(lits, i + 1, e2, m)
                if r is not None:
                    return r
        return None


def eval_term(model: Model, t, env, trace=None):
    """Evaluate a terms5 term (variable = int, product = 2-tuple) under env: variable -> tree."""
    if isinstance(t, int):
        return env[t]
    a = eval_term(model, t[0], env, trace)
    b = eval_term(model, t[1], env, trace)
    r = model.op(a, b)
    if trace is not None:
        trace.append((t, a, b, r, model.memo[(a, b)][1]))
    return r


# ---------------------------------------------------------------- bounded check and obstruction
@lru_cache(maxsize=None)
def trees_exact(k: int, atoms=("a", "b")) -> tuple:
    """All trees with exactly k pairings over the atoms."""
    if k == 0:
        return tuple(atoms)
    out = []
    for i in range(k):
        for l in trees_exact(i, atoms):
            for r in trees_exact(k - 1 - i, atoms):
                out.append((l, r))
    return tuple(out)


def n_trees(n: int, atoms=("a", "b")) -> int:
    return sum(len(trees_exact(k, atoms)) for k in range(n + 1))


def _compositions(total, parts, cap):
    if parts == 1:
        if total <= cap:
            yield (total,)
        return
    for k in range(min(total, cap) + 1):
        for rest in _compositions(total - k, parts - 1, cap):
            yield (k,) + rest


def adversarial_pool(rules, atoms=("a", "b"), max_nodes=31, cap=48):
    """Trees built from the rule patterns: ground instances (variables -> atoms), then every pattern with one
    variable replaced by such an instance (patterns nested into themselves and into each other)."""
    pats = []
    for r in rules:
        cand = [r.pa, r.pb, (r.pa, r.pb), r.res]
        for g in r.guard:
            cand += list(g[1:])
            if g[0] in ("call", "ncall", "S"):
                cand.append((g[1], g[2]))
        for p in cand:
            if p not in pats:
                pats.append(p)
    level0 = set()
    for p in pats:
        vs = sorted(tvars(p))
        fills = [{v: atoms[0] for v in vs}, {v: atoms[-1] for v in vs},
                 {v: atoms[i % len(atoms)] for i, v in enumerate(vs)},
                 {v: atoms[(i + 1) % len(atoms)] for i, v in enumerate(vs)}]
        for f in fills:
            t = tinst(p, f)
            if tsize(t) <= max_nodes:
                level0.add(t)
    seeds = sorted(level0, key=lambda t: (tsize(t), show_tree(t)))[:16]
    level1 = set()
    for p in pats:
        vs = sorted(tvars(p))
        for v in vs:
            for s in seeds:
                for fill in atoms:
                    env = {w: fill for w in vs}
                    env[v] = s
                    t = tinst(p, env)
                    if tsize(t) <= max_nodes:
                        level1.add(t)
    pool = sorted((level0 | level1) - set(atoms), key=lambda t: (tsize(t), show_tree(t)))[:cap]
    return list(atoms) + pool


def obstruction_text(law, model: Model, env, max_lines: int = 12) -> str:
    """Short text for a prompt: the failing assignment and the evaluation trace of the right-hand side."""
    x, t = law
    trace = []
    val = eval_term(model, t, env, trace)
    vs = sorted(variables(t) | {x})
    head = (f"FAIL {show_law(law)} at " + ", ".join(f"{NAMES[v]}={show_tree(env[v])}" for v in vs)
            + f": right side = {show_tree(val)}, but {NAMES[x]} = {show_tree(env[x])}")
    lines, seen = [head], set()
    for node, a, b, r, k in trace:
        if (node, a, b) in seen:
            continue
        seen.add((node, a, b))
        why = "free pair" if k < 0 else f"rule {k + 1}"
        lines.append(f"  {show_term(node)}: op({show_tree(a)},{show_tree(b)}) = {show_tree(r)} [{why}]")
    if len(lines) > max_lines:
        lines = lines[:max_lines - 1] + [f"  ... ({len(lines) - max_lines + 1} more steps)"]
    return "\n".join(lines)


def bounded_check(law, rules, n=None, atoms=("a", "b"), budget=20000, adversarial=True, adv_cap=4000, seed=0):
    """Exact check of the law x = T on a finite set of assignments.  Returns a dict:
    ok, n (pairings bound used), tested, adv_pool, adv_tested, phase and obstruction (when ok is False), env.
    A pass is the bounded fact 'holds for all trees with <= n pairings over 2 atoms (+ the adversarial tuples)'."""
    x, t = law
    if not isinstance(x, int) or isinstance(t, int):
        raise TMError("law must have the shape x = T")
    model = rules if isinstance(rules, Model) else Model(rules)
    vs = sorted(variables(t) | {x})
    nv = len(vs)
    if n is None:
        n = 1
        for cand in (4, 3, 2):
            if n_trees(cand, atoms) ** nv <= budget:
                n = cand
                break
    out = {"ok": True, "n": n, "atoms": len(atoms), "tested": 0, "adv_pool": 0, "adv_tested": 0}
    by = [trees_exact(k, atoms) for k in range(n + 1)]
    for total in range(0, n * nv + 1):                      # nondecreasing total size: first failure is smallest
        for comp in _compositions(total, nv, n):
            for assign in itertools.product(*[by[k] for k in comp]):
                env = dict(zip(vs, assign))
                out["tested"] += 1
                if eval_term(model, t, env) != env[x]:
                    out.update(ok=False, phase="exhaustive", env={NAMES[v]: show_tree(env[v]) for v in vs},
                               pairings=total, obstruction=obstruction_text(law, model, env))
                    return out
    if adversarial and model.rules:
        pool = adversarial_pool(model.rules, atoms)
        out["adv_pool"] = len(pool)
        if len(pool) ** nv <= adv_cap:
            tuples = itertools.product(pool, repeat=nv)
        else:
            rng = random.Random(seed)
            tuples = (tuple(rng.choice(pool) for _ in range(nv)) for _ in range(adv_cap))
        best = None
        for assign in tuples:
            env = dict(zip(vs, assign))
            out["adv_tested"] += 1
            if eval_term(model, t, env) != env[x]:
                sz = sum(tsize(a) for a in assign)
                if best is None or sz < best[0]:
                    best = (sz, env)
        if best is not None:
            env = best[1]
            out.update(ok=False, phase="adversarial", env={NAMES[v]: show_tree(env[v]) for v in vs},
                       pairings=sum((tsize(a) - 1) // 2 for a in env.values()),
                       obstruction=obstruction_text(law, model, env))
    return out


def check(law_text: str, program_text: str, **kw):
    """Text in, verdict out (for a proposer loop).  Parse errors are returned, not raised."""
    try:
        law = parse_law(law_text)
        rules = parse_program(program_text)
    except ValueError as e:
        return {"ok": False, "phase": "parse", "obstruction": f"PARSE ERROR: {e}"}
    return bounded_check(law, rules, **kw)


# ---------------------------------------------------------------- bridge: clause programs -> TM rules
LAWNAMES = "xyzwuv"


def from_clauses(clauses, nv: int):
    """Translate protected.phase6 clauses (prem [(p, q, h)], head (pL, pR, pO)) into TM rules, one rule per clause,
    premise S(p, q, h) -> literal 'op(p,q) ~ h'.  Exact when every premise is FORWARD: the variables of p and q are
    bound by the head inputs or by the h of an earlier premise (premises are reordered for that) and the recursive
    calls are legal by the measure.  Raises NotTranslatable for premises with existential inputs (an inverse query
    'exists z with op(y, z) = B', which TM does not have) and for outputs that no input determines."""
    def nm(v):
        return LAWNAMES[v] if v < nv else f"h{v - nv + 1}"

    def conv(u):
        return nm(u) if isinstance(u, int) else (conv(u[0]), conv(u[1]))
    rules = []
    for c in clauses:
        pa, pb, res = conv(c.head[0]), conv(c.head[1]), conv(c.head[2])
        bound = tvars(pa) | tvars(pb)
        todo = [(conv(p), conv(q), conv(h)) for p, q, h in c.prem]
        guard = []
        while todo:
            for j, (p, q, h) in enumerate(todo):
                if (tvars(p) | tvars(q)) <= bound:
                    guard.append(("S", p, q, h))
                    bound |= tvars(h)
                    del todo[j]
                    break
            else:
                raise NotTranslatable("premise with existential inputs: S(%s,%s,%s)" % tuple(map(show_tree, todo[0])))
        if not tvars(res) <= bound:
            raise NotTranslatable("output not determined by the inputs")
        rules.append(Rule(pa, pb, guard, res))
    return rules


def _subpatterns(t, acc=None, top=True):
    acc = set() if acc is None else acc
    if not top:
        acc.add(t)
    if not isinstance(t, (str, int)):
        _subpatterns(t[0], acc, False)
        _subpatterns(t[1], acc, False)
    return acc


def measure_safe(clauses) -> bool:
    """Sufficient condition (review addition 2026-11-16) for from_clauses to be EXACT: every premise input of every
    clause is a PROPER sub-pattern of the clause's head inputs.  Then each recursive call of the translated rule has
    a strictly smaller measure, so the TM semantics (illegal call = literal false) and the clause semantics (least
    fixed point) agree.  When it fails, the translation may still agree (cross-check concretely), but it is not
    guaranteed to."""
    for c in clauses:
        sub = _subpatterns(c.head[0]) | _subpatterns(c.head[1])          # proper sub-patterns of each head input
        for p, q, _h in c.prem:
            if p not in sub or q not in sub:
                return False
    return True


def clause_mutants(clauses, rng, k: int = 4):
    """Small edits of the first clause (as clause objects, so that both checkers can run on them)."""
    from protected.phase6.clause6 import Clause, tvars as cvars
    from protected.phase5.rewrite5 import subst
    c = clauses[0]
    pL, pR, pO = c.head
    hv = sorted(cvars(pL) | cvars(pR))
    out = []
    alts = [v for v in hv if v != pO]
    if alts:
        out.append(("out", [Clause(c.prem, (pL, pR, rng.choice(alts)))] + list(clauses[1:])))
    if pL != pR:
        out.append(("swap", [Clause(c.prem, (pR, pL, pO))] + list(clauses[1:])))
    if c.prem:
        j = rng.randrange(len(c.prem))
        out.append(("drop", [Clause(c.prem[:j] + c.prem[j + 1:], c.head)] + list(clauses[1:])))
    if len(hv) >= 2:
        v, w = rng.sample(hv, 2)
        out.append(("merge", [Clause(c.prem, (subst(pL, {v: w}), subst(pR, {v: w}), pO))] + list(clauses[1:])))
    return out[:k]


# ---------------------------------------------------------------- bridge: TM rules -> Lean 4 (core only)
LEAN_PRELUDE = """inductive T where
  | atom : Nat → T
  | pair : T → T → T
deriving DecidableEq

namespace T
def size : T → Nat
  | atom _ => 1
  | pair l r => size l + size r + 1
def isAtom : T → Bool
  | atom _ => true
  | pair _ _ => false
def str : T → String
  | atom 0 => "a"
  | atom 1 => "b"
  | atom n => "c" ++ toString n
  | pair l r => "<" ++ str l ++ "," ++ str r ++ ">"
end T
"""

LEAN_TABLE = """
def gen : Nat → List T
  | 0 => [T.atom 0, T.atom 1]
  | n+1 => let s := gen n; s ++ (s.flatMap fun l => s.map fun r => T.pair l r)

#eval (gen 2).flatMap fun a => (gen 2).map fun b => a.str ++ " " ++ b.str ++ " " ++ (NAME a b).str
"""


class _LeanGen:
    def __init__(self, name):
        self.name, self.fresh = name, 0

    def nm(self, v):
        return "v_" + re.sub(r"[^A-Za-z0-9_]", "_", v)

    def term(self, t):
        return self.nm(t) if isinstance(t, str) else f"(T.pair {self.term(t[0])} {self.term(t[1])})"

    def match(self, expr, pat, bound, body_fn):
        bound = set(bound)
        if isinstance(pat, str):
            if pat in bound:
                return f"(if {expr} == {self.nm(pat)} then {body_fn(bound)} else none)"
            bound.add(pat)
            return f"(let {self.nm(pat)} := {expr}; {body_fn(bound)})"
        conds = []

        def lin(p):
            if isinstance(p, str):
                if p in bound:
                    self.fresh += 1
                    conds.append(f"f_{self.fresh} == {self.nm(p)}")
                    return f"f_{self.fresh}"
                bound.add(p)
                return self.nm(p)
            return f"(T.pair {lin(p[0])} {lin(p[1])})"
        lp = lin(pat)
        body = body_fn(bound)
        if conds:
            body = f"(if {' && '.join(conds)} then {body} else none)"
        return f"(match {expr} with | {lp} => {body} | _ => none)"

    def rule(self, r: Rule):
        return self.match("a", r.pa, set(),
                          lambda bd: self.match("b", r.pb, bd, lambda bd2: self.guard(r, 0, bd2)))

    def guard(self, r, i, bound):
        if i == len(r.guard):
            return f"some {self.term(r.res)}"
        g = r.guard[i]
        k = g[0]

        def rest(bd):
            return self.guard(r, i + 1, bd)
        if k == "eq":
            return self.match(self.term(g[1]), g[2], bound, rest)
        if k == "ne":
            return f"(if {self.term(g[1])} == {self.term(g[2])} then none else {rest(bound)})"
        if k == "atom":
            return f"(if T.isAtom {self.term(g[1])} then {rest(bound)} else none)"
        if k == "pair":
            return f"(if T.isAtom {self.term(g[1])} then none else {rest(bound)})"
        u, v = self.term(g[1]), self.term(g[2])
        legal = f"max (T.size {u}) (T.size {v}) < m"
        call = f"({self.name}F n {u} {v})"
        if k == "ncall":
            return f"(if {legal} then (if {call} == {self.term(g[3])} then none else {rest(bound)}) else none)"
        alt1 = f"(if {legal} then {self.match(call, g[3], bound, rest)} else none)"
        if k == "call":
            return alt1
        alt2 = self.match(f"(T.pair {u} {v})", g[3], bound, rest)
        return f"(({alt1} : Option T) <|> ({alt2} : Option T))"


def to_lean(rules, name: str = "op", with_table: bool = False) -> str:
    """Lean 4 source (core only): the tree type, `<name>F` by structural recursion on fuel, and `<name>`.
    The fuel is the measure m(a, b), and every legal call has a smaller measure, so the fuel never runs out:
    `<name>` is exactly the Python semantics.  with_table adds an #eval of the operation on all pairs of `gen 2`
    (42 trees), which the caller compares with the Python evaluator."""
    g = _LeanGen(name)
    alts = [f"({g.rule(r)} : Option T)" for r in rules]
    chain = " <|>\n      ".join(alts) if alts else "(none : Option T)"
    src = LEAN_PRELUDE + f"""
-- {show_program(rules)}
def {name}F : Nat → T → T → T
  | 0, a, b => T.pair a b
  | n+1, a, b =>
    let m := max (T.size a) (T.size b)
    ({chain}).getD (T.pair a b)

def {name} (a b : T) : T := {name}F (max (T.size a) (T.size b)) a b
"""
    if with_table:
        src += LEAN_TABLE.replace("NAME", name)
    return src


def parse_tree(s: str):
    toks = _tokens(s)
    t, = [_P(toks).term()]
    return t


def lean_table_check(rules, lean_stdout: str):
    """Compare the #eval table printed by Lean with the Python evaluator.  Returns (n_rows, n_mismatch, first)."""
    model = Model(rules)
    n = bad = 0
    first = None
    for row in re.findall(r'"([^"]*)"', lean_stdout):
        a, b, r = (parse_tree(x) for x in row.split(" "))
        n += 1
        if model.op(a, b) != r:
            bad += 1
            first = first or row
    return n, bad, first


# ---------------------------------------------------------------- cross-check against the clause checker
def _xrow(args):
    i, row, clause_branches, budget = args
    from protected.phase6.clausedsl6 import parse_program as cparse, show_program as cshow
    from protected.phase6.clause6 import check_law
    t0 = time.time()
    rec = {"i": i, "law": row["law"], "orientation": row.get("orientation", "law"), "program": row["program"]}
    law = parse_law(row["law"])
    # measured 2026-11-13 (runs8/agents/treemodel/orientation_probe.json): a row's 'law' text is ALREADY the law its
    # program models; 'orientation' only records that it is the dual of the source law.  dual_control=True applies
    # the dual anyway and gives a set of (law, program) pairs that both checkers must reject.
    L = dual(law) if (row.get("dual_control") and rec["orientation"] == "dual") else law
    nv = 1 + max(variables(L[1]) | {L[0]})
    clauses = cparse(row["program"], nv)
    rec["n_clauses"] = len(clauses)
    try:
        rules = from_clauses(clauses, nv)
    except NotTranslatable as e:
        rec.update(status="untranslatable", why=str(e), seconds=round(time.time() - t0, 2))
        return rec
    rec["tm"] = show_program(rules)
    rec["measure_safe"] = measure_safe(clauses)
    res = bounded_check(L, rules, budget=budget)
    rec.update(status="translated", tm_ok=res["ok"], n=res["n"], tested=res["tested"], adv_tested=res["adv_tested"],
               obstruction=res.get("obstruction"))
    if clause_branches:
        ok, why = check_law(L, clauses, max_branches=clause_branches)
        rec.update(clause_ok=bool(ok), clause_why=why)
    rng = random.Random(1000 + i)
    muts = []
    for kind, mc in clause_mutants(clauses, rng):
        m = {"kind": kind, "program": cshow(mc, nv)}
        try:
            mr = from_clauses(mc, nv)
        except NotTranslatable as e:
            m.update(status="untranslatable", why=str(e))
            muts.append(m)
            continue
        r2 = bounded_check(L, mr, budget=budget)
        m.update(status="translated", tm=show_program(mr), tm_ok=r2["ok"], phase=r2.get("phase"),
                 obstruction=r2.get("obstruction"))
        if clause_branches:
            ok, why = check_law(L, mc, max_branches=min(clause_branches, 1500))
            m.update(clause_ok=bool(ok), clause_why=why)
        muts.append(m)
    rec["mutants"] = muts
    rec["seconds"] = round(time.time() - t0, 2)
    return rec


def crosscheck(rows_path, out_path, start=0, stop=None, seconds=95.0, workers=2, clause_branches=2000,
               budget=12000):
    """Review fix 2026-11-16: rows whose law is in an excluded class (p8.common.firewall_keys() or an ALPS
    NO_FINITE_MODEL / OPEN class, p8.finmodel.excluded_keys) are skipped before any work; only their count is kept."""
    import multiprocessing as mp
    from p8.finmodel import is_excluded
    rows = json.load(open(rows_path, encoding="utf-8"))
    stop = len(rows) if stop is None else min(stop, len(rows))
    keep = [i for i in range(start, stop) if not is_excluded(rows[i]["law"])]
    print(f"crosscheck: {stop - start - len(keep)} rows of {stop - start} skipped (excluded classes)")
    jobs = [(i, rows[i], clause_branches, budget) for i in keep]
    t0 = time.time()
    done = 0
    with mp.Pool(workers) as pool, open(out_path, "a", encoding="utf-8") as f:
        it = pool.imap_unordered(_xrow, jobs)
        while done < len(jobs):
            left = seconds - (time.time() - t0)
            if left <= 0:
                break
            try:
                rec = it.next(timeout=left)
            except mp.TimeoutError:
                break
            f.write(json.dumps(rec) + "\n")
            f.flush()
            done += 1
        pool.terminate()
    print(f"crosscheck: {done} of {len(jobs)} rows written to {out_path} in {time.time() - t0:.1f} s")
    return done


def summarize(jsonl_path, out_path=None):
    """Result table of a cross-check file (every number of the report comes from here)."""
    recs = {}
    for line in open(jsonl_path, encoding="utf-8"):
        if line.strip():
            r = json.loads(line)
            recs[r["i"]] = r
    recs = [recs[k] for k in sorted(recs)]
    s = {"rows": len(recs), "translated": 0, "untranslatable": 0, "tm_pass": 0, "tm_fail": 0,
         "clause_checked": 0, "clause_accept": 0, "clause_accept_and_tm_pass": 0, "clause_accept_but_tm_fail": [],
         "mutants": 0, "mut_untranslatable": 0, "mut_tm_fail": 0, "mut_tm_pass": 0,
         "mut_tm_fail_exhaustive": 0, "mut_tm_fail_adversarial": 0,
         "mut_tm_pass_clause_accept": 0, "mut_tm_pass_clause_reject": 0, "mut_tm_fail_but_clause_accept": [],
         "by_kind": {}, "n_used": {}, "seconds": round(sum(r.get("seconds", 0) for r in recs), 1)}
    for r in recs:
        if r["status"] != "translated":
            s["untranslatable"] += 1
            continue
        s["translated"] += 1
        s["measure_safe"] = s.get("measure_safe", 0) + bool(r.get("measure_safe"))
        s["tm_pass" if r["tm_ok"] else "tm_fail"] += 1
        s["n_used"][str(r["n"])] = s["n_used"].get(str(r["n"]), 0) + 1
        if "clause_ok" in r:
            s["clause_checked"] += 1
            if r["clause_ok"]:
                s["clause_accept"] += 1
                if r["tm_ok"]:
                    s["clause_accept_and_tm_pass"] += 1
                else:
                    s["clause_accept_but_tm_fail"].append(r["i"])
        for m in r.get("mutants", []):
            s["mutants"] += 1
            bk = s["by_kind"].setdefault(m["kind"], {"n": 0, "untranslatable": 0, "tm_fail": 0, "tm_pass": 0})
            bk["n"] += 1
            if m["status"] != "translated":
                s["mut_untranslatable"] += 1
                bk["untranslatable"] += 1
                continue
            if m["tm_ok"]:
                s["mut_tm_pass"] += 1
                bk["tm_pass"] += 1
                if "clause_ok" in m:
                    s["mut_tm_pass_clause_accept" if m["clause_ok"] else "mut_tm_pass_clause_reject"] += 1
            else:
                s["mut_tm_fail"] += 1
                bk["tm_fail"] += 1
                s["mut_tm_fail_" + m["phase"]] += 1
                if m.get("clause_ok"):
                    s["mut_tm_fail_but_clause_accept"].append([r["i"], m["kind"]])
    if out_path:
        json.dump(s, open(out_path, "w", encoding="utf-8"), indent=1)
    return s


def main(argv=None):
    import argparse
    ap = argparse.ArgumentParser(description="TM tree-model language: check, cross-check, Lean export")
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("law")
    c.add_argument("program")
    c.add_argument("--n", type=int, default=None)
    c.add_argument("--budget", type=int, default=20000)
    x = sub.add_parser("crosscheck")
    x.add_argument("--rows", default="D:/Claude/Project_LoRA/handoff/data/clause_rows.json")
    x.add_argument("--out", required=True)
    x.add_argument("--start", type=int, default=0)
    x.add_argument("--stop", type=int, default=None)
    x.add_argument("--seconds", type=float, default=95.0)
    x.add_argument("--clause-branches", type=int, default=2000)
    x.add_argument("--budget", type=int, default=12000)
    s = sub.add_parser("summary")
    s.add_argument("jsonl")
    s.add_argument("--out", default=None)
    le = sub.add_parser("lean")
    le.add_argument("program")
    le.add_argument("--out", required=True)
    le.add_argument("--table", action="store_true")
    a = ap.parse_args(argv)
    if a.cmd == "check":
        res = check(a.law, a.program, n=a.n, budget=a.budget)
        print(json.dumps({k: v for k, v in res.items() if k != "obstruction"}))
        if res.get("obstruction"):
            print(res["obstruction"])
    elif a.cmd == "crosscheck":
        crosscheck(a.rows, a.out, a.start, a.stop, a.seconds, 2, a.clause_branches, a.budget)
    elif a.cmd == "summary":
        print(json.dumps(summarize(a.jsonl, a.out), indent=1))
    elif a.cmd == "lean":
        open(a.out, "w", encoding="utf-8").write(to_lean(parse_program(a.program), with_table=a.table))
        print("wrote", a.out)


if __name__ == "__main__":
    main()
