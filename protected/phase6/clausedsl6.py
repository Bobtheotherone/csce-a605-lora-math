"""Phase 6: text format for clause programs (the proposer's output language) and symbolic generators.

Program text:  CLAUSE ; CLAUSE ; ...      CLAUSE:  [S(t,t,t) & S(t,t,t) & ...] => C(t,t,t)
Terms: names (the law's variables x y z w u v, other names are clause-local variables) or <t,t> (free pair).
"""
from __future__ import annotations

import random
import re
from itertools import combinations

from protected.phase6.clause6 import Clause, check_law, mask_clause, internal_nodes, FAIL, tvars
from protected.phase5.terms5 import dual

LAWNAMES = "xyzwuv"
_TOK = re.compile(r"\s*(=>|[A-Za-z][A-Za-z0-9_']*|[(),<>;&])")


class ParseError(ValueError):
    pass


def _tokens(s):
    pos, out = 0, []
    s = s.strip()
    while pos < len(s):
        m = _TOK.match(s, pos)
        if not m:
            raise ParseError(f"bad char at {pos}")
        out.append(m.group(1))
        pos = m.end()
    return out


class _P:
    def __init__(self, toks, nv):
        self.t, self.i, self.nv = toks, 0, nv
        self.names = {LAWNAMES[k]: k for k in range(nv)}
        self.next = nv

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, tok=None):
        if self.i >= len(self.t):
            raise ParseError("unexpected end")
        x = self.t[self.i]
        if tok is not None and x != tok:
            raise ParseError(f"expected {tok}, got {x}")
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
        if not re.match(r"[A-Za-z]", name) or name in ("S", "C"):
            raise ParseError(f"bad term {name}")
        if name not in self.names:
            self.names[name] = self.next
            self.next += 1
        return self.names[name]

    def atom(self, kind):
        k = self.eat()
        if k != kind:
            raise ParseError(f"expected {kind}")
        self.eat("(")
        a = self.term()
        self.eat(",")
        b = self.term()
        self.eat(",")
        c = self.term()
        self.eat(")")
        return a, b, c

    def clause(self):
        prem = []
        if self.peek() == "S":
            prem.append(self.atom("S"))
            while self.peek() == "&":
                self.eat("&")
                prem.append(self.atom("S"))
            self.eat("=>")
        elif self.peek() == "=>":
            self.eat("=>")
        head = self.atom("C")
        return Clause(prem, head)

    def program(self):
        cs = [self.clause()]
        while self.peek() == ";":
            self.eat(";")
            if self.peek() is None:
                break
            cs.append(self.clause())
        if self.peek() is not None:
            raise ParseError("trailing tokens")
        return cs


def parse_program(text: str, nv: int):
    s = (text or "").strip().split("\n")[0].strip().rstrip(".")
    if not s or len(s) > 600:
        raise ParseError("empty or too long")
    return _P(_tokens(s), nv).program()


def show_program(clauses, nv: int) -> str:
    names = {}

    def nm(v):
        if v < nv:
            return LAWNAMES[v]
        if v not in names:
            names[v] = f"h{len(names) + 1}"
        return names[v]

    def t(u):
        return nm(u) if isinstance(u, int) else f"<{t(u[0])},{t(u[1])}>"
    out = []
    for c in clauses:
        prem = " & ".join(f"S({t(p)},{t(q)},{t(h)})" for p, q, h in c.prem)
        out.append((prem + " => " if prem else "=> ") + f"C({t(c.head[0])},{t(c.head[1])},{t(c.head[2])})")
    return " ; ".join(out)


def nvars(law):
    return 1 + max(tvars(law[1]) | {law[0]})


def x_ok(law):
    """The clause channel needs the shape x = T (T a product) with at most 6 variables (DSL names x..v)."""
    return isinstance(law[0], int) and not isinstance(law[1], int) and nvars(law) <= len(LAWNAMES)


# ---------------------------------------------------------------- symbolic generators
def masks(law):
    n = len(internal_nodes(law[1])) - 1
    for size in range(0, n + 1):
        for m in combinations(range(n), size):
            yield mask_clause(law, set(m))


def generalizations(law, limit=40):
    """Laws L' with L an instance of L': rename some occurrences of repeated variables (other than the isolated x
    on the left) to fresh variables.  Yields (L', substitution note)."""
    x, t = law
    leaves = []

    def walk(u, path):
        if isinstance(u, int):
            leaves.append((path, u))
        else:
            walk(u[0], path + (0,))
            walk(u[1], path + (1,))
    walk(t, ())
    counts = {}
    for _, v in leaves:
        counts[v] = counts.get(v, 0) + 1
    cand = [i for i, (_, v) in enumerate(leaves) if counts[v] > 1]
    nv = nvars(law)
    seen = 0
    for k in range(1, len(cand) + 1):
        for subset in combinations(cand, k):
            fresh = nv
            t2 = t
            for i in subset:
                path, _ = leaves[i]
                t2 = _replace(t2, path, fresh)
                fresh += 1
            yield (x, t2)
            seen += 1
            if seen >= limit:
                return


def _replace(t, path, u):
    if not path:
        return u
    return (_replace(t[0], path[1:], u), t[1]) if path[0] == 0 else (t[0], _replace(t[1], path[1:], u))


def patch_program(law, base, max_extra=2, with_premises=True, budget=None):
    """Greedy patching: while the program fails at the root of some branch, add a clause whose head is that branch's
    root inputs and whose output is the required x (premises = the branch's computed products, optionally).
    Returns (program, calls) on success, (None, calls) otherwise."""
    prog = list(base)
    calls = 0
    for _ in range(max_extra + 1):
        calls += 1
        ok, why = check_law(law, prog, max_branches=5000)
        if ok:
            return prog, calls
        if budget is not None and calls >= budget:
            return None, calls
        if not FAIL or "A" not in FAIL:
            return None, calls
        A, B, xv, facts = FAIL["A"], FAIL["B"], FAIL["x"], FAIL["facts"]
        if not isinstance(xv, int) or xv not in (tvars(A) | tvars(B)):
            return None, calls
        hv = tvars(A) | tvars(B)
        prem = [f for f in facts if (tvars(f[0]) | tvars(f[1]) | tvars(f[2])) & hv and f[2] != (f[0], f[1])] \
            if with_premises else []
        prog.append(Clause(prem, (A, B, xv)))
    return None, calls


def symbolic_candidates(law, rng=None, with_dual=True, gen_limit=20):
    """The symbolic arm's proposal stream for a law: masks of the law (and of its dual), then masks of
    generalizations.  Each item: (law_variant, program, note)."""
    variants = [(law, "law")]
    if with_dual:
        variants.append((dual(law), "dual"))
    for L, note in variants:
        for c in masks(L):
            yield L, [c], f"{note}:mask"
    for L, note in variants:
        for G in generalizations(L, gen_limit):
            for c in masks(G):
                yield G, [c], f"{note}:gen"
