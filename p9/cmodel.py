"""p9.cmodel: an independent bounded check of a clause model: its own parser and its own evaluator, written from the
definition, sharing no code with the lab's clause machinery (protected/phase6, p8.serendip10, p9.wcheck).

A program is a list of Horn clauses    S(p1,q1,h1) & ... & S(pk,qk,hk) => C(l, r, o)    over trees built from
generators and pairs <a,b>.  C is the least relation closed under the clauses, S(a,b,o) holds iff o = <a,b> or
C(a,b,o), and the magma is   a*b = o if C(a,b,o) (the program must give at most one such o), else <a,b>.

LIMIT (measured 2026-12-01): a premise S(p, q, h) whose p or q has a variable that the head does not bind is an
existential ("h is something times y").  This evaluator does not invert it and answers "undecided" for every
assignment: 25 of the 35 candidate programs.  On the other 10 it is exact.

The check is BOUNDED EVIDENCE, not a proof: the law is evaluated on every assignment from a pool of trees (all trees
with at most three leaves over two generators, plus instances of each clause's head pattern, so that exceptional
products occur INSIDE the arguments as well).  A single violation, or two different exceptional outputs for one
product, would contradict the lab's symbolic checkers.
  python -m p9.cmodel            the clause models listed in runs9/discovery/candidates.json
Human-written machinery (rule A1): Claude, lab agent, 2026-12-01.
"""
from __future__ import annotations

import itertools
import json
import random
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.setrecursionlimit(100000)


class Unknown(Exception):
    pass


# ----------------------------------------------------------------------------------------------------- parsing
def _term(s, pos):
    """pattern term at s[pos]: name | <term,term>.  Returns (term, next position); a name is a str, a pair a 2-tuple."""
    while s[pos].isspace():
        pos += 1
    if s[pos] == "<":
        a, pos = _term(s, pos + 1)
        while s[pos].isspace():
            pos += 1
        if s[pos] != ",":
            raise ValueError("expected , in a pair")
        b, pos = _term(s, pos + 1)
        while s[pos].isspace():
            pos += 1
        if s[pos] != ">":
            raise ValueError("expected >")
        return (a, b), pos + 1
    j = pos
    while j < len(s) and (s[j].isalnum() or s[j] == "_"):
        j += 1
    if j == pos:
        raise ValueError(f"expected a name at {s[pos:pos + 10]!r}")
    return s[pos:j], j


def _atom(s):
    """'S(a,b,c)' or 'C(a,b,c)' -> (letter, a, b, c)"""
    s = s.strip()
    if len(s) < 4 or s[0] not in "SC" or s[1] != "(" or s[-1] != ")":
        raise ValueError(f"bad atom {s[:30]!r}")
    args, pos = [], 2
    for k in range(3):
        t, pos = _term(s, pos)
        args.append(t)
        while pos < len(s) and s[pos].isspace():
            pos += 1
        if k < 2:
            if s[pos] != ",":
                raise ValueError("expected ,")
            pos += 1
    if s[pos:].strip() != ")":
        raise ValueError("trailing text in an atom")
    return (s[0],) + tuple(args)


def parse_program(text):
    """[(premises [(p, q, h)], (l, r, o))]"""
    clauses = []
    for part in text.replace("\n", ";").split(";"):
        part = part.strip()
        if not part:
            continue
        if "=>" in part:
            body, head = part.split("=>")
        else:
            body, head = "", part
        prem = []
        for a in body.split("&"):
            if a.strip():
                k, p, q, h = _atom(a)
                if k != "S":
                    raise ValueError("a premise must be an S atom")
                prem.append((p, q, h))
        k, l, r, o = _atom(head)
        if k != "C":
            raise ValueError("the head must be a C atom")
        clauses.append((prem, (l, r, o)))
    if not clauses:
        raise ValueError("empty program")
    return clauses


def parse_law(text):
    """'x = t' with * and parentheses -> (x name, term); a product is ('*', a, b)"""
    lhs, rhs = text.split("=")
    toks, i = [], 0
    while i < len(rhs):
        ch = rhs[i]
        if ch.isspace():
            i += 1
        elif ch in "()*":
            toks.append(ch)
            i += 1
        else:
            j = i
            while j < len(rhs) and (rhs[j].isalnum() or rhs[j] == "_"):
                j += 1
            if j == i:
                raise ValueError("bad law text")
            toks.append(rhs[i:j])
            i = j
    pos = [0]

    def atom():
        t = toks[pos[0]]
        pos[0] += 1
        if t == "(":
            e = expr()
            pos[0] += 1
            return e
        return t

    def expr():
        e = atom()
        while pos[0] < len(toks) and toks[pos[0]] == "*":
            pos[0] += 1
            e = ("*", e, atom())
        return e
    t = expr()
    if pos[0] != len(toks):
        raise ValueError("trailing text in the law")
    return lhs.strip(), t


# --------------------------------------------------------------------------------------------------- the model
class Model:
    """Trees: a generator is an int, a pair is a 2-tuple.  Pattern variables are str."""

    def __init__(self, text, max_depth=400):
        self.clauses = parse_program(text)
        self.memo = {}
        self.max_depth = max_depth
        self.nonfunctional = None

    def _match(self, pat, tree, env):
        if isinstance(pat, str):
            if pat in env:
                return env[pat] == tree
            env[pat] = tree
            return True
        return isinstance(tree, tuple) and self._match(pat[0], tree[0], env) and self._match(pat[1], tree[1], env)

    def _inst(self, pat, env):
        """The tree a pattern denotes under env, or None if a variable is unbound."""
        if isinstance(pat, str):
            return env.get(pat)
        a = self._inst(pat[0], env)
        if a is None:
            return None
        b = self._inst(pat[1], env)
        return None if b is None else (a, b)

    def cval(self, a, b, depth=0):
        """The exceptional output of a*b, or None.  Raises Unknown past the depth limit."""
        key = (a, b)
        if key in self.memo:
            return self.memo[key]
        if depth > self.max_depth:
            raise Unknown()
        outs = set()
        for prem, (l, r, o) in self.clauses:
            env = {}
            if not (self._match(l, a, env) and self._match(r, b, env)):
                continue
            self._solve(prem, 0, env, o, outs, depth)
        if len(outs) > 1:
            self.nonfunctional = (a, b, sorted(map(str, outs))[:3])
        val = min(outs, key=str) if outs else None
        self.memo[key] = val
        return val

    def _solve(self, prem, k, env, o, outs, depth):
        if k == len(prem):
            v = self._inst(o, env)
            if v is not None:
                outs.add(v)
            return
        p, q, h = prem[k]
        pa, qa = self._inst(p, env), self._inst(q, env)
        if pa is None or qa is None:
            raise Unknown()                              # a premise whose inputs nothing has bound yet
        cands = {(pa, qa)}
        c = self.cval(pa, qa, depth + 1)
        if c is not None:
            cands.add(c)
        for v in cands:                                  # S(pa, qa, v): the pair, or the exceptional output
            e2 = dict(env)
            if self._match(h, v, e2):
                self._solve(prem, k + 1, e2, o, outs, depth)

    def mul(self, a, b):
        c = self.cval(a, b)
        return (a, b) if c is None else c

    def ev(self, t, env):
        if isinstance(t, str):
            return env[t]
        return self.mul(self.ev(t[1], env), self.ev(t[2], env))


def pool_for(model, gens=2, extra=40, seed=0):
    base = list(range(gens))
    two = [(a, b) for a in base for b in base]
    three = [(a, b) for a in base for b in two] + [(a, b) for a in two for b in base]
    pool = base + two + three
    rng = random.Random(seed)
    small = base + two
    seen = set(pool)
    tries = 0
    while len(pool) < len(base) + len(two) + len(three) + extra and tries < 4000:
        tries += 1
        prem, (l, r, o) = rng.choice(model.clauses)
        env = {}
        names = set()

        def collect(p):
            if isinstance(p, str):
                names.add(p)
            else:
                collect(p[0])
                collect(p[1])
        for p in (l, r):
            collect(p)
        hs = {h for _, _, h in prem if isinstance(h, str)}
        for nme in sorted(names - hs):
            env[nme] = rng.choice(small)
        try:
            for p, q, h in prem:                         # premise results: the product of what is bound so far
                pa, qa = model._inst(p, env), model._inst(q, env)
                if pa is None or qa is None or not isinstance(h, str):
                    raise Unknown()
                env.setdefault(h, model.mul(pa, qa) if rng.random() < 0.7 else (pa, qa))
            for pat in (l, r):
                t = model._inst(pat, env)
                if t is not None and t not in seen and _leaves(t) <= 14:
                    seen.add(t)
                    pool.append(t)
        except Unknown:
            continue
    return pool


def _leaves(t):
    return 1 if isinstance(t, int) else _leaves(t[0]) + _leaves(t[1])


def check(program_text, law_text, max_assign=300_000, seed=0):
    """{'violations', 'tested', 'unknown', 'exceptional_root', 'exceptional_inner', 'nonfunctional', 'pool'}"""
    m = Model(program_text)
    x, t = parse_law(law_text)
    names = []

    def coll(u):
        if isinstance(u, str):
            if u not in names:
                names.append(u)
        else:
            coll(u[1])
            coll(u[2])
    coll(t)
    if x not in names:
        names.append(x)
    pool = pool_for(m, seed=seed)
    total = len(pool) ** len(names)
    rng = random.Random(seed)
    if total <= max_assign:
        assigns = itertools.product(pool, repeat=len(names))
    else:
        assigns = (tuple(rng.choice(pool) for _ in names) for _ in range(max_assign))
    res = {"violations": 0, "tested": 0, "unknown": 0, "first_violation": None, "pool": len(pool),
           "exhaustive_over_pool": total <= max_assign}
    for vals in assigns:
        env = dict(zip(names, vals))
        try:
            v = m.ev(t, env)
        except Unknown:
            res["unknown"] += 1
            continue
        res["tested"] += 1
        if v != env[x]:
            res["violations"] += 1
            if res["first_violation"] is None:
                res["first_violation"] = {k: str(u)[:60] for k, u in env.items()}
    res["exceptional_products_seen"] = sum(1 for v in m.memo.values() if v is not None)
    res["nonfunctional"] = m.nonfunctional
    return res


def main():
    cands = json.loads((LAB / "runs9/discovery/candidates.json").read_text())["candidates"]
    from protected.phase5.terms5 import dual, parse_law as pl, show_law          # only to print the mirrored law text
    t0 = time.time()
    out = []
    for c in cands:
        m = c["infinite_half"].get("clause_model")
        if not m:
            continue
        law = c["law"] if m["orientation"] == "law" else show_law(dual(pl(c["law"])))
        try:
            r = check(m["program"], law)
        except Exception as ex:                          # noqa: BLE001
            r = {"error": repr(ex)[:100]}
        out.append({"id": c["id"], "tier": c["tier"], **r})
        print(c["id"], "tier", c["tier"], {k: v for k, v in r.items() if k in ("violations", "tested", "unknown", "pool", "exhaustive_over_pool", "exceptional_products_seen", "nonfunctional", "error")})
    (LAB / "runs9/discovery/clause_models_bounded_check.json").write_text(json.dumps(out, indent=1))
    ok = [r for r in out if r.get("violations") == 0 and not r.get("nonfunctional") and r.get("tested", 0) > 0]
    print(f"clause models checked: {len(out)}; no violation, functional on everything evaluated: {len(ok)}; "
          f"with a violation: {[r['id'] for r in out if r.get('violations')]}; non-functional: "
          f"{[r['id'] for r in out if r.get('nonfunctional')]}; errors: {[r['id'] for r in out if 'error' in r]}; {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
