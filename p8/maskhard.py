"""Mask-hardness certificates (swarm role C2, 2026-11-20).

QUESTION.  For a law x = t, does ANY single-mask clause program model it?  A mask program is the single-clause
construction of the Trace-Tree paper (arXiv 2609.05690) as formalised in the lab: clause6.mask_clause(law, mask) for a
subset `mask` of the non-root inner nodes of t in post-order; both orientations (the law as written, L, and its dual,
D).  A law is MASK-HARD when every one of the 2 * 2^n mask programs is refuted by a verified certificate:
  CE  a counterexample: an assignment sigma of finite trees to the law's variables under which t evaluates, in the
      mask model, to a tree different from sigma(x);
  NF  a non-functionality witness: inputs (a, b) and two derivations C(a, b, o1), C(a, b, o2) with o1 != o2, so the
      program defines no magma at all.
Every certificate is verified by TWO exact evaluators that share no code:
  E1  (this file, Part 1, standard library only): hash-consed ground trees, own parsers, own unifier, own resolution
      engine (section MATHEMATICS below), own derivation checker;
  E2  p8/clausever.Model (own unifier and SLD solver, depth bound 8).  An evaluation that either evaluator cannot
      decide (depth or budget cut, cyclic call) is NOT a counterexample.

MATHEMATICS (E1).  Program: clauses S(p1,q1,h1) & ... => C(L, R, X).  S(a,b,o) <=> o = <a,b> or C(a,b,o); C is the
least relation closed under the clauses; a.b = o if C(a,b,o), else <a,b>.  Deciding C(a, b, .) for ground a, b:
match the head against (a, b), then search the premises by resolution.  Steps: RAW (h := <p,q>), KAPPA (resolve
S(p,q,h) with a renamed clause), ORACLE (p, q ground: S(p,q,h) <=> h = <p,q> or h = p.q, with p.q computed
recursively and exactly), ISOLATED (h a variable occurring nowhere else: RAW only).  Rank of a true ground atom:
0 if raw, else the least height of a derivation of C(a,b,o).  Following any ground solution, every step strictly
decreases the multiset of ranks (raw removes a 0, kappa replaces r by premises of rank < r, oracle removes an atom).
LOOP CHECK: a node whose goal contains an instance of a strict ancestor's goal (injective on atoms) is pruned.  This
is weakly sound: let m(G) be the least rank-multiset over G's solutions; following a solution of least measure, m
strictly decreases along the path; if that path met a pruned node G' with rho(G_a) inside G', then
m(G_a) <= m(G') < m(G_a).  Hence: if the search ends with no success, no cut, no undecided sub-call and no cyclic
call, then C(a, b, .) is empty (NOFIRE is exact).  Success yields a computed answer; any grounding of its free
variables is a derivation (the clauses have no constants), which the derivation checker re-validates step by step.
FUNCTIONALITY.  If the output variable x occurs in the head inputs, C(a, b, o) forces o = the subtree of (a, b) at
that position: the program is functional.  Otherwise E1 enumerates outputs; two distinct ones give an NF witness.

Mirror symmetry (proved in the report, tested here): the D-orientation program with the mirrored mask is the mirror
image of the L-orientation program, so the verdicts coincide; certificates for D are still produced and verified
separately.

Commands (from lab/, PYTHONPATH = lab\\compat;lab):
  python -m p8.maskhard selftest                    evaluator agreement and soundness tests on development laws
  python -m p8.maskhard dev  --set NAME ...          development runs on non-target laws
  python -m p8.maskhard run  --set NAME --cpu-min M  capped, resumable target runs (settings frozen in settings.json)
  python -m p8.maskhard check [--dir D] [files]      re-validate every certificate with E1 and E2 from scratch
  python -m p8.maskhard table [--dir D]              summary tables from stored certificates
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import random
import re
import sys
import time
from collections import Counter
from pathlib import Path

sys.setrecursionlimit(200000)

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "C2"
VERSION = "maskhard-1"


# =====================================================================================================================
# Part 1.  E1: independent exact evaluator (standard library only; no lab imports)
# =====================================================================================================================
class Trees:
    """Hash-consed finite binary trees over named atoms.  Ids are ints >= 0."""
    __slots__ = ("kind", "name", "pid", "aid", "sz")

    def __init__(self):
        self.kind = []          # None for an atom, (l, r) for a pair
        self.name = []
        self.pid = {}
        self.aid = {}
        self.sz = []

    def atom(self, nm):
        g = self.aid.get(nm)
        if g is None:
            g = len(self.kind)
            self.kind.append(None)
            self.name.append(nm)
            self.sz.append(1)
            self.aid[nm] = g
        return g

    def pair(self, l, r):
        k = (l, r)
        g = self.pid.get(k)
        if g is None:
            g = len(self.kind)
            self.kind.append(k)
            self.name.append(None)
            self.sz.append(1 + self.sz[l] + self.sz[r])
            self.pid[k] = g
        return g

    def show(self, g):
        k = self.kind[g]
        if k is None:
            return self.name[g]
        return "<" + self.show(k[0]) + "," + self.show(k[1]) + ">"

    def parse(self, s):
        toks = re.findall(r"<|>|,|[^<>,\s]+", s)
        pos = [0]

        def rd():
            t = toks[pos[0]]
            pos[0] += 1
            if t == "<":
                a = rd()
                assert toks[pos[0]] == ","
                pos[0] += 1
                b = rd()
                assert toks[pos[0]] == ">"
                pos[0] += 1
                return self.pair(a, b)
            assert t not in (",", ">")
            return self.atom(t)
        g = rd()
        assert pos[0] == len(toks), f"trailing tokens in tree {s!r}"
        return g

    def mirror(self, g):
        k = self.kind[g]
        if k is None:
            return g
        return self.pair(self.mirror(k[1]), self.mirror(k[0]))

    def to_py(self, g):
        """nested tuples of atom-name strings (the format of p8.clausever)"""
        k = self.kind[g]
        if k is None:
            return self.name[g]
        return (self.to_py(k[0]), self.to_py(k[1]))


# ---- logic terms: variable = int >= 0; ground tree g = ~g (< 0); pair = 2-tuple of terms
def _walk(t, s):
    while type(t) is int and t >= 0:
        u = s.get(t)
        if u is None:
            return t
        t = u
    return t


def _occurs(v, t, s):
    t = _walk(t, s)
    if type(t) is tuple:
        return _occurs(v, t[0], s) or _occurs(v, t[1], s)
    return t == v


def _unify(a, b, s, K):
    """K = Trees.kind.  Returns an extended copy of s, or None.  Occurs check (finite trees only)."""
    s = dict(s)
    stack = [(a, b)]
    while stack:
        a, b = stack.pop()
        a = _walk(a, s)
        b = _walk(b, s)
        if a is b or (type(a) is int and type(b) is int and a == b):
            continue
        if type(a) is int and a >= 0:
            if _occurs(a, b, s):
                return None
            s[a] = b
            continue
        if type(b) is int and b >= 0:
            if _occurs(b, a, s):
                return None
            s[b] = a
            continue
        if type(a) is int:                      # ground a
            ka = K[~a]
            if type(b) is int:                  # ground b (different id)
                return None
            if ka is None:
                return None
            stack.append((~ka[0], b[0]))
            stack.append((~ka[1], b[1]))
            continue
        if type(b) is int:                      # ground b, a is a tuple
            kb = K[~b]
            if kb is None:
                return None
            stack.append((a[0], ~kb[0]))
            stack.append((a[1], ~kb[1]))
            continue
        stack.append((a[0], b[0]))
        stack.append((a[1], b[1]))
    return s


def _res(t, s, T):
    """Canonical resolved term: fully ground subterms become ground codes."""
    t = _walk(t, s)
    if type(t) is tuple:
        l = _res(t[0], s, T)
        r = _res(t[1], s, T)
        if type(l) is int and l < 0 and type(r) is int and r < 0:
            return ~T.pair(~l, ~r)
        return (l, r)
    return t


def _fvars(t, acc):
    if type(t) is tuple:
        _fvars(t[0], acc)
        _fvars(t[1], acc)
    elif t >= 0:
        acc.add(t)
    return acc


def _shift(t, k):
    if type(t) is tuple:
        return (_shift(t[0], k), _shift(t[1], k))
    return t + k


def _match(pt, tt, m, K):
    """one-way match of a resolved pattern pt (its variables bindable) against a resolved target tt (rigid)"""
    if type(pt) is int and pt >= 0:
        u = m.get(pt)
        if u is None:
            m2 = dict(m)
            m2[pt] = tt
            return m2
        return m if u == tt else None
    if type(pt) is int:                         # ground pattern
        return m if (type(tt) is int and tt == pt) else None
    if type(tt) is tuple:
        m1 = _match(pt[0], tt[0], m, K)
        return None if m1 is None else _match(pt[1], tt[1], m1, K)
    if type(tt) is int and tt < 0:
        k = K[~tt]
        if k is None:
            return None
        m1 = _match(pt[0], ~k[0], m, K)
        return None if m1 is None else _match(pt[1], ~k[1], m1, K)
    return None


def _embeds(A, G, K):
    """Is there rho with rho(A) a sub-multiset of G (A, G: tuples of resolved (p, q, h) triples)?"""
    if len(A) > len(G):
        return False
    used = [False] * len(G)
    n = len(A)

    def bt(i, m):
        if i == n:
            return True
        a = A[i]
        for j, g in enumerate(G):
            if used[j]:
                continue
            m1 = _match(a[0], g[0], m, K)
            if m1 is None:
                continue
            m1 = _match(a[1], g[1], m1, K)
            if m1 is None:
                continue
            m1 = _match(a[2], g[2], m1, K)
            if m1 is None:
                continue
            used[j] = True
            if bt(i + 1, m1):
                return True
            used[j] = False
        return False
    return bt(0, {})


# ---- E1 parsers (own)
_LTOK = re.compile(r"\s*([A-Za-z][A-Za-z0-9_]*|[()*=]|◇|⋄)")


def e1_parse_law(text):
    """'x = T' with T fully parenthesised (chains rejected).  Returns (xname, T) with T = name | (T, T)."""
    s = text.strip()
    toks, pos = [], 0
    while pos < len(s):
        m = _LTOK.match(s, pos)
        if not m:
            raise ValueError(f"bad character in law at {pos}")
        tok = m.group(1)
        toks.append("*" if tok in ("◇", "⋄") else tok)
        pos = m.end()
    i = [0]

    def peek():
        return toks[i[0]] if i[0] < len(toks) else None

    def eat(t=None):
        x = toks[i[0]]
        if t is not None and x != t:
            raise ValueError(f"expected {t}, got {x}")
        i[0] += 1
        return x

    def atom():
        if peek() == "(":
            eat("(")
            a = prod()
            eat(")")
            return a
        x = eat()
        if not re.match(r"[A-Za-z]", x):
            raise ValueError(f"bad token {x}")
        return x

    def prod():
        a = atom()
        if peek() == "*":
            eat("*")
            b = atom()
            if peek() == "*":
                raise ValueError("unparenthesised chain")
            return (a, b)
        return a
    lhs = atom()
    eat("=")
    rhs = prod()
    if peek() is not None:
        raise ValueError("trailing tokens")
    if not isinstance(lhs, str) or isinstance(rhs, str):
        raise ValueError("law must have the shape x = (product)")
    return lhs, rhs


_PTOK = re.compile(r"\s*(=>|[A-Za-z][A-Za-z0-9_]*|[(),<>;&])")


def e1_parse_program(text):
    """Clauses 'S(t,t,t) & ... => C(t,t,t) ; ...'.  Returns [(prem, head, nv, names)] with variables 0..nv-1."""
    s = text.strip()
    toks, pos = [], 0
    while pos < len(s):
        m = _PTOK.match(s, pos)
        if not m:
            raise ValueError(f"bad character in program at {pos}")
        toks.append(m.group(1))
        pos = m.end()
    i = [0]

    def peek():
        return toks[i[0]] if i[0] < len(toks) else None

    def eat(t=None):
        x = toks[i[0]]
        if t is not None and x != t:
            raise ValueError(f"expected {t}, got {x}")
        i[0] += 1
        return x
    out = []
    while True:
        names = {}

        def term():
            if peek() == "<":
                eat("<")
                a = term()
                eat(",")
                b = term()
                eat(">")
                return (a, b)
            n = eat()
            if not re.match(r"[A-Za-z]", n) or n in ("S", "C"):
                raise ValueError(f"bad term {n}")
            if n not in names:
                names[n] = len(names)
            return names[n]

        def atom(kind):
            eat(kind)
            eat("(")
            a = term()
            eat(",")
            b = term()
            eat(",")
            c = term()
            eat(")")
            return (a, b, c)
        prem = []
        if peek() == "S":
            prem.append(atom("S"))
            while peek() == "&":
                eat("&")
                prem.append(atom("S"))
            eat("=>")
        elif peek() == "=>":
            eat("=>")
        head = atom("C")
        out.append((tuple(prem), head, len(names), dict(names)))
        if peek() == ";":
            eat(";")
            if peek() is None:
                break
            continue
        if peek() is None:
            break
        raise ValueError("trailing tokens in program")
    return out


def e1_mask_program(law_text, bits):
    """Own construction of the mask program text from the law and the mask bits (post-order over the non-root inner
    nodes; '1' = active), in the clause DSL with the naming convention of clausedsl6.show_program."""
    x, t = e1_parse_law(law_text)
    nodes = []

    def post(u, path):
        if isinstance(u, str):
            return
        post(u[0], path + "0")
        post(u[1], path + "1")
        nodes.append(path)
    post(t, "")
    nonroot = nodes[:-1]
    if len(bits) != len(nonroot):
        raise ValueError("mask length mismatch")
    active = {p for p, b in zip(nonroot, bits) if b == "1"}
    prem = []
    hc = [0]

    def r(u, path):
        if isinstance(u, str):
            return u
        a = r(u[0], path + "0")
        b = r(u[1], path + "1")
        if path in active:
            hc[0] += 1
            h = f"h{hc[0]}"
            prem.append(f"S({a},{b},{h})")
            return h
        return f"<{a},{b}>"
    L = r(t[0], "0")
    R = r(t[1], "1")
    return (" & ".join(prem) + " => " if prem else "=> ") + f"C({L},{R},{x})"


class _Cut(Exception):
    pass


class _NFound(Exception):
    def __init__(self, a, b, o1, o2):
        super().__init__("non-functional")
        self.w = (a, b, o1, o2)


class E1:
    """Exact evaluator of a clause program on ground trees.  product(a, b) returns ('FIRE', o), ('NO',) or
    ('UNDEC', why); a non-functional pair raises _NFound.  FIRE results carry checkable derivations."""

    def __init__(self, program_text, T, budget=60000, kmax=10):
        self.T = T
        self.K = T.kind
        self.clauses = []
        for prem, head, nv, names in e1_parse_program(program_text):
            hv = _fvars(head[0], set()) | _fvars(head[1], set())
            det = _fvars(head[2], set()) <= hv
            self.clauses.append({"prem": prem, "head": head, "nv": nv, "det": det, "names": names})
        self.memo = {}
        self.deriv = {}
        self.order = {}
        self.onstack = set()
        self.vc = 0
        self.ac = 0
        self.budget = budget
        self.kmax = kmax
        self.work = 0
        self._inc = False
        self._hitk = False
        self.stats = Counter()
        self.default = T.atom("_")
        self.neqmark = T.atom("#neq")      # marks the constraint atom (output != v) in loop-check snapshots

    # -------------------------------------------------------------- search
    def _ground(self, t, s):
        r = _res(t, s, self.T)
        if type(r) is int and r < 0:
            return ~r
        return self._fill(r)

    def _fill(self, r):
        if type(r) is tuple:
            return self.T.pair(self._fill(r[0]), self._fill(r[1]))
        if r < 0:
            return ~r
        return self.default

    KSCHED = (1, 2, 4, 7, 10)

    def product(self, a, b):
        key = (a, b)
        r = self.memo.get(key)
        if r is not None:
            return r
        if key in self.onstack:
            self.stats["cycle"] += 1
            return ("UNDEC", "cycle")
        self.onstack.add(key)
        saved = (self._inc, self._hitk)
        try:
            res = self._product(a, b)
        finally:
            self.onstack.discard(key)
            self._inc, self._hitk = saved
        if res[0] in ("FIRE", "NO"):
            self.memo[key] = res
        return res

    def _solve1(self, goals, s, X, neq):
        """First solution by iterative deepening on the number of clause expansions per path.  Returns (s, just),
        None (the search tree is exhausted: no solution, exact) or 'UNDEC'.  X: the output term when it must be
        protected (non-deterministic clause); neq: a ground tree the output must differ from (or None)."""
        root_snap = self._snap(goals, s, X, neq)
        for klim in self.KSCHED:
            if klim > self.kmax:
                break
            self._inc = False
            self._hitk = False
            for sol in self._search(goals, s, 0, (root_snap,), (), X, neq, klim):
                return sol
            if not self._hitk:
                return "UNDEC" if self._inc else None
        return "UNDEC"

    def _product(self, a, b):
        outs = {}
        undecided = None
        for ci, cl in enumerate(self.clauses):
            base = self.vc
            self.vc += cl["nv"]
            L, R, X = (_shift(u, base) for u in cl["head"])
            s = _unify((L, R), (~a, ~b), {}, self.K)
            if s is None:
                continue
            goals = tuple((self._newaid(), _shift(p, base), _shift(q, base), _shift(h, base))
                          for p, q, h in cl["prem"])
            aids = tuple(g[0] for g in goals)
            sol = self._solve1(goals, s, None if cl["det"] else X, None)
            if sol == "UNDEC":
                undecided = "incomplete"
                continue
            if sol is None:
                continue
            s2, just = sol
            xo = _res(X, s2, self.T)
            if not (type(xo) is int and xo < 0):                     # free output: every grounding is an output
                raise _NFound(a, b, self._fill(xo), self._fill2(xo, self.T.atom("_2")))
            o = ~xo
            if not cl["det"]:                                         # is the output unique?
                sol2 = self._solve1(goals, s, X, o)
                if sol2 == "UNDEC":
                    undecided = "output uniqueness undecided"
                    continue
                if sol2 is not None:
                    xo3 = _res(X, sol2[0], self.T)
                    if type(xo3) is int and xo3 < 0:
                        o3 = ~xo3
                    else:
                        alt = self.T.atom("_2") if o != self.T.atom("_2") else self.T.atom("_3")
                        o3 = self._fill2(xo3, alt)
                        if o3 == o:
                            o3 = self._fill2(xo3, self.T.atom("_4"))
                    raise _NFound(a, b, o, o3)
            if o not in outs:
                outs[o] = (ci, base, aids, dict(just), s2)
            if len(outs) > 1:
                o1, o2 = list(outs)[:2]
                raise _NFound(a, b, o1, o2)
        if undecided:
            self._inc = True        # the caller's answer depends on an undecided sub-question
            return ("UNDEC", undecided)
        if outs:
            o = next(iter(outs))
            ci, base, aids, jm, s2 = outs[o]
            self.deriv[(a, b)] = self._build(ci, base, aids, jm, s2)
            self.order[(a, b)] = len(self.order)
            return ("FIRE", o)
        return ("NO",)

    def _fill2(self, r, alt):
        if type(r) is tuple:
            return self.T.pair(self._fill2(r[0], alt), self._fill2(r[1], alt))
        if r < 0:
            return ~r
        return alt

    def _newaid(self):
        self.ac += 1
        return self.ac

    def _snap(self, goals, s, X=None, neq=None):
        T = self.T
        sn = tuple((_res(p, s, T), _res(q, s, T), _res(h, s, T)) for (_, p, q, h) in goals)
        if neq is not None:
            sn = sn + ((_res(X, s, T), ~self.neqmark, ~neq),)
        return sn

    def _search(self, goals, s, kd, anc, just, X, neq, klim):
        self.work += 1
        if self.work > self.budget:
            raise _Cut("budget")
        T, K = self.T, self.K
        if neq is not None:
            xr = _res(X, s, T)
            if xr == ~neq:
                return                                                # the constraint x != neq is violated
        if not goals:
            yield s, just
            return
        # resolve every atom once; 1. ORACLE: an atom with ground inputs
        res = []
        for i, (aid, p, q, h) in enumerate(goals):
            pr = _res(p, s, T)
            qr = _res(q, s, T)
            if type(pr) is int and pr < 0 and type(qr) is int and qr < 0:
                rest = goals[:i] + goals[i + 1:]
                pg, qg = ~pr, ~qr
                s1 = _unify(h, ~T.pair(pg, qg), s, K)
                if s1 is not None:
                    yield from self._search(rest, s1, kd, anc, just + ((aid, "raw"),), X, neq, klim)
                r = self.product(pg, qg)
                if r[0] == "FIRE":
                    s1 = _unify(h, ~r[1], s, K)
                    if s1 is not None:
                        yield from self._search(rest, s1, kd, anc, just + ((aid, ("fact", pg, qg)),), X, neq, klim)
                elif r[0] == "UNDEC":
                    self._inc = True
                return
            res.append((pr, qr, _res(h, s, T)))
        # 2. ISOLATED: h an unbound variable occurring nowhere else (nor in the protected output) -> RAW only
        protect = _fvars(_res(X, s, T), set()) if X is not None else ()
        occ = Counter()
        fv = []
        for pr, qr, hr in res:
            f = _fvars(pr, set())
            _fvars(qr, f)
            fv.append(f)
            for v in f | _fvars(hr, set()):
                occ[v] += 1
        for i, (pr, qr, hr) in enumerate(res):
            if type(hr) is int and hr >= 0 and occ[hr] == 1 and hr not in protect and hr not in fv[i]:
                aid, p, q, h = goals[i]
                s1 = _unify(h, (p, q), s, K)
                if s1 is None:          # cannot happen (fresh variable)
                    return
                yield from self._search(goals[:i] + goals[i + 1:], s1, kd, anc, just + ((aid, "raw"),), X, neq, klim)
                return
        # 3. choose the most constrained atom: ground output first, then fewest free input variables
        best, bk = 0, None
        for i, (pr, qr, hr) in enumerate(res):
            k = (0 if (type(hr) is int and hr < 0) else 1, len(fv[i]))
            if bk is None or k < bk:
                best, bk = i, k
        aid, p, q, h = goals[best]
        rest = goals[:best] + goals[best + 1:]
        s1 = _unify(h, (p, q), s, K)                                   # RAW
        if s1 is not None:
            yield from self._search(rest, s1, kd, anc, just + ((aid, "raw"),), X, neq, klim)
        if kd >= klim:
            self._hitk = True
            self.stats["klim"] += 1
            return
        snap = tuple(res)
        if neq is not None:
            snap = snap + ((_res(X, s, T), ~self.neqmark, ~neq),)
        anc2 = anc + (snap,)
        for ci, cl in enumerate(self.clauses):                         # KAPPA
            base = self.vc
            self.vc += cl["nv"]
            L, R, XX = (_shift(u, base) for u in cl["head"])
            s1 = _unify((p, (q, h)), (L, (R, XX)), s, K)
            if s1 is None:
                continue
            new = tuple((self._newaid(), _shift(pp, base), _shift(qq, base), _shift(hh, base))
                        for pp, qq, hh in cl["prem"])
            g2 = rest + new
            snap2 = self._snap(g2, s1, X, neq)
            self.work += len(anc2)
            if any(_embeds(a_, snap2, K) for a_ in anc2):
                self.stats["pruned"] += 1
                continue
            yield from self._search(g2, s1, kd + 1, anc2,
                                    just + ((aid, ("inst", ci, base, tuple(n[0] for n in new))),), X, neq, klim)

    def _build(self, ci, base, aids, jm, s):
        cl = self.clauses[ci]
        inst = tuple(self._ground(base + v, s) for v in range(cl["nv"]))
        prem = []
        for aid in aids:
            j = jm[aid]
            if j == "raw":
                prem.append("raw")
            elif j[0] == "fact":
                prem.append(("fact", j[1], j[2]))
            else:
                prem.append(self._build(j[1], j[2], j[3], jm, s))
        return (ci, inst, tuple(prem))

    # -------------------------------------------------------------- derivation checker
    def _inst(self, t, inst):
        if type(t) is tuple:
            return self.T.pair(self._inst(t[0], inst), self._inst(t[1], inst))
        return inst[t]

    def check_derivation(self, a, b, o, d=None, seen=None, bound=None):
        """Syntactic re-validation of the derivation of C(a, b, o), including every memoised fact it uses (which must
        have been completed strictly earlier: well-founded)."""
        seen = set() if seen is None else seen
        if d is None:
            d = self.deriv[(a, b)]
            bound = self.order[(a, b)]
        ci, inst, prem = d
        cl = self.clauses[ci]
        if len(inst) != cl["nv"]:
            return False
        if tuple(self._inst(u, inst) for u in cl["head"]) != (a, b, o):
            return False
        for (pp, qq, hh), j in zip(cl["prem"], prem):
            P, Q, H = self._inst(pp, inst), self._inst(qq, inst), self._inst(hh, inst)
            if j == "raw":
                if H != self.T.pair(P, Q):
                    return False
            elif j[0] == "fact":
                if (j[1], j[2]) != (P, Q):
                    return False
                r = self.memo.get((P, Q))
                if r is None or r[0] != "FIRE" or r[1] != H:
                    return False
                if self.order[(P, Q)] >= bound:
                    return False
                if (P, Q) not in seen:
                    seen.add((P, Q))
                    if not self.check_derivation(P, Q, H, self.deriv[(P, Q)], seen, self.order[(P, Q)]):
                        return False
            else:
                if not self.check_derivation(P, Q, H, j, seen, bound):
                    return False
        return len(prem) == len(cl["prem"])

    # -------------------------------------------------------------- law evaluation
    def eval_law(self, law, env, budget=None):
        """law = (xname, T) from e1_parse_law; env: name -> tree id.  Returns a dict with verdict HOLDS / FAILS /
        NF / UNDEC, the value and the per-node trace (inputs, value, fired)."""
        self.work = 0
        if budget is not None:
            self.budget = budget
        x, t = law
        nodes = []
        T = self.T

        class _U(Exception):
            pass

        def ev(u):
            if isinstance(u, str):
                return env[u]
            A = ev(u[0])
            B = ev(u[1])
            r = self.product(A, B)
            if r[0] == "FIRE":
                v, f = r[1], True
            elif r[0] == "NO":
                v, f = T.pair(A, B), False
            else:
                raise _U(r[1])
            nodes.append((A, B, v, f))
            return v
        try:
            v = ev(t)
        except _U as e:
            return {"verdict": "UNDEC", "why": str(e)}
        except _Cut:
            return {"verdict": "UNDEC", "why": "budget"}
        except RecursionError:
            return {"verdict": "UNDEC", "why": "recursion"}
        except _NFound as e:
            return {"verdict": "NF", "witness": e.w}
        return {"verdict": "HOLDS" if v == env[x] else "FAILS", "value": v, "nodes": nodes}

    def derivable(self, a, b, o, budget=60000):
        """Is C(a, b, o) derivable (o fixed)?  Used to verify NF witnesses.  Returns True / False / None (undecided)."""
        self.work = 0
        self.budget = budget
        saved = (self._inc, self._hitk)
        undec = False
        try:
            for ci, cl in enumerate(self.clauses):
                base = self.vc
                self.vc += cl["nv"]
                L, R, X = (_shift(u, base) for u in cl["head"])
                s = _unify((L, (R, X)), (~a, (~b, ~o)), {}, self.K)
                if s is None:
                    continue
                goals = tuple((self._newaid(), _shift(p, base), _shift(q, base), _shift(h, base))
                              for p, q, h in cl["prem"])
                sol = self._solve1(goals, s, None, None)
                if sol == "UNDEC":
                    undec = True
                    continue
                if sol is None:
                    continue
                s2, just = sol
                self.nf_deriv = self._build(ci, base, tuple(g[0] for g in goals), dict(just), s2)
                return True
            return None if undec else False
        except (_Cut, RecursionError, _NFound):
            return None
        finally:
            self._inc, self._hitk = saved


# =====================================================================================================================
# Part 1b.  E3: tabled evaluator (standard library only; shares no code with E1, clausever or clause6)
# =====================================================================================================================
# Terms: ("a", name) atom, ("p", l, r) pair, ("v", k) variable.  A call C(p, q, h) is tabled up to variable renaming;
# its table holds every answer (an instance of the call, up to renaming) derivable in one clause step from the
# answers in the tables of its sub-calls.  Rounds repeat until no table and no answer is added: this is the least
# fixpoint restricted to the generated calls, so (when no limit is hit) the answers of a call represent exactly its
# derivable instances.  A self-similar chain of calls is a single table, which is how E3 closes loops.
def _e3_tree(s):
    toks = re.findall(r"<|>|,|[^<>,\s]+", s)
    k = [0]

    def rd():
        t = toks[k[0]]
        k[0] += 1
        if t == "<":
            l = rd()
            k[0] += 1          # ,
            r = rd()
            k[0] += 1          # >
            return ("p", l, r)
        return ("a", t)
    return rd()


def _e3_show(t):
    if t[0] == "a":
        return t[1]
    if t[0] == "p":
        return "<" + _e3_show(t[1]) + "," + _e3_show(t[2]) + ">"
    return "?" + str(t[1])


def _e3_program(text):
    clauses = []
    for part in [c for c in text.split(";") if c.strip()]:
        lhs, rhs = part.split("=>") if "=>" in part else ("", part)
        names = {}

        def term(s, i):
            if s[i] == "<":
                l, i = term(s, i + 1)
                assert s[i] == ","
                r, i = term(s, i + 1)
                assert s[i] == ">"
                return ("p", l, r), i + 1
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] == "_"):
                j += 1
            nm = s[i:j]
            if nm not in names:
                names[nm] = len(names)
            return ("v", names[nm]), j

        def atoms(s, kind):
            s = s.replace(" ", "")
            out = []
            i = 0
            while i < len(s):
                assert s[i] == kind and s[i + 1] == "("
                a, i = term(s, i + 2)
                b, i = term(s, i + 1)
                c, i = term(s, i + 1)
                assert s[i] == ")"
                out.append((a, b, c))
                i += 1
                if i < len(s):
                    assert s[i] == "&"
                    i += 1
            return out
        prem = atoms(lhs, "S") if lhs.strip() else []
        head = atoms(rhs, "C")
        assert len(head) == 1
        clauses.append((prem, head[0], len(names)))
    return clauses


class _E3Limit(Exception):
    pass


class E3:
    def __init__(self, program_text, max_tables=300, max_answers=400, max_steps=200000):
        self.clauses = _e3_program(program_text)
        self.max_tables = max_tables
        self.max_answers = max_answers
        self.max_steps = max_steps
        self.memo = {}

    # ---- substitution machinery (own)
    def _w(self, t, s):
        while t[0] == "v" and t[1] in s:
            t = s[t[1]]
        return t

    def _occ(self, k, t, s):
        t = self._w(t, s)
        if t[0] == "v":
            return t[1] == k
        if t[0] == "p":
            return self._occ(k, t[1], s) or self._occ(k, t[2], s)
        return False

    def _u(self, a, b, s):
        self.steps += 1
        if self.steps > self.max_steps:
            raise _E3Limit("steps")
        a, b = self._w(a, s), self._w(b, s)
        if a == b:
            return s
        if a[0] == "v":
            if self._occ(a[1], b, s):
                return None
            s2 = dict(s)
            s2[a[1]] = b
            return s2
        if b[0] == "v":
            return self._u(b, a, s)
        if a[0] != b[0]:
            return None
        if a[0] == "a":
            return None          # different atoms (equal ones returned above)
        s = self._u(a[1], b[1], s)
        return None if s is None else self._u(a[2], b[2], s)

    def _full(self, t, s):
        t = self._w(t, s)
        if t[0] == "p":
            return ("p", self._full(t[1], s), self._full(t[2], s))
        return t

    def _canon(self, terms):
        m = {}

        def c(t):
            if t[0] == "v":
                if t[1] not in m:
                    m[t[1]] = len(m)
                return ("v", m[t[1]])
            if t[0] == "p":
                return ("p", c(t[1]), c(t[2]))
            return t
        return tuple(c(t) for t in terms)

    def _ren(self, t, off):
        if t[0] == "v":
            return ("v", t[1] + off)
        if t[0] == "p":
            return ("p", self._ren(t[1], off), self._ren(t[2], off))
        return t

    def _fresh(self, n):
        o = self.vc
        self.vc += n + 1
        return o

    # ---- tabled evaluation of one ground pair
    def product(self, a, b):
        """a, b: E3 ground terms.  Returns ('FIRE', o) | ('NO',) | ('UNDEC', why) | ('NF', o1, o2)."""
        key = (a, b)
        if key in self.memo:
            return self.memo[key]
        self.steps = 0
        self.vc = 1
        top = self._canon((a, b, ("v", 0)))
        tables = {top: set()}
        order = [top]
        try:
            while True:
                changed = False
                i = 0
                while i < len(order):
                    call = order[i]
                    i += 1
                    for ans in list(self._eval(call, tables, order)):
                        if ans not in tables[call]:
                            tables[call].add(ans)
                            changed = True
                            if len(tables[call]) > self.max_answers:
                                raise _E3Limit("answers")
                    if len(order) > self.max_tables:
                        raise _E3Limit("tables")
                if not changed:
                    break
        except _E3Limit as e:
            return ("UNDEC", f"e3 limit: {e}")
        except RecursionError:
            return ("UNDEC", "e3 recursion")
        outs = {ans[2] for ans in tables[top]}
        if not outs:
            r = ("NO",)
        else:
            nonground = sorted((o for o in outs if _e3_maxv(o) >= 0), key=_e3_show)
            if nonground:                     # every grounding of a non-ground answer is an output
                r = ("NF", _e3_show(_e3_ground(nonground[0], "_e1")), _e3_show(_e3_ground(nonground[0], "_e2")))
            elif len(outs) > 1:
                ss = sorted(_e3_show(o) for o in outs)
                r = ("NF", ss[0], ss[1])
            else:
                r = ("FIRE", next(iter(outs)))
        self.memo[key] = r
        return r

    def _eval(self, call, tables, order):
        """answers of `call` obtainable in one clause step from the current tables (creating sub-call tables)"""
        cv = 1 + max([_e3_maxv(t) for t in call] + [0])
        for prem, head, nv in self.clauses:
            off = cv + 1
            hd = tuple(self._ren(t, off) for t in head)
            s = {}
            for x, y in zip(hd, call):
                s = self._u(x, y, s)
                if s is None:
                    break
            if s is None:
                continue
            pr = [tuple(self._ren(t, off) for t in a) for a in prem]
            self.vc = off + nv + 1
            yield from self._prem(pr, 0, s, call, tables, order)

    def _prem(self, pr, i, s, call, tables, order):
        if i == len(pr):
            yield self._canon(tuple(self._full(t, s) for t in call))
            return
        p, q, h = pr[i]
        s1 = self._u(h, ("p", p, q), s)                               # raw
        if s1 is not None:
            yield from self._prem(pr, i + 1, s1, call, tables, order)
        sub = self._canon(tuple(self._full(t, s) for t in (p, q, h)))  # produced by the clause: a tabled sub-call
        if sub not in tables:
            tables[sub] = set()
            order.append(sub)
        for ans in list(tables[sub]):
            off = self.vc
            self.vc += 1 + max([_e3_maxv(t) for t in ans] + [0]) + 1
            s1 = s
            for x, y in zip((p, q, h), (self._ren(t, off) for t in ans)):
                s1 = self._u(x, y, s1)
                if s1 is None:
                    break
            if s1 is not None:
                yield from self._prem(pr, i + 1, s1, call, tables, order)

    def eval_law(self, law_text, env_str):
        """law 'x = T' (own minimal parse), env: name -> tree string.  Returns verdict and node trace (strings)."""
        x, t = _e3_law(law_text)
        env = {k: _e3_tree(v) for k, v in env_str.items()}
        nodes = []

        def ev(u):
            if isinstance(u, str):
                return env[u]
            A, B = ev(u[0]), ev(u[1])
            r = self.product(A, B)
            if r[0] == "FIRE":
                v, f = r[1], True
            elif r[0] == "NO":
                v, f = ("p", A, B), False
            elif r[0] == "NF":
                raise _E3Stop(("NF", _e3_show(A), _e3_show(B), r[1], r[2]))
            else:
                raise _E3Stop(("UNDEC", r[1]))
            nodes.append((_e3_show(A), _e3_show(B), _e3_show(v), f))
            return v
        try:
            v = ev(t)
        except _E3Stop as e:
            return {"verdict": e.args[0][0], "why": e.args[0][1:], "nodes": nodes}
        return {"verdict": "HOLDS" if v == env[x] else "FAILS", "value": _e3_show(v), "nodes": nodes}


class _E3Stop(Exception):
    pass


def _e3_maxv(t):
    if t[0] == "v":
        return t[1]
    if t[0] == "p":
        return max(_e3_maxv(t[1]), _e3_maxv(t[2]))
    return -1


def _e3_ground(t, stem):
    if t[0] == "v":
        return ("a", f"{stem}{t[1]}")
    if t[0] == "p":
        return ("p", _e3_ground(t[1], stem), _e3_ground(t[2], stem))
    return t


def _e3_law(text):
    s = text.replace(" ", "").replace("◇", "*").replace("⋄", "*")
    lhs, rhs = s.split("=")

    def term(i):
        if rhs[i] == "(":
            a, i = term(i + 1)
            assert rhs[i] == "*"
            b, i = term(i + 1)
            assert rhs[i] == ")"
            return (a, b), i + 1
        j = i
        while j < len(rhs) and rhs[j].isalnum():
            j += 1
        return rhs[i:j], j
    a, i = term(0)
    if i < len(rhs):
        assert rhs[i] == "*"
        b, i = term(i + 1)
        a = (a, b)
    assert i == len(rhs)
    return lhs, a


# =====================================================================================================================
# Part 2.  E2 wrapper (p8.clausever) and the reference mask construction (protected.phase6)
# =====================================================================================================================
def e2_eval(law_text, prog_text, env_py, max_depth=8):
    """Evaluate the law under env (law variable name -> clausever tree) with p8.clausever.  Returns a dict with
    verdict HOLDS / FAILS / UNDEC / NF?, the value, and the model's memo (for node-by-node comparison)."""
    from p8 import clausever as CV
    lhs, rhs = CV.parse_law(law_text)
    M = CV.Model(CV.parse_program(prog_text), max_depth=max_depth)
    inner = []
    try:
        v = M.ev(rhs, env_py, inner)
    except CV.Unknown as e:
        return {"verdict": "UNDEC", "why": str(e)[:160]}
    except ValueError as e:
        return {"verdict": "NF?", "why": str(e)[:160]}
    except RecursionError:
        return {"verdict": "UNDEC", "why": "recursion"}
    if M.cycles:
        return {"verdict": "UNDEC", "why": f"{M.cycles} cyclic calls"}
    return {"verdict": "HOLDS" if v == env_py[lhs[1]] else "FAILS", "value": v, "memo": M.memo}


def e2_derivable(prog_text, a, b, o, max_depth=8):
    """C(a, b, o) derivable with o fixed, by clausever's own unifier and SLD solver.  True / False / None."""
    from p8 import clausever as CV
    clauses = CV.parse_program(prog_text)
    M = CV.Model(clauses, max_depth=max_depth)
    cut = False
    try:
        for cl in clauses:
            prem, head = CV.rename(cl)
            s = CV.unify((head[0], (head[1], head[2])), (a, (b, o)), {})
            if s is None:
                continue
            st = {"cut": False}
            r = M._solve([("S", p, q, h, 0) for p, q, h in prem], s, st)
            cut |= st["cut"]
            if r is not None:
                return True
    except (CV.Unknown, RecursionError, ValueError):
        return None
    return None if (cut or M.cycles) else False


def ref_program(law, bits):
    """The reference mask program text: clausedsl6.show_program([clause6.mask_clause(law, mask)])."""
    from protected.phase6 import clause6, clausedsl6
    mask = {i for i, c in enumerate(bits) if c == "1"}
    return clausedsl6.show_program([clause6.mask_clause(law, mask)], clausedsl6.nvars(law))


def oriented(law_text, o):
    from protected.phase5.terms5 import parse_law, dual
    law = parse_law(law_text)
    return law if o == "L" else dual(law)


def law_text_of(law):
    from protected.phase5.terms5 import show_law
    return show_law(law)


def n_masknodes(law):
    from protected.phase6 import clause6
    return len(clause6.internal_nodes(law[1])) - 1


# =====================================================================================================================
# Part 3.  The finder: candidate assignments
# =====================================================================================================================
def _paths_post(t):
    """post-order list of (path, subterm) for the inner nodes of a name-term"""
    out = []

    def post(u, p):
        if isinstance(u, str):
            return
        post(u[0], p + "0")
        post(u[1], p + "1")
        out.append((p, u))
    post(t, "")
    return out


def _to_logic(u, vmap):
    if isinstance(u, str):
        return vmap[u]
    return (_to_logic(u[0], vmap), _to_logic(u[1], vmap))


def _replace_path(u, path, new):
    if not path:
        return new
    if path[0] == "0":
        return (_replace_path(u[0], path[1:], new), u[1])
    return (u[0], _replace_path(u[1], path[1:], new))


def _subterm(u, path):
    for c in path:
        u = u[0] if c == "0" else u[1]
    return u


class Finder:
    """Candidate counterexamples for the mask programs of one oriented law."""

    def __init__(self, law_text, T, settings):
        self.text = law_text
        self.T = T
        self.S = settings
        self.law = e1_parse_law(law_text)
        x, t = self.law
        names = []

        def coll(u):
            if isinstance(u, str):
                if u not in names:
                    names.append(u)
            else:
                coll(u[0])
                coll(u[1])
        coll(x)
        coll(t)
        self.names = names
        self.vmap = {n: i for i, n in enumerate(names)}
        self.nv = len(names)
        self.tl = _to_logic(t, self.vmap)
        self.xl = self.vmap[x]
        self.post = _paths_post(t)                 # includes the root (last)
        self.nonroot = [p for p, _ in self.post[:-1]]

    # ---- symbolic firing patterns: (L, R, X, constraints, nvars) over pattern variables 0..nvars-1
    def patterns(self, bits):
        nv = self.nv
        t = self.tl
        pats = [("free", t[0], t[1], self.xl, (), nv)]
        # level 2: one active node u takes a level-1 firing value of its own children
        for p, b in zip(self.nonroot, bits):
            if b != "1":
                continue
            u = _subterm(t, p)
            inner = _shift(t, nv)                 # renamed copy t'' (variables nv..2nv-1)
            xin = self.xl + nv
            tt = _replace_path(t, p, xin)
            cons = (((u[0], u[1]), (inner[0], inner[1])),)
            pats.append(("L2:" + p, tt[0], tt[1], self.xl, cons, 2 * nv))
        # the mask head with the active nodes' outputs left free
        names_h = {}
        hc = [2 * nv]

        def r(u, path):
            if type(u) is int:
                return u
            a = r(u[0], path + "0")
            bb = r(u[1], path + "1")
            if path in act:
                if path not in names_h:
                    names_h[path] = hc[0]
                    hc[0] += 1
                return names_h[path]
            return (a, bb)
        act = {p for p, b in zip(self.nonroot, bits) if b == "1"}
        if act:
            H0, H1 = r(t[0], "0"), r(t[1], "1")
            pats.append(("head", H0, H1, self.xl, (), hc[0]))
        return pats

    def narrow(self, bits, max_fires, cap):
        """Assignments (as logic substitutions on the law variables) obtained by making up to max_fires inner nodes
        fire through a firing pattern (unification), bottom-up through the term."""
        T, K = self.T, self.T.kind
        pats = self.patterns(bits)
        nodes = self.post
        out = []
        seen = set()
        fresh = [self.nv]

        def val(u, vals):
            if type(u) is int:
                return u
            return vals[id(u)]
        # map node term objects (logic) by path
        lnodes = []

        def postl(u, p):
            if type(u) is int:
                return
            postl(u[0], p + "0")
            postl(u[1], p + "1")
            lnodes.append((p, u))
        postl(self.tl, "")

        def dfs(i, s, vals, fires):
            if len(out) >= cap:
                return
            if i == len(lnodes) - 1:              # the root is evaluated exactly later
                if fires == max_fires:
                    key = tuple(_res(v, s, T) for v in range(self.nv))
                    if key not in seen:
                        seen.add(key)
                        out.append(key)
                return
            p, u = lnodes[i]
            A, B = val(u[0], vals), val(u[1], vals)
            v2 = dict(vals)
            v2[id(u)] = (A, B)
            dfs(i + 1, s, v2, fires)
            if fires >= max_fires:
                return
            for name, P0, P1, PX, cons, pn in pats:
                base = fresh[0]
                fresh[0] += pn
                s1 = _unify((A, B), (_shift(P0, base), _shift(P1, base)), s, K)
                for c0, c1 in cons:
                    if s1 is None:
                        break
                    s1 = _unify(_shift(c0, base), _shift(c1, base), s1, K)
                if s1 is None:
                    continue
                v2 = dict(vals)
                v2[id(u)] = _shift(PX, base)
                dfs(i + 1, s1, v2, fires + 1)
        dfs(0, {}, {}, 0)
        return out

    def head_visible(self, bits):
        """does an occurrence of x lie in the head (no active strict ancestor below the root)?"""
        act = {p for p, b in zip(self.nonroot, bits) if b == "1"}
        x, t = self.law
        for p in self._leaf_paths(t, ""):
            if _subterm(t, p) == x and not any(p[:i] in act for i in range(1, len(p))):
                return True
        return False

    def _leaf_paths(self, u, p):
        if isinstance(u, str):
            return [p]
        return self._leaf_paths(u[0], p + "0") + self._leaf_paths(u[1], p + "1")

    def nf_symbolic(self, bits, depth=1):
        """Non-functionality witnesses for a mask whose output x is not in the head, by unification.  Route 1: every
        premise raw (assignment th1).  Route 2 (assignment th2, equal to th1 on the head): every topmost active node u
        above an occurrence of x takes the C-route, C(u0[th2], u1[th2], H_u) with H_u = u[th1], through an inner
        instance rho_u whose own premises are raw (depth 1) or which itself takes the C-route at its topmost active
        nodes above x with raw innermost instances (depth 2); every other premise raw.  Yields (A, B, o1, o2) as
        logic terms (o1 = th1(x), o2 = th2(x), not identical)."""
        T, K = self.T, self.T.kind
        nv, t, xv = self.nv, self.tl, self.xl
        act = {p for p, b in zip(self.nonroot, bits) if b == "1"}
        top = [p for p in act if not any(p[:i] in act for i in range(1, len(p)))]
        x, tn = self.law
        xpaths = [p for p in self._leaf_paths(tn, "") if _subterm(tn, p) == x]
        topx = [p for p in top if any(q.startswith(p) for q in xpaths)]
        if not topx:
            return
        nxt = [3 * nv]

        def fresh_block():
            b = nxt[0]
            nxt[0] += nv
            return b

        def lift(u, base):
            return _shift(u, base)

        def c_route(s, u_path, th_base, H, level):
            """unify: C(u0[th], u1[th], H) through an inner instance rho whose premises are all raw"""
            u = _subterm(t, u_path)
            rb = fresh_block()
            s = _unify((lift(u[0], th_base), lift(u[1], th_base)), (lift(t[0], rb), lift(t[1], rb)), s, K)
            if s is None:
                return None
            return _unify(lift(xv, rb), H, s, K)
        b1, b2 = 0, nv
        s = {}
        # head-visible variables agree
        def hv_vars(u, p):
            if type(u) is int:
                return {u}
            if p in act:
                return set()
            return hv_vars(u[0], p + "0") | hv_vars(u[1], p + "1")
        hv = hv_vars(t[0], "0") | hv_vars(t[1], "1")
        for v in hv:
            s = _unify(v + b1, v + b2, s, K)
            if s is None:
                return
        # other topmost active nodes: raw in both routes -> same free value
        for p in top:
            if p in topx:
                continue
            u = _subterm(t, p)
            s = _unify(lift(u, b1), lift(u, b2), s, K)
            if s is None:
                return
        for p in topx:
            u = _subterm(t, p)
            H = lift(u, b1)                                    # route 1: raw value of u under th1
            s = c_route(s, p, b2, H, depth)
            if s is None:
                return
        o1 = _res(xv + b1, s, T)
        o2 = _res(xv + b2, s, T)
        if o1 == o2:
            return
        A = _res(lift(t[0], b1), s, T)
        B = _res(lift(t[1], b1), s, T)
        yield A, B, o1, o2

    def ground_terms(self, terms):
        """generic grounding of several logic terms together (distinct fresh atoms for distinct variables)"""
        T = self.T
        amap = {}

        def g(r):
            if type(r) is tuple:
                return T.pair(g(r[0]), g(r[1]))
            if r < 0:
                return ~r
            if r not in amap:
                k = len(amap)
                amap[r] = T.atom(f"n{k}")
            return amap[r]
        return [g(u) for u in terms]

    def ground(self, key):
        """generic grounding: free variables become distinct fresh atoms a, b, c, ... (first occurrence order)"""
        T = self.T
        amap = {}
        letters = "abcdefghijklmnopqrstuvwxyz"

        def g(r):
            if type(r) is tuple:
                return T.pair(g(r[0]), g(r[1]))
            if r < 0:
                return ~r
            if r not in amap:
                k = len(amap)
                amap[r] = T.atom(letters[k] if k < 26 else f"a{k}")
            return amap[r]
        return {n: g(key[i]) for i, n in enumerate(self.names)}

    def small(self, rng, cap):
        """small ground assignments: atoms {a, b, c} (all functions), then trees with one inner node over {a, b}"""
        T = self.T
        at = [T.atom(c) for c in "abc"]
        out = []
        for combo in itertools.product(at, repeat=self.nv):
            out.append(dict(zip(self.names, combo)))
        tr = [T.atom("a"), T.atom("b")]
        tr += [T.pair(p, q) for p in tr[:2] for q in tr[:2]]
        tr2 = tr + [T.pair(T.pair(tr[0], tr[1]), tr[0]), T.pair(tr[1], T.pair(tr[0], tr[0]))]
        allc = list(itertools.product(tr2, repeat=self.nv)) if len(tr2) ** self.nv <= 20000 else \
            [tuple(rng.choice(tr2) for _ in range(self.nv)) for _ in range(4000)]
        rng.shuffle(allc)
        for combo in allc[:cap]:
            out.append(dict(zip(self.names, combo)))
        return out


# =====================================================================================================================
# Part 4.  Certification of one oriented law, all masks
# =====================================================================================================================
DEFAULT_SETTINGS = {
    "e1_budget": 60000,          # resolution nodes per assignment
    "e1_kmax": 10,               # clause expansions on one resolution path
    "e1_secs": 10,               # wall-clock safety net for one E1 law evaluation
    "mask_secs": 45,             # wall-clock cap on the candidate search for one mask (x in the head)
    "nhv_budget": 4000,          # E1 budget per assignment when x is not in the head (non-deterministic clause)
    "nhv_secs": 8,               # wall-clock cap on the candidate search for such a mask
    "e2_max_depth": 8,           # clausever's default depth bound
    "e2_retry_depth": 14,        # one retry when clausever is undecided
    "e2_secs": 20,               # wall-clock limit for one clausever call
    "e3_tables": 300,            # E3 limits per product: call tables, answers per table, unification steps
    "e3_answers": 400,
    "e3_steps": 200000,
    "e3_secs": 20,               # wall-clock limit for one E3 law evaluation
    "e3_always": True,           # (kept for the record; E3 now always runs in verification)
    "e3_screen": True,           # when E1 is undecided on a candidate, screen it with E3
    "e3_screen_tables": 120,     # smaller E3 limits for screening (verification uses the full ones)
    "e3_screen_steps": 30000,
    "tierb_extra": 6,            # after a tier-B refutation, verify at most this many more E1 failures for tier A
    "narrow_fires": [1, 2, 3],   # firing sites per candidate, in this order
    "narrow_cap": 400,           # candidates per (mask, fires)
    "small_cap": 600,            # small ground candidates per mask (after the atom-only ones)
    "check_law_branches": 20000, # clause6.check_law branch limit for the WORKS label
    "check_law_secs": 60,        # CPU limit for one check_law call when it runs after the search
    "check_law_first": True,     # run check_law before the search; an accepted mask is WORKS
    "check_law_first_secs": 20,  # CPU limit for that first call
    "crosscheck_secs": 3,        # CPU seconds of counterexample search on a check_law-accepted mask (soundness)
    "seed": 20261120,
}


def env_show(T, env):
    return {k: T.show(v) for k, v in env.items()}


def verify_ce(T, law_text, prog_text, env, settings, e1=None):
    """Full verification of a counterexample with a FRESH E1, with E2 (clausever) and with E3 (tabled).
    Returns (tier, record).  Tier 'A' (the role's standard): clausever decides every node and agrees node by node
    with at least one of the lab's own evaluators (E1 or E3), which also decides every node.  Tier 'B': clausever
    undecided, E1 and E3 both decide every node and agree node by node.  None otherwise.  Any decided disagreement
    between evaluators is recorded under 'DISAGREE' and rejects the certificate."""
    law = e1_parse_law(law_text)
    ev = E1(prog_text, T, settings["e1_budget"], settings["e1_kmax"]) if e1 is None else e1
    done, r1 = with_timeout(settings["e1_secs"], ev.eval_law, law, env, settings["e1_budget"])
    if not done:
        r1 = {"verdict": "UNDEC", "why": "timeout"}
    rec = {"e1": r1["verdict"]}
    e1_ok = False
    if r1["verdict"] == "HOLDS":
        rec["e1_value"] = T.show(r1["value"])
    if r1["verdict"] == "FAILS":
        e1_ok = True
        for A, B, v, f in r1["nodes"]:
            if f and not ev.check_derivation(A, B, v):
                rec["e1_derivation"] = "INVALID"
                return None, rec
        rec["e1_value"] = T.show(r1["value"])
        rec["e1_nodes"] = [[T.show(A), T.show(B), T.show(v), f] for A, B, v, f in r1["nodes"]]
    # ---- E3: tabled evaluator
    e3 = E3(prog_text, settings["e3_tables"], settings["e3_answers"], settings["e3_steps"])
    done, r3 = with_timeout(settings["e3_secs"], e3.eval_law, law_text, {k: T.show(v) for k, v in env.items()})
    if not done:
        r3 = {"verdict": "UNDEC", "why": "timeout"}
    rec["e3"] = r3["verdict"]
    e3_ok = r3["verdict"] == "FAILS"
    if r3["verdict"] == "NF":
        rec["DISAGREE"] = "E3 finds non-functionality"
    if r1["verdict"] in ("HOLDS", "FAILS") and r3["verdict"] in ("HOLDS", "FAILS"):
        if r1["verdict"] != r3["verdict"] or rec.get("e1_value") != r3.get("value") or \
                (e1_ok and [list(n) for n in r3["nodes"]] != rec["e1_nodes"]):
            rec["DISAGREE"] = "E1 and E3 differ"
    if not (e1_ok or e3_ok) or "DISAGREE" in rec:
        return None, rec
    ref_value = rec["e1_value"] if e1_ok else r3["value"]
    ref_nodes = rec["e1_nodes"] if e1_ok else [list(n) for n in r3["nodes"]]
    rec["value"] = ref_value
    rec["nodes"] = ref_nodes
    # ---- E2: clausever
    env_py = {k: T.to_py(v) for k, v in env.items()}
    done, r2 = with_timeout(settings["e2_secs"], e2_eval, law_text, prog_text, env_py, settings["e2_max_depth"])
    if not done:
        r2 = {"verdict": "UNDEC", "why": "timeout"}
    if r2["verdict"] == "UNDEC" and settings.get("e2_retry_depth"):
        done, r2b = with_timeout(settings["e2_secs"], e2_eval, law_text, prog_text, env_py,
                                 settings["e2_retry_depth"])
        r2 = r2b if done else {"verdict": "UNDEC", "why": "timeout"}
        rec["e2_depth"] = settings["e2_retry_depth"]
    rec["e2"] = r2["verdict"]
    if r2["verdict"] == "UNDEC":
        rec["e2_why"] = r2.get("why", "")[:160]
    e2_ok = False
    if r2["verdict"] == "HOLDS" or (r2["verdict"] == "FAILS" and r2["value"] != _py_of_str(T, ref_value)):
        rec["DISAGREE"] = "E2 value differs"
    elif r2["verdict"] == "FAILS":
        memo = r2["memo"]
        e2_ok = True
        for A, B, v, f in ref_nodes:                                  # node by node
            k = (_py_of_str(T, A), _py_of_str(T, B))
            o = memo.get(k, "missing")
            if o == "missing" or (o is not None) != f or (f and o != _py_of_str(T, v)):
                rec["DISAGREE"] = f"E2 node {A} . {B}"
                e2_ok = False
                break
    elif r2["verdict"] == "NF?":
        rec["DISAGREE"] = "E2 finds non-functionality"
    if "DISAGREE" in rec:
        return None, rec
    rec["nodes_agree"] = len(ref_nodes)
    if e2_ok:
        return "A", rec
    if e1_ok and e3_ok:
        return "B", rec
    if e3_ok:
        return "C", rec        # single-evaluator evidence (E3 only): recorded, never counted as a refutation
    return None, rec


def _py_of_str(T, s):
    return T.to_py(T.parse(s))


def verify_nf(T, prog_text, w, settings):
    """Non-functionality witness (a, b, o1, o2), o1 != o2.  e1: E1 derives both outputs (each derivation re-checked
    syntactically); e2: clausever's own solver derives both; e3: E3's complete answer set at (a, b) has two outputs
    or a non-ground one.  Tier 'A': e2 and (e1 or e3).  Tier 'B': e1 and e3 while clausever does not confirm.
    A decided contradiction (clausever: not derivable; E3: functional at (a, b)) rejects the witness."""
    a, b, o1, o2 = w
    rec = {"outputs": [T.show(o1), T.show(o2)]}
    if o1 == o2:
        return None, rec
    e1_ok = e2_ok = True
    for o in (o1, o2):
        ev = E1(prog_text, T, settings["e1_budget"], settings["e1_kmax"])
        done, d = with_timeout(settings["e1_secs"], ev.derivable, a, b, o, settings["e1_budget"])
        if not done or d is not True:
            e1_ok = False
            rec["e1"] = f"not derived ({d if done else 'timeout'}): {T.show(o)}"
        else:
            dd = ev.nf_deriv                       # re-validate the derivation syntactically
            ev.deriv[(a, b)] = dd
            ev.order[(a, b)] = 10 ** 9
            saved = ev.memo.get((a, b))
            ev.memo[(a, b)] = ("FIRE", o)
            okd = ev.check_derivation(a, b, o)
            if saved is None:
                del ev.memo[(a, b)]
            if not okd:
                rec["e1_derivation"] = "INVALID"
                return None, rec
        done, r2 = with_timeout(settings["e2_secs"], e2_derivable, prog_text, T.to_py(a), T.to_py(b), T.to_py(o),
                                settings["e2_max_depth"])
        if not done:
            r2 = None
        if r2 is not True and settings.get("e2_retry_depth"):
            done, r2 = with_timeout(settings["e2_secs"], e2_derivable, prog_text, T.to_py(a), T.to_py(b),
                                    T.to_py(o), settings["e2_retry_depth"])
            if not done:
                r2 = None
        if r2 is False:
            rec["DISAGREE"] = f"clausever finds C({T.show(a)},{T.show(b)},{T.show(o)}) not derivable"
            return None, rec
        if r2 is not True:
            e2_ok = False
            rec["e2"] = f"not confirmed ({r2}): {T.show(o)}"
    if e1_ok:
        rec["e1"] = "both outputs derived"
    if e2_ok:
        rec["e2"] = "both outputs derived"
    e3 = E3(prog_text, settings["e3_tables"], settings["e3_answers"], settings["e3_steps"])
    done, r3 = with_timeout(settings["e3_secs"], e3.product, _e3_tree(T.show(a)), _e3_tree(T.show(b)))
    rec["e3"] = r3[0] if done else "UNDEC"
    if done and r3[0] in ("FIRE", "NO"):
        rec["DISAGREE"] = f"E3 finds a functional pair ({r3[0]})"
        return None, rec
    e3_ok = done and r3[0] == "NF"
    if e2_ok and (e1_ok or e3_ok):
        return "A", rec
    if e1_ok and e3_ok:
        return "B", rec
    return None, rec


class _Timeout(Exception):
    pass


def with_timeout(secs, fn, *args, **kw):
    """Run fn in this thread with a limit of `secs` seconds of PROCESS CPU time (so results do not depend on the load
    of the shared machine), with a wall-clock backstop of 8 * secs.  Enforced by an asynchronous exception raised from
    a polling thread (pure-Python code only).  Returns (True, value) or (False, None) on timeout."""
    import ctypes
    import threading
    tid = threading.get_ident()
    lock = threading.Lock()
    state = {"done": False, "fired": False}
    c0 = time.process_time()
    w0 = time.time()

    def watch():
        while True:
            time.sleep(0.05)
            with lock:
                if state["done"]:
                    return
                if time.process_time() - c0 > secs or time.time() - w0 > 8 * secs:
                    state["fired"] = True
                    ctypes.pythonapi.PyThreadState_SetAsyncExc(ctypes.c_ulong(tid), ctypes.py_object(_Timeout))
                    return
    th = threading.Thread(target=watch, daemon=True)
    th.start()
    out = (False, None)
    try:
        try:
            out = (True, fn(*args, **kw))
        finally:
            with lock:
                state["done"] = True
                if state["fired"]:                       # clear a pending, not yet raised, timeout
                    ctypes.pythonapi.PyThreadState_SetAsyncExc(ctypes.c_ulong(tid), None)
    except _Timeout:
        out = (False, None)
    if state["fired"]:
        out = (False, None)
    return out


def run_check_law(law_text, bits, branches, secs):
    """clause6.check_law on one mask program, in this process (one process per driver), with a wall-clock limit."""
    from protected.phase6 import clause6
    law = oriented(law_text, "L")
    mask = {i for i, c in enumerate(bits) if c == "1"}
    done, r = with_timeout(secs, clause6.check_law, law, [clause6.mask_clause(law, mask)], max_branches=branches)
    if not done:
        return None, "timeout"
    return bool(r[0]), str(r[1])[:120]


def mirror_bits(text_L, text_D, bits_L):
    """mask bits for the D orientation corresponding to bits_L (mirror image of the node set)"""
    xL, tL = e1_parse_law(text_L)
    xD, tD = e1_parse_law(text_D)
    pL = [p for p, _ in _paths_post(tL)][:-1]
    pD = [p for p, _ in _paths_post(tD)][:-1]
    flip = {p: "".join("1" if c == "0" else "0" for c in p) for p in pL}
    act = {flip[p] for p, b in zip(pL, bits_L) if b == "1"}
    return "".join("1" if p in act else "0" for p in pD)


def mirror_env(T, text_L, text_D, envL):
    """the assignment for the dual law corresponding to envL (variables matched by mirrored leaf positions)"""
    xL, tL = e1_parse_law(text_L)
    xD, tD = e1_parse_law(text_D)

    def leaves(u, p, acc):
        if isinstance(u, str):
            acc[p] = u
        else:
            leaves(u[0], p + "0", acc)
            leaves(u[1], p + "1", acc)
        return acc
    lL, lD = leaves(tL, "", {}), leaves(tD, "", {})
    env = {xD: T.mirror(envL[xL])}
    for p, n in lL.items():
        q = "".join("1" if c == "0" else "0" for c in p)
        nd = lD[q]
        val = T.mirror(envL[n])
        if nd in env and env[nd] != val:
            raise ValueError("inconsistent mirror map")
        env[nd] = val
    return env


def certify_orientation(T, law_text, settings, seeds=None, log=None, deadline=None, want_works=True, skip=None):
    """All masks of one oriented law.  seeds: {bits: [env, ...]} candidates to try first (e.g. mirrored).  skip:
    {bits: reason} masks not searched (mirror images of masks left unrefuted in the other orientation).  Returns
    {bits: record}."""
    S = settings
    F = Finder(law_text, T, S)
    n = len(F.nonroot)
    rng = random.Random(S["seed"])
    pool = []                      # certified counterexamples so far (tried first on every mask)
    out = {}
    order = sorted(("".join(b) for b in itertools.product("01", repeat=n)), key=lambda b: (b.count("1"), b))
    for bits in order:
        if deadline is not None and time.time() > deadline:
            out[bits] = {"status": "NOT_RUN", "why": "deadline"}
            continue
        t0 = time.time()
        c0 = time.process_time()
        prog = ref_program(oriented(law_text, "L"), bits)
        own = e1_mask_program(law_text, bits)
        rec = {"program": prog}
        if own != prog:
            rec.update(status="ERROR", why=f"construction mismatch: own {own}")
            out[bits] = rec
            continue
        hv = F.head_visible(bits)
        rec["head_visible"] = hv
        if skip and bits in skip:
            rec.update(status=skip[bits][0], why=skip[bits][1])
            out[bits] = rec
            if log:
                log(f"  [{bits}] hv={int(hv)} {rec['status']} (mirror of the other orientation)")
            continue
        accepted = None
        if want_works and S.get("check_law_first", True):
            t1 = time.time()
            okc, info = run_check_law(law_text, bits, S["check_law_branches"], S["check_law_first_secs"])
            rec["check_law"] = {"accepted": okc, "info": info, "secs": round(time.time() - t1, 2),
                                "branches": S["check_law_branches"], "limit_cpu_secs": S["check_law_first_secs"]}
            accepted = bool(okc)
        budget = S["e1_budget"] if hv else S["nhv_budget"]
        ev = E1(prog, T, budget, S["e1_kmax"])
        tried = 0
        undec = Counter()
        found = None
        fallback = None                # best tier-B refutation seen (used only if no tier-A one is found)
        post_fb = 0
        e3s = None                     # E3 screener for this mask (created when E1 is undecided)
        evidence = None                # E3-only counterexample (single evaluator; not a refutation)
        if not hv:
            for wit in F.nf_symbolic(bits):
                a, b, g1, g2 = F.ground_terms(list(wit))
                if g1 == g2:
                    continue
                tier, vr = verify_nf(T, prog, (a, b, g1, g2), S)
                fnd = {"status": "REFUTED", "kind": "NF", "tier": tier, "source": "nf-symbolic",
                       "witness": [T.show(a), T.show(b), T.show(g1), T.show(g2)], "verify": vr}
                if tier == "A":
                    found = fnd
                    break
                if tier == "B" and fallback is None:
                    fallback = fnd
                undec["nf-symbolic " + ("tier B" if tier == "B" else "unverified")] += 1
                if "DISAGREE" in vr:
                    undec["DISAGREE"] += 1
                    rec.setdefault("disagreements", []).append(vr["DISAGREE"])

        def cands():
            for e in (seeds or {}).get(bits, []):
                yield "mirror", e
            for e in pool:
                yield "pool", e
            for nf in S["narrow_fires"]:
                for key in F.narrow(bits, nf, S["narrow_cap"]):
                    yield f"narrow{nf}", F.ground(key)
            for e in F.small(rng, S["small_cap"]):
                yield "small", e
        seen = set()
        tcap = time.process_time() + (S["mask_secs"] if hv else S["nhv_secs"])     # CPU seconds
        if accepted:
            tcap = time.process_time() + S["crosscheck_secs"]     # accepted by check_law: short soundness cross-check
        for src, env in (cands() if not found else ()):
            if time.process_time() > tcap:
                undec["mask time cap"] += 1
                break
            k = tuple(sorted(env.items()))
            if k in seen:
                continue
            seen.add(k)
            tried += 1
            done, r = with_timeout(max(0.5, min(S["e1_secs"], tcap - time.process_time())), ev.eval_law, F.law, env,
                                   budget)
            if not done:
                r = {"verdict": "UNDEC", "why": "e1 timeout"}
            if r["verdict"] == "UNDEC" and S["e3_screen"]:            # E1 undecided: screen with E3
                if e3s is None:
                    e3s = E3(prog, S["e3_screen_tables"], S["e3_answers"], S["e3_screen_steps"])
                left = max(0.5, min(S["e3_secs"], tcap - time.process_time()))
                done3, r3 = with_timeout(left, e3s.eval_law, law_text, env_show(T, env))
                if done3 and r3["verdict"] == "FAILS":
                    undec["e1 undecided, e3 FAILS"] += 1
                    r = {"verdict": "FAILS"}
                elif done3 and r3["verdict"] == "NF":
                    A3, B3, o13, o23 = r3["why"]
                    r = {"verdict": "NF", "witness": (T.parse(A3), T.parse(B3), T.parse(o13), T.parse(o23))}
                elif done3 and r3["verdict"] == "HOLDS":
                    undec["e1 undecided, e3 HOLDS"] += 1
                    continue
            if r["verdict"] == "FAILS":
                if fallback is not None:
                    post_fb += 1
                    if post_fb > S["tierb_extra"]:
                        break              # a tier-B refutation stands; stop hunting for a tier-A one
                tier, vr = verify_ce(T, law_text, prog, env, S)
                fnd = {"status": "REFUTED", "kind": "CE", "tier": tier, "source": src, "env": env_show(T, env),
                       "value": vr.get("value"), "verify": {k2: v2 for k2, v2 in vr.items()
                                                            if k2 not in ("e1_nodes", "nodes")},
                       "trace": vr.get("nodes")}
                if tier == "A":
                    found = fnd
                    pool.append(env)
                    break
                if tier == "B":
                    undec["verify tier B"] += 1
                    if fallback is None:
                        fallback = fnd
                        pool.append(env)
                elif tier == "C":
                    undec["E3-only evidence"] += 1
                    if evidence is None:
                        evidence = dict(fnd, status="E3ONLY")
                else:
                    undec["verify: e2 " + str(vr.get("e2")) + " e3 " + str(vr.get("e3"))] += 1
                if "DISAGREE" in vr:
                    undec["DISAGREE"] += 1
                    rec.setdefault("disagreements", []).append(vr["DISAGREE"])
            elif r["verdict"] == "NF":
                tier, vr = verify_nf(T, prog, r["witness"], S)
                a, b, o1, o2 = r["witness"]
                fnd = {"status": "REFUTED", "kind": "NF", "tier": tier, "source": src,
                       "witness": [T.show(a), T.show(b), T.show(o1), T.show(o2)], "verify": vr}
                if tier == "A":
                    found = fnd
                    break
                if tier == "B" and fallback is None:
                    fallback = fnd
                undec["nf " + ("tier B" if tier == "B" else "unverified")] += 1
                if "DISAGREE" in vr:
                    undec["DISAGREE"] += 1
                    rec.setdefault("disagreements", []).append(vr["DISAGREE"])
            elif r["verdict"] == "UNDEC":
                undec["e1:" + r["why"]] += 1
        rec["tried"] = tried
        rec["secs"] = round(time.time() - t0, 3)
        rec["cpu"] = round(time.process_time() - c0, 3)
        if not found and fallback is not None:
            found = fallback
        if found:
            rec.update(found)
            if undec:
                rec["undecided"] = dict(undec)
            if accepted:                   # check_law accepted a program that the evaluators refute
                rec["status"] = "CONTRADICTION"
        else:
            rec["status"] = "WORKS" if accepted else "UNREFUTED"
            rec["undecided"] = dict(undec)
            if evidence is not None and not accepted:
                rec["status"] = "E3ONLY"
                rec["evidence"] = {k: v for k, v in evidence.items() if k not in ("status",)}
            if want_works and accepted is None:
                t1 = time.time()
                ok, info = run_check_law(law_text, bits, S["check_law_branches"], S["check_law_secs"])
                rec["check_law"] = {"accepted": ok, "info": info, "secs": round(time.time() - t1, 2),
                                    "branches": S["check_law_branches"]}
                if ok:
                    rec["status"] = "WORKS"
        out[bits] = rec
        if log:
            log(f"  [{bits}] hv={int(hv)} {rec['status']}:{rec.get('kind', '')}:{rec.get('tier', '')} "
                f"src={rec.get('source', '-')} tried={tried} {rec['secs']}s "
                f"{'' if found else dict(undec)}")
    return out


def certify_law(entry_id, law_text_given, settings, log=None, deadline=None, want_works=True):
    """Both orientations, every mask.  Returns the certificate dict."""
    from protected.phase5.terms5 import parse_law, class_key
    T = Trees()
    base = parse_law(law_text_given)
    textL = law_text_of(oriented(law_text_given, "L"))
    textD = law_text_of(oriented(law_text_given, "D"))
    t0 = time.time()
    cpu0 = time.process_time()
    resL = certify_orientation(T, textL, settings, None, log, deadline, want_works)
    seeds = {}
    for bits, rec in resL.items():
        if rec.get("kind") == "CE":
            envL = {k: T.parse(v) for k, v in rec["env"].items()}
            try:
                seeds.setdefault(mirror_bits(textL, textD, bits), []).append(mirror_env(T, textL, textD, envL))
            except ValueError:
                pass
    skip = {}
    for bits, rec in resL.items():
        if rec["status"] in ("UNREFUTED", "WORKS", "E3ONLY"):
            skip[mirror_bits(textL, textD, bits)] = (
                rec["status"], f"mirror image of L:{bits} ({rec['status']}); equivalent by the mirror theorem")
    resD = certify_orientation(T, textD, settings, seeds, log, deadline, want_works, skip)
    n = n_masknodes(base)
    allrec = [("L", b, r) for b, r in resL.items()] + [("D", b, r) for b, r in resD.items()]
    cnt = Counter(r["status"] + (f":{r.get('tier')}" if r["status"] == "REFUTED" else "") for _, _, r in allrec)
    works = [f"{o}:{b}" for o, b, r in allrec if r["status"] == "WORKS"]
    total = 2 * 2 ** n
    hd = [r for _, _, r in allrec if r.get("head_visible")]
    hd_refA = sum(1 for r in hd if r["status"] == "REFUTED" and r.get("tier") == "A")
    if len(allrec) == total and cnt.get("REFUTED:A", 0) == total:
        verdict = "MASK-HARD"
    elif len(allrec) == total and cnt.get("REFUTED:A", 0) + cnt.get("REFUTED:B", 0) == total:
        verdict = "MASK-HARD-B"
    elif works:
        verdict = "MASK-SOLVABLE"
    elif len(allrec) == total and hd and hd_refA == len(hd):
        verdict = "HD-MASK-HARD"   # every head-determined mask refuted at tier A; the rest have x outside the head
    else:
        verdict = "UNDETERMINED"
    mirror_hits = sum(1 for b, r in resD.items() if r.get("source") == "mirror")
    nhv = sum(1 for _, _, r in allrec if r.get("head_visible") is False)
    cert = {
        "version": VERSION, "id": entry_id, "law": law_text_given, "class_key": class_key(base),
        "orientations": {"L": textL, "D": textD}, "n_masknodes": n, "masks_per_orientation": 2 ** n,
        "verdict": verdict, "counts": dict(cnt), "working_masks": works, "x_not_in_head_masks": nhv,
        "head_determined_masks": len(hd), "head_determined_refuted_A": hd_refA,
        "mirror_seeded_D": mirror_hits,
        "settings": settings, "settings_sha": settings_sha(settings),
        "secs": round(time.time() - t0, 2), "cpu_secs": round(time.process_time() - cpu0, 2),
        "written": time.strftime("%Y-%m-%d %H:%M:%S"),
        "masks": {"L": resL, "D": resD},
    }
    return cert


def settings_sha(S):
    return hashlib.sha256(json.dumps(S, sort_keys=True).encode()).hexdigest()[:16]


# =====================================================================================================================
# Part 5.  The certificate checker (re-validation from scratch)
# =====================================================================================================================
def check_cert(cert, settings=None):
    """Re-validate a certificate: the mask enumeration is complete, every program text equals the reference
    construction AND the own construction, every refutation is re-verified with a fresh E1 and with E2, and the
    verdict follows from the records.  Returns (ok, problems, counts)."""
    from protected.phase5.terms5 import parse_law, class_key
    S = dict(DEFAULT_SETTINGS)
    S.update(settings or cert.get("settings", {}))
    probs = []
    T = Trees()
    base = parse_law(cert["law"])
    if class_key(base) != cert["class_key"]:
        probs.append("class key")
    n = n_masknodes(base)
    cnt = Counter()
    for o in ("L", "D"):
        text = law_text_of(oriented(cert["law"], o))
        if text != cert["orientations"][o]:
            probs.append(f"orientation {o} text")
        recs = cert["masks"][o]
        allbits = {"".join(b) for b in itertools.product("01", repeat=n)}
        if set(recs) != allbits:
            probs.append(f"{o}: mask set incomplete ({len(recs)} of {len(allbits)})")
        for bits, rec in recs.items():
            prog = ref_program(oriented(text, "L"), bits)
            own = e1_mask_program(text, bits)
            if prog != rec.get("program") or own != prog:
                probs.append(f"{o}:{bits} program text")
                continue
            det = E1(prog, T).clauses[0]["det"]           # x among the head inputs (independent recomputation)
            if bool(rec.get("head_visible")) != det:
                probs.append(f"{o}:{bits} head-visibility flag")
            st = rec["status"]
            if st in ("REFUTED", "CONTRADICTION"):
                claimed = rec.get("tier")
                if rec["kind"] == "CE":
                    env = {k: T.parse(v) for k, v in rec["env"].items()}
                    tier, vr = verify_ce(T, text, prog, env, S)
                    if tier is not None and vr.get("value") != rec["value"]:
                        tier = None
                else:
                    a, b, o1, o2 = (T.parse(u) for u in rec["witness"])
                    tier, vr = verify_nf(T, prog, (a, b, o1, o2), S)
                if tier is None or (claimed == "A" and tier != "A"):
                    probs.append(f"{o}:{bits} {rec['kind']} claimed tier {claimed}, re-verified {tier}: "
                                 f"{ {k: v for k, v in vr.items() if k != 'e1_nodes'} }"[:300])
                    st = "BAD"
                else:
                    st = f"REFUTED:{tier}"
            elif st == "WORKS":                         # re-run clause6.check_law (added after the restart)
                okc, info = run_check_law(text, bits, S["check_law_branches"],
                                          max(S.get("check_law_first_secs", 3), 3))
                if not okc:
                    probs.append(f"{o}:{bits} WORKS but check_law now gives {okc}: {info}"[:200])
                    st = "WORKS-UNCONFIRMED"
            cnt[st] += 1
            if det:
                cnt["hd_total"] += 1
                cnt["hd_refA"] += st == "REFUTED:A"
    total = 2 * 2 ** n
    if cert["verdict"] == "HD-MASK-HARD" and (cnt["hd_refA"] != cnt["hd_total"] or cnt["hd_total"] == 0):
        probs.append(f"verdict HD-MASK-HARD but {cnt['hd_refA']} of {cnt['hd_total']} head-determined masks "
                     f"re-verified at tier A")
    if cert["verdict"] == "MASK-HARD" and cnt.get("REFUTED:A", 0) != total:
        probs.append(f"verdict MASK-HARD but {cnt.get('REFUTED:A', 0)} of {total} re-verified at tier A")
    if cert["verdict"] == "MASK-HARD-B" and cnt.get("REFUTED:A", 0) + cnt.get("REFUTED:B", 0) != total:
        probs.append("verdict MASK-HARD-B but not every mask re-verified")
    if cert["verdict"] == "MASK-SOLVABLE" and cnt.get("WORKS", 0) == 0:
        probs.append("verdict MASK-SOLVABLE but no WORKS mask re-confirmed by check_law")
    if any(r.get("status") == "CONTRADICTION" or r.get("contradiction")
           for o in ("L", "D") for r in cert["masks"][o].values()):
        probs.append("certificate records a CONTRADICTION (evaluators refute a check_law-certified mask)")
    return (not probs), probs, dict(cnt)


# =====================================================================================================================
# Part 6.  Law sets, driver, tables
# =====================================================================================================================
def _jl(p):
    return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()]


def target_sets():
    """{set name: [(entry id, law text)]} built from the stored files (no hand-written laws)."""
    R = LAB / "runs8"
    hard = json.loads((R / "sets" / "hard_all.json").read_text(encoding="utf-8"))["laws"]
    opn = json.loads((R / "sets" / "open_all.json").read_text(encoding="utf-8"))["laws"]
    sweep = _jl(R / "sweep" / "clause.jsonl")
    sweep_law = {r["id"]: r["law"] for r in sweep}

    def law_of(full_id):
        st, i = full_id.split(":") if ":" in full_id else ("", full_id)
        if i in hard:
            return hard[i]
        if i in opn:
            return opn[i]
        return sweep_law.get(i)
    tm = {}
    lean_ok = set()
    l3 = json.loads((R / "repair" / "l3.json").read_text(encoding="utf-8"))
    for r in l3["rows"]:
        fid = f"{r['set']}:{r['open_id']}"
        tm[fid] = law_of(fid)
    for fn in ("open_lean.json", "open_lean_l3.json"):
        d = json.loads((R / "repair" / fn).read_text(encoding="utf-8"))
        for k, v in d.items():
            fid = v["id"]
            tm.setdefault(fid, v.get("law") or law_of(fid))
            if v.get("ok") is True and v.get("sha256") and "sorryAx" not in (v.get("axioms") or []):
                lean_ok.add(fid)
    sets = {"termmodel": sorted((k, v) for k, v in tm.items() if v)}
    # entries whose term model has a kernel-checked Lean file on record (field ok, sha256, no sorryAx), smallest
    # number of mask nodes first (cheapest certificates first under the session's CPU cap)
    from protected.phase5.terms5 import parse_law as _pl
    sets["termmodel_lean"] = sorted(((k, v) for k, v in tm.items() if v and k in lean_ok),
                                    key=lambda kv: (n_masknodes(_pl(kv[1])), kv[0]))
    sets["greedy"] = [(r["id"], r["law"]) for r in sweep if r.get("accepted") and r.get("kind") == "greedy-repair"]
    rng = random.Random(DEFAULT_SETTINGS["seed"])
    tmk = {k.split(":")[-1] for k in tm}
    pool = sorted(k for k in hard if k not in tmk)
    sets["hardsample"] = [(k, hard[k]) for k in rng.sample(pool, 60)]
    acc = sorted((r["id"], r["law"]) for r in sweep if r.get("accepted") and r.get("kind") == "mask")
    rng2 = random.Random(DEFAULT_SETTINGS["seed"] + 1)
    sets["maskfound"] = rng2.sample(acc, 60)
    # certification priority: the greedy-repair H entry, then the H entries with a kernel-checked term model,
    # H2704 first (its term model is kernel-checked in open_lean.json), then by number of mask nodes
    prio = list(sets["greedy"])
    hl = [kv for kv in sets["termmodel_lean"] if kv[0].startswith("hard_all:")]
    prio += [kv for kv in hl if kv[0] == "hard_all:H2704"] + [kv for kv in hl if kv[0] != "hard_all:H2704"]
    sets["priority"] = prio
    vet = _jl(R / "clause" / "r10_s0_vet.jsonl")
    sets["vet"] = [(r["id"], r["law"]) for r in vet]
    op = _jl(R / "clause" / "open_probe.jsonl")
    sets["openprobe"] = [(r["id"], r.get("law") or law_of(r["id"])) for r in op if r.get("accepted")]
    return sets


def target_sets_names():
    return ("termmodel", "termmodel_lean", "greedy", "hardsample", "maskfound", "vet", "openprobe", "priority")


def dev_sets():
    """Non-target development material (firewall applied)."""
    from protected.phase5.terms5 import parse_law, class_key
    from p8 import common
    bad = common.firewall_keys()
    R = LAB / "runs8"
    out = {}
    rc = json.loads((R / "clause" / "rows_clause.json").read_text(encoding="utf-8"))
    rows = []
    seen = set()
    for r in rc:
        k = class_key(parse_law(r["law"]))
        if k in bad or k in seen:
            continue
        seen.add(k)
        rows.append((f"rc{len(rows):03d}", r["law"]))
    out["rows_clause"] = rows
    st = json.loads((R / "alps_status.json").read_text(encoding="utf-8"))["rows"]
    tr, hf = [], []
    for r in st:
        try:
            law = parse_law(r["law"])
        except Exception:  # noqa: BLE001
            continue
        k = class_key(law)
        if k in bad or k in seen:
            continue
        if r["status"] == "TRIVIAL":
            tr.append((f"tr{len(tr):04d}", law_text_of(law)))
        elif r["status"] == "HAS_FINITE_MODEL":
            hf.append((f"hf{len(hf):04d}", law_text_of(law)))
        seen.add(k)
    rng = random.Random(7)
    out["trivial"] = rng.sample(tr, min(80, len(tr)))
    out["hasfinite"] = rng.sample(hf, min(80, len(hf)))
    from protected.phase5 import record5
    out["known10"] = [(f"K{k}", v) for k, v in record5.KNOWN_AUSTIN_10.items()]
    out["devlaws"] = [(f"dv{i:03d}", l) for i, (_, l) in enumerate(common.dev_laws())]
    return out


def census_law(entry_id, text, branches=20000, secs=3.0):
    """Which mask programs does clause6.check_law accept?  Both orientations, every mask (no refutation search).
    Returns a record with the accepted masks and counts (accepted / rejected / timeout)."""
    from protected.phase5.terms5 import parse_law, class_key
    out = {"id": entry_id, "law": text, "class_key": class_key(parse_law(text)), "orientations": {},
           "written": time.strftime("%Y-%m-%d %H:%M:%S"), "branches": branches, "cpu_limit": secs}
    c0 = time.process_time()
    cnt = Counter()
    acc = []
    for o in ("L", "D"):
        tx = law_text_of(oriented(text, o))
        out["orientations"][o] = tx
        n = n_masknodes(oriented(tx, "L"))
        F = Finder(tx, Trees(), DEFAULT_SETTINGS)
        for b in itertools.product("01", repeat=n):
            bits = "".join(b)
            ok, info = run_check_law(tx, bits, branches, secs)
            st = "accepted" if ok else ("timeout" if ok is None else "rejected")
            cnt[st] += 1
            cnt[f"{st}:{'x_in_head' if F.head_visible(bits) else 'x_not_in_head'}"] += 1
            if ok:
                acc.append({"o": o, "bits": bits, "active": bits.count("1"),
                            "program": ref_program(oriented(tx, "L"), bits)})
    out["n_masknodes"] = n
    out["masks_total"] = 2 * 2 ** n
    out["counts"] = dict(cnt)
    out["accepted"] = acc
    out["cpu_secs"] = round(time.process_time() - c0, 2)
    return out


def cert_path(d, entry_id):
    safe = re.sub(r"[^A-Za-z0-9_.-]", "_", entry_id)
    return d / f"{safe}.json"


def cpu_ledger(add=None):
    # C2_LEDGER (environment) names the ledger of a LATER session; the default file is the ledger of 2026-11-20
    p = Path(os.environ["C2_LEDGER"]) if os.environ.get("C2_LEDGER") else OUT / "target_cpu_ledger.json"
    d = json.loads(p.read_text()) if p.exists() else {"cap_cpu_secs": 25 * 60, "used_cpu_secs": 0.0, "runs": []}
    if add is not None:
        d["used_cpu_secs"] = round(d["used_cpu_secs"] + add["cpu"], 2)
        d["runs"].append(add)
        p.write_text(json.dumps(d, indent=1))
    return d


def drive(laws, outdir, settings, cpu_cap=None, log=print, want_works=True, target=False):
    outdir.mkdir(parents=True, exist_ok=True)
    cpu0 = time.process_time()
    done = 0
    for eid, text in laws:
        p = cert_path(outdir, eid)
        if p.exists():
            continue
        if cpu_cap is not None and time.process_time() - cpu0 > cpu_cap:
            log(f"cpu cap reached ({cpu_cap} s); stopping (resume later)")
            break
        if not on_ac():
            log("not on AC power: stopping")
            break
        cen = None
        for cd in (OUT / "census").glob("*") if (OUT / "census").exists() else []:
            cp = cert_path(cd, eid)
            if cp.exists():
                cen = json.loads(cp.read_text(encoding="utf-8"))
                break
        if cen is not None and cen["counts"].get("accepted", 0) > 0:
            cert = {"version": VERSION, "id": eid, "law": text, "class_key": cen["class_key"],
                    "verdict": "MASK-SOLVABLE", "source": "check_law census (no refutation search run)",
                    "census_counts": cen["counts"], "working_masks": [f"{a['o']}:{a['bits']}" for a in cen["accepted"]],
                    "written": time.strftime("%Y-%m-%d %H:%M:%S")}
            p.write_text(json.dumps(cert, indent=1), encoding="utf-8")
            log(f"{eid}  MASK-SOLVABLE by census ({cen['counts'].get('accepted')} accepted masks); skipped")
            continue
        log(f"{eid}  {text}  (started {time.strftime('%H:%M:%S')})")
        try:
            cert = certify_law(eid, text, settings, log=log, want_works=want_works)
        except Exception as e:  # noqa: BLE001
            log(f"  ERROR {e!r}")
            cert = {"version": VERSION, "id": eid, "law": text, "verdict": "ERROR", "error": repr(e)[:300]}
        tmp = p.with_suffix(".tmp")
        tmp.write_text(json.dumps(cert, indent=1), encoding="utf-8")
        os.replace(tmp, p)
        done += 1
        log(f"  -> {cert['verdict']} {cert.get('counts')} works={cert.get('working_masks', [])[:6]} "
            f"cpu={cert.get('cpu_secs')}")
    used = time.process_time() - cpu0
    if target:
        cpu_ledger({"cpu": round(used, 2), "laws": done, "dir": str(outdir), "at": time.strftime("%Y-%m-%d %H:%M:%S")})
    return done, used


def on_ac():
    try:
        from p8 import common
        return common.on_ac()
    except Exception:  # noqa: BLE001
        return True


def table(d):
    rows = []
    for p in sorted(Path(d).glob("*.json")):
        c = json.loads(p.read_text(encoding="utf-8"))
        rows.append(c)
    print(f"{'id':22} {'n':>2} {'masks':>5} {'verdict':14} {'REF_A':>5} {'REF_B':>5} {'WORKS':>5} {'UNREF':>5} "
          f"{'xNH':>4} {'cpu':>7}  law")
    tot = Counter()
    for c in rows:
        cnt = c.get("counts", {})
        tot[c["verdict"]] += 1
        print(f"{c['id']:22} {c.get('n_masknodes', '?'):>2} {2 * c.get('masks_per_orientation', 0):>5} "
              f"{c['verdict']:14} {cnt.get('REFUTED:A', 0):>5} {cnt.get('REFUTED:B', 0):>5} "
              f"{cnt.get('WORKS', 0):>5} {cnt.get('UNREFUTED', 0):>5} {c.get('x_not_in_head_masks', 0):>4} "
              f"{c.get('cpu_secs', 0):>7}  {c['law']}")
    print("totals:", dict(tot), "laws:", len(rows))
    return rows


def report_tables(root=None):
    """Markdown tables computed from the stored files under runs8/swarm/C2 (certificates, census, self-test)."""
    root = Path(root) if root else OUT
    lines = []
    st = root / "selftest.json"
    if st.exists():
        s = json.loads(st.read_text())
        lines.append(f"### Self-test ({s.get('started')} to {s.get('finished')}, {s.get('laws')} development laws)\n")
        for k in ("construction_equal", "e1_vs_e2", "e1_vs_e3", "mirror", "derivations_recheck",
                  "certified_programs_e1"):
            lines.append(f"- {k}: {json.dumps(s.get(k))}")
        lines.append("")
    for sub in ("dev", "certs"):
        for d in sorted((root / sub).glob("*")) if (root / sub).exists() else []:
            certs = [json.loads(p.read_text(encoding="utf-8")) for p in sorted(d.glob("*.json"))]
            certs = [c for c in certs if "masks" in c]
            if not certs:
                continue
            lines.append(f"### Certificates: {sub}/{d.name} ({len(certs)} laws)\n")
            lines.append("| id | n | masks | verdict | ref A | ref B | E3 only | works | unrefuted (x in head / not) "
                         "| head-determined: ref A / all | contradiction | CPU s | law |")
            lines.append("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
            tot = Counter()
            for c in certs:
                cnt = Counter(c.get("counts", {}))
                unref_hv = unref_nh = 0
                for o in ("L", "D"):
                    for b, r in c["masks"][o].items():
                        if r["status"] == "UNREFUTED":
                            if r.get("head_visible"):
                                unref_hv += 1
                            else:
                                unref_nh += 1
                tot[c["verdict"]] += 1
                lines.append(f"| {c['id']} | {c['n_masknodes']} | {2 * c['masks_per_orientation']} | {c['verdict']} "
                             f"| {cnt['REFUTED:A']} | {cnt['REFUTED:B']} | {cnt['E3ONLY']} | {cnt['WORKS']} "
                             f"| {unref_hv} / {unref_nh} | {c.get('head_determined_refuted_A', '?')} / "
                             f"{c.get('head_determined_masks', '?')} | {cnt['CONTRADICTION']} | {c.get('cpu_secs')} "
                             f"| `{c['law']}` |")
            lines.append(f"\nVerdicts: {dict(tot)}\n")
    cdir = root / "census"
    if cdir.exists():
        for d in sorted(cdir.glob("*")):
            rows = [json.loads(p.read_text(encoding="utf-8")) for p in sorted(d.glob("*.json"))]
            if not rows:
                continue
            lines.append(f"### check_law census: {d.name} ({len(rows)} laws; every mask, both orientations)\n")
            lines.append("| id | n | masks | accepted | of which x in head | rejected | timeout | CPU s | law |")
            lines.append("|---|---|---|---|---|---|---|---|---|")
            with_acc = 0
            for r in rows:
                c = Counter(r["counts"])
                with_acc += c["accepted"] > 0
                lines.append(f"| {r['id']} | {r['n_masknodes']} | {r['masks_total']} | {c['accepted']} "
                             f"| {c['accepted:x_in_head']} | {c['rejected']} | {c['timeout']} | {r['cpu_secs']} "
                             f"| `{r['law']}` |")
            lines.append(f"\nLaws with at least one accepted mask: {with_acc} of {len(rows)}\n")
    led = root / "target_cpu_ledger.json"
    if led.exists():
        L = json.loads(led.read_text())
        lines.append(f"Target CPU ledger: {L['used_cpu_secs']} of {L['cap_cpu_secs']} CPU-s used "
                     f"({len(L['runs'])} runs).\n")
    return "\n".join(lines)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["selftest", "dev", "run", "check", "table", "one", "sets", "census", "report",
                                    "refine"])
    ap.add_argument("--out", default=None, help="refine: output folder (default <dir>_refine1)")
    ap.add_argument("--set", default=None)
    ap.add_argument("--dir", default=None)
    ap.add_argument("--cpu-min", type=float, default=None)
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--law", default=None)
    ap.add_argument("--no-works", action="store_true")
    ap.add_argument("--frozen", action="store_true", help="dev: use the frozen target settings (settings.json)")
    ap.add_argument("--max-n", type=int, default=None, help="dev: only laws with at most this many mask nodes")
    ap.add_argument("files", nargs="*")
    a = ap.parse_args(argv)
    S = dict(DEFAULT_SETTINGS)
    if a.cmd == "dev" and a.frozen:
        S = json.loads((OUT / "settings.json").read_text())["settings"]
    if a.cmd == "one":
        cert = certify_law("one", a.law, S, log=print)
        print(json.dumps({k: v for k, v in cert.items() if k != "masks"}, indent=1))
        return 0
    if a.cmd == "sets":
        ts = target_sets()
        for k, v in ts.items():
            print(k, len(v), v[:2])
        return 0
    if a.cmd == "dev":
        ds = dev_sets()
        laws = ds[a.set]
        if a.max_n is not None:
            from protected.phase5.terms5 import parse_law as _pl
            laws = [kv for kv in laws if n_masknodes(_pl(kv[1])) <= a.max_n]
        laws = laws[a.offset:]
        if a.limit:
            laws = laws[:a.limit]
        d = Path(a.dir) if a.dir else OUT / "dev" / a.set
        drive(laws, d, S, None if a.cpu_min is None else a.cpu_min * 60, want_works=not a.no_works)
        return 0
    if a.cmd == "run":
        sp = OUT / "settings.json"
        if sp.exists():
            S = json.loads(sp.read_text())["settings"]
        else:
            sp.parent.mkdir(parents=True, exist_ok=True)
            sp.write_text(json.dumps({"frozen": time.strftime("%Y-%m-%d %H:%M:%S"), "settings": S,
                                      "sha": settings_sha(S), "version": VERSION}, indent=1))
        led = cpu_ledger()
        left = led["cap_cpu_secs"] - led["used_cpu_secs"]
        cap = left if a.cpu_min is None else min(left, a.cpu_min * 60)
        if cap <= 0:
            print("session CPU cap for target runs is used up", led)
            return 1
        ts = target_sets()
        laws = ts[a.set][a.offset:]
        if a.limit:
            laws = laws[:a.limit]
        d = Path(a.dir) if a.dir else OUT / "certs" / a.set
        inp = OUT / "inputs" / f"{a.set}.json"
        inp.parent.mkdir(parents=True, exist_ok=True)
        if not inp.exists():
            inp.write_text(json.dumps({"written": time.strftime("%Y-%m-%d %H:%M:%S"), "laws": ts[a.set]}, indent=1))
        drive(laws, d, S, cap, want_works=not a.no_works, target=True)
        return 0
    if a.cmd == "census":
        target = a.set in target_sets_names()
        sets = target_sets() if target else dev_sets()
        laws = sets[a.set][a.offset:]
        if a.limit:
            laws = laws[:a.limit]
        d = Path(a.dir) if a.dir else OUT / "census" / a.set
        d.mkdir(parents=True, exist_ok=True)
        cpu0 = time.process_time()
        led = cpu_ledger() if target else None
        cap = None
        if target:
            cap = led["cap_cpu_secs"] - led["used_cpu_secs"]
            if a.cpu_min is not None:
                cap = min(cap, a.cpu_min * 60)
        done = 0
        for eid, text in laws:
            p = cert_path(d, eid)
            if p.exists():
                continue
            if cap is not None and time.process_time() - cpu0 > cap:
                print("cpu cap reached; stopping (resume later)", flush=True)
                break
            if not on_ac():
                print("not on AC power: stopping", flush=True)
                break
            r = census_law(eid, text)
            p.write_text(json.dumps(r, indent=1), encoding="utf-8")
            done += 1
            print(f"{eid:22} masks={r['masks_total']:4} {r['counts']} cpu={r['cpu_secs']} {text}", flush=True)
        if target:
            cpu_ledger({"cpu": round(time.process_time() - cpu0, 2), "laws": done, "dir": str(d), "kind": "census",
                        "at": time.strftime("%Y-%m-%d %H:%M:%S")})
        return 0
    if a.cmd == "check":
        files = [Path(f) for f in a.files] if a.files else sorted(Path(a.dir).rglob("*.json"))
        bad = 0
        summ = Counter()
        cpu0 = time.process_time()
        target = any("certs" in str(p) for p in files)
        for p in files:
            c = json.loads(p.read_text(encoding="utf-8"))
            if "masks" not in c:
                continue
            ok, probs, cnt = check_cert(c)
            summ[(c["verdict"], ok)] += 1
            print(f"{'OK ' if ok else 'BAD'} {c['id']:22} {c['verdict']:14} {cnt}")
            for pr in probs[:5]:
                print("    ", pr)
            bad += (not ok)
        print("summary:", dict(summ), "bad:", bad)
        out_p = OUT / "checks" / f"check_{time.strftime('%Y%m%d_%H%M%S')}.json"
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps({"files": [str(p) for p in files], "summary": {str(k): v for k, v in summ.items()},
                                     "bad": bad, "cpu": round(time.process_time() - cpu0, 2)}, indent=1))
        if target:
            cpu_ledger({"cpu": round(time.process_time() - cpu0, 2), "laws": len(files), "kind": "check",
                        "at": time.strftime("%Y-%m-%d %H:%M:%S")})
        return 1 if bad else 0
    if a.cmd == "refine":
        src = Path(a.dir)
        dst = Path(a.out) if a.out else src.parent / (src.name + "_refine1")
        target = "certs" in str(src.resolve())
        cap = None if a.cpu_min is None else a.cpu_min * 60
        if target:
            led = cpu_ledger()
            left = led["cap_cpu_secs"] - led["used_cpu_secs"]
            if left <= 0:
                print("session CPU cap for target runs is used up", led)
                return 1
            cap = left if cap is None else min(cap, left)
        refine_dir(src, dst, cap, target=target)
        return 0
    if a.cmd == "table":
        table(a.dir)
        return 0
    if a.cmd == "report":
        print(report_tables(a.dir))
        return 0
    if a.cmd == "selftest":
        return selftest(a.limit or 30)
    return 0


def selftest(nlaws=30):
    """Development-only tests (non-target laws): (1) own mask construction == reference construction; (2) E1 vs E2
    agreement on random (law, mask, assignment) triples; (3) mirror symmetry of verdicts; (4) E1 never refutes a
    checker-certified program (rows_clause.json); (5) every memoised E1 derivation re-checks."""
    from protected.phase5.terms5 import parse_law
    ds = dev_sets()
    rng = random.Random(11)
    S = dict(DEFAULT_SETTINGS)
    S.update(e3_tables=S["e3_screen_tables"], e3_steps=S["e3_screen_steps"], e3_secs=5, e1_secs=5, e2_secs=5,
             e1_budget=20000)
    rep = {"started": time.strftime("%Y-%m-%d %H:%M:%S"), "settings": S}
    laws = rng.sample(ds["devlaws"], min(nlaws, len(ds["devlaws"]))) + ds["known10"] + \
        rng.sample(ds["trivial"], min(nlaws // 2, len(ds["trivial"]))) + \
        rng.sample(ds["rows_clause"], min(nlaws, len(ds["rows_clause"])))
    agree = Counter()
    agree3 = Counter()
    mirror = Counter()
    constr = Counter()
    deriv = Counter()
    examples = []
    t0 = time.time()
    for eid, text in laws:
        T = Trees()
        tL = law_text_of(oriented(text, "L"))
        tD = law_text_of(oriented(text, "D"))
        n = n_masknodes(parse_law(text))
        masks = {"0" * n, "1" * n} | {"".join(rng.choice("01") for _ in range(n)) for _ in range(4)}
        for bits in sorted(masks):
            for o, tx in (("L", tL), ("D", tD)):
                b2 = bits if o == "L" else mirror_bits(tL, tD, bits)
                prog = ref_program(oriented(tx, "L"), b2)
                constr[e1_mask_program(tx, b2) == prog] += 1
            prog = ref_program(oriented(tL, "L"), bits)
            progD = ref_program(oriented(tD, "L"), mirror_bits(tL, tD, bits))
            F = Finder(tL, T, S)
            envs = [F.ground(k) for k in F.narrow(bits, 1, 6)] + [F.ground(k) for k in F.narrow(bits, 2, 6)]
            envs += rng.sample(F.small(rng, 40), min(20, len(F.small(rng, 40))))
            ev = E1(prog, T, S["e1_budget"], S["e1_kmax"])
            evD = E1(progD, T, S["e1_budget"], S["e1_kmax"])
            e3 = E3(prog, S["e3_tables"], S["e3_answers"], S["e3_steps"])
            for env in envs:
                done, r1 = with_timeout(S["e1_secs"], ev.eval_law, F.law, env, S["e1_budget"])
                if not done:
                    r1 = {"verdict": "UNDEC", "why": "timeout"}
                done, r2 = with_timeout(S["e2_secs"], e2_eval, tL, prog, {k: T.to_py(v) for k, v in env.items()},
                                        S["e2_max_depth"])
                if not done:
                    r2 = {"verdict": "UNDEC"}
                done, r3 = with_timeout(S["e3_secs"], e3.eval_law, tL, env_show(T, env))
                if not done:
                    r3 = {"verdict": "UNDEC"}
                v1 = r1["verdict"]
                v2 = r2["verdict"]
                v3 = r3["verdict"]
                if v1 in ("HOLDS", "FAILS") and v3 in ("HOLDS", "FAILS"):
                    same = v1 == v3 and T.show(r1["value"]) == r3["value"]
                    agree3["both decided, agree" if same else "both decided, DISAGREE"] += 1
                    if not same and len(examples) < 10:
                        examples.append({"law": tL, "bits": bits, "env": env_show(T, env), "e1": v1, "e3": v3})
                else:
                    agree3[f"e1 {v1} / e3 {v3}"] += 1
                if v1 in ("HOLDS", "FAILS") and v2 in ("HOLDS", "FAILS"):
                    same = v1 == v2 and T.to_py(r1["value"]) == r2["value"]
                    agree["both decided, agree" if same else "both decided, DISAGREE"] += 1
                    if not same and len(examples) < 10:
                        examples.append({"law": tL, "bits": bits, "env": env_show(T, env), "e1": v1,
                                         "e2": v2})
                else:
                    agree[f"e1 {v1} / e2 {v2}"] += 1
                if v1 in ("HOLDS", "FAILS"):
                    envD = mirror_env(T, tL, tD, env)
                    rD = evD.eval_law(e1_parse_law(tD), envD, S["e1_budget"])
                    if rD["verdict"] in ("HOLDS", "FAILS"):
                        ok = rD["verdict"] == v1 and rD["value"] == T.mirror(r1["value"])
                        mirror["agree" if ok else "DISAGREE"] += 1
                    else:
                        mirror["D undecided"] += 1
            for (A, B), r in list(ev.memo.items()):
                if r[0] == "FIRE":
                    deriv[ev.check_derivation(A, B, r[1])] += 1
    # (4) certified programs never refuted
    sound = Counter()
    rc = json.loads((LAB / "runs8" / "clause" / "rows_clause.json").read_text(encoding="utf-8"))
    from p8 import common
    bad = common.firewall_keys()
    from protected.phase5.terms5 import class_key
    rcs = [r for r in rc if class_key(parse_law(r["law"])) not in bad]
    for r in rng.sample(rcs, min(nlaws, len(rcs))):
        T = Trees()
        F = Finder(r["law"], T, S)
        ev = E1(r["target"], T, S["e1_budget"], S["e1_kmax"])
        envs = []
        for b in ["0" * len(F.nonroot), "1" * len(F.nonroot)]:
            envs += [F.ground(k) for k in F.narrow(b, 1, 10)] + [F.ground(k) for k in F.narrow(b, 2, 10)]
        envs += F.small(rng, 60)
        e3 = E3(r["target"], S["e3_tables"], S["e3_answers"], S["e3_steps"])
        for env in envs:
            done, r1 = with_timeout(S["e1_secs"], ev.eval_law, F.law, env, S["e1_budget"])
            if not done:
                r1 = {"verdict": "UNDEC"}
            sound["E1 " + r1["verdict"]] += 1
            done, r3 = with_timeout(S["e3_secs"], e3.eval_law, r["law"], env_show(T, env))
            sound["E3 " + (r3["verdict"] if done else "UNDEC")] += 1
            if (r1["verdict"] == "FAILS" or (done and r3["verdict"] == "FAILS")) and len(examples) < 20:
                examples.append({"certified_program_refuted": r["target"], "law": r["law"],
                                 "env": env_show(T, env)})
    rep.update({"secs": round(time.time() - t0, 1), "laws": len(laws), "construction_equal": dict(constr),
                "e1_vs_e2": dict(agree), "e1_vs_e3": dict(agree3), "mirror": dict(mirror),
                "derivations_recheck": {str(k): v for k, v in
                                                                                          deriv.items()},
                "certified_programs_e1": dict(sound), "examples": examples,
                "finished": time.strftime("%Y-%m-%d %H:%M:%S")})
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "selftest.json").write_text(json.dumps(rep, indent=1))
    print(json.dumps({k: v for k, v in rep.items() if k != "examples"}, indent=1))
    if examples:
        print("examples:", json.dumps(examples[:5], indent=1))
    return 0


# =====================================================================================================================
# Part 7.  F-branch non-functionality finder and the `refine` pass (added 2026-11-20 after the restart)
# =====================================================================================================================
class _FStop(Exception):
    pass


def _c6_show(t, names):
    """clause6 term (int = variable, 2-tuple = pair) -> tree text, each variable grounded by its own atom g<k>."""
    if isinstance(t, int):
        if t not in names:
            names[t] = f"g{len(names)}"
        return names[t]
    return "<" + _c6_show(t[0], names) + "," + _c6_show(t[1], names) + ">"


def f_branch_witnesses(law_text, bits, depth=3, max_nodes=30000, max_out=40):
    """Candidate non-functionality witnesses for one mask program.

    Two instances of the mask clause whose head inputs unify are explored symbolically: each premise S(p, q, h) is
    resolved Raw (h = <p, q>) or by a renamed clause instance whose head unifies with (p, q, h), whose own premises are
    added while the depth allows (deeper premises are dropped and counted).  This is the exploration of
    clause6.check_F (lab phase 6; credit there), re-implemented so that it RETURNS the branches in which the two
    outputs stay different instead of only reporting that one exists.  A leaf with no goals left and syntactically
    different outputs gives (a, b, o1, o2, dropped): head inputs and outputs under the branch's most general unifier.
    If dropped == 0 both derivations are exact for every instance of the unifier (the clauses have no constants and
    raw premises stay raw under substitution), so grounding the free variables by distinct atoms gives an exact
    witness: an injective grounding keeps the two output terms different.  Every candidate is nevertheless verified
    from scratch by verify_nf (E1 derivations re-checked, clausever, E3).  Returns (candidates, nodes explored)."""
    from protected.phase6 import clause6 as c6
    from protected.phase5.rewrite5 import unify, subst
    law = oriented(law_text, "L")
    mask = {i for i, c in enumerate(bits) if c == "1"}
    cl = c6._norm([c6.mask_clause(law, mask)])
    fresh = [c6.BR + 500_000_000]
    count = [0]
    out = []

    def ren(c):
        k = fresh[0]
        fresh[0] += 1_000
        return c6.Clause([(c6._ren(p, k), c6._ren(q, k), c6._ren(h, k)) for p, q, h in c.prem],
                         tuple(c6._ren(u, k) for u in c.head))

    def explore(goals, sigma, H1, H2, dropped):
        count[0] += 1
        if count[0] > max_nodes or len(out) >= max_out:
            raise _FStop()
        o1, o2 = subst(H1[2], sigma), subst(H2[2], sigma)
        if o1 == o2:
            return                                   # forced equal: every extension keeps them equal
        if not goals:
            out.append((subst(H1[0], sigma), subst(H1[1], sigma), o1, o2, dropped))
            return
        (p, q, h), d = goals[0]
        rest = goals[1:]
        p, q, h = subst(p, sigma), subst(q, sigma), subst(h, sigma)
        mu = unify(h, (p, q))                        # Raw
        if mu is not None:
            explore(rest, c6._compose(sigma, mu), H1, H2, dropped)
        for c in cl:                                 # produced by a clause instance
            cr = ren(c)
            mu = unify((p, (q, h)), (cr.head[0], (cr.head[1], cr.head[2])))
            if mu is None:
                continue
            s2 = c6._compose(sigma, mu)
            if d > 0:
                explore([(g, d - 1) for g in cr.prem] + rest, s2, H1, H2, dropped)
            else:
                explore(rest, s2, H1, H2, dropped + len(cr.prem))
    try:
        for i, c1 in enumerate(cl):
            for c2 in cl[i:]:
                c2r = ren(c2)
                mu = unify((c1.head[0], c1.head[1]), (c2r.head[0], c2r.head[1]))
                if mu is None:
                    continue
                explore([(g, depth) for g in c1.prem] + [(g, depth) for g in c2r.prem], mu, c1.head, c2r.head, 0)
    except _FStop:
        pass
    out.sort(key=lambda w: w[4])                     # exact candidates (nothing dropped) first
    return out, count[0]


def verdict_of(allrec, n):
    """Verdict from mask records [(o, bits, rec)] (same rules as certify_law)."""
    cnt = Counter(r["status"] + (f":{r.get('tier')}" if r["status"] == "REFUTED" else "") for _, _, r in allrec)
    works = [f"{o}:{b}" for o, b, r in allrec if r["status"] == "WORKS"]
    total = 2 * 2 ** n
    hd = [r for _, _, r in allrec if r.get("head_visible")]
    hd_refA = sum(1 for r in hd if r["status"] == "REFUTED" and r.get("tier") == "A")
    if len(allrec) == total and cnt.get("REFUTED:A", 0) == total:
        v = "MASK-HARD"
    elif len(allrec) == total and cnt.get("REFUTED:A", 0) + cnt.get("REFUTED:B", 0) == total:
        v = "MASK-HARD-B"
    elif works:
        v = "MASK-SOLVABLE"
    elif len(allrec) == total and hd and hd_refA == len(hd):
        v = "HD-MASK-HARD"
    else:
        v = "UNDETERMINED"
    return v, dict(cnt), works, len(hd), hd_refA


REFINE_SETTINGS = {"depth": 3, "max_nodes": 30000, "max_out": 40, "max_verify": 6, "cpu_per_mask": 4.0,
                   "screen_budget": 20000, "screen_secs": 1.5,
                   "attack_works": True}     # soundness control: WORKS masks are attacked too (must never yield NF)


def refine_cert(cert, settings=None, rs=None, log=print):
    """Re-attack every UNREFUTED / E3ONLY mask of a stored certificate with the F-branch finder; a candidate counts
    only when verify_nf returns tier A.  Returns (new certificate, list of masks newly refuted)."""
    rs = dict(REFINE_SETTINGS, **(rs or {}))
    S = dict(DEFAULT_SETTINGS)
    S.update(settings or cert.get("settings", {}))
    T = Trees()
    new = json.loads(json.dumps(cert))
    changed = []
    stats = Counter()
    c0 = time.process_time()
    for o in ("L", "D"):
        text = cert["orientations"][o]
        for bits, rec in new["masks"][o].items():
            soundness = rec["status"] == "WORKS" and rs.get("attack_works")
            if rec["status"] not in ("UNREFUTED", "E3ONLY") and not soundness:
                continue
            stats["attempted" if not soundness else "soundness: WORKS masks attacked"] += 1
            done, res = with_timeout(rs["cpu_per_mask"], f_branch_witnesses, text, bits, rs["depth"],
                                     rs["max_nodes"], rs["max_out"])
            if not done:
                stats["explorer timeout"] += 1
                continue
            cands, nodes = res
            stats["with candidates"] += bool(cands)
            stats["with exact candidates"] += any(c[4] == 0 for c in cands)
            found = None
            for (a, b, o1, o2, dropped) in cands[:rs["max_verify"]]:
                names = {}
                ga, gb = T.parse(_c6_show(a, names)), T.parse(_c6_show(b, names))
                g1, g2 = T.parse(_c6_show(o1, names)), T.parse(_c6_show(o2, names))
                if g1 == g2:
                    continue
                # cheap screen: a fresh E1 must derive both outputs within a small budget before full verification
                scr = True
                for g in (g1, g2):
                    ev = E1(rec["program"], T, rs["screen_budget"], S["e1_kmax"])
                    okd, d = with_timeout(rs["screen_secs"], ev.derivable, ga, gb, g, rs["screen_budget"])
                    if not okd or d is not True:
                        scr = False
                        break
                if not scr:
                    stats["candidate failed the E1 screen"] += 1
                    continue
                tier, vr = verify_nf(T, rec["program"], (ga, gb, g1, g2), S)
                if "DISAGREE" in vr:
                    stats["DISAGREE"] += 1
                    rec.setdefault("disagreements", []).append(vr["DISAGREE"])
                if tier == "A":
                    found = {"status": "REFUTED", "kind": "NF", "tier": "A", "source": "f-branch",
                             "witness": [T.show(ga), T.show(gb), T.show(g1), T.show(g2)], "verify": vr,
                             "f_branch": {"dropped": dropped, "nodes": nodes, "candidates": len(cands)},
                             "refined": time.strftime("%Y-%m-%d %H:%M:%S"), "previous_status": rec["status"]}
                    break
                stats[f"candidate tier {tier}"] += 1
            if found and soundness:
                # check_law certified this program (hence functional): a verified NF witness is a contradiction
                rec["contradiction"] = found
                stats["CONTRADICTION (NF witness on a check_law-certified mask)"] += 1
                continue
            if found:
                rec.update(found)
                for k in ("undecided", "evidence", "why"):
                    rec.pop(k, None)
                changed.append(f"{o}:{bits}")
                stats["refuted"] += 1
                if log:
                    log(f"  {cert['id']} {o}:{bits} hv={int(bool(rec.get('head_visible')))} NF tier A "
                        f"(dropped {found['f_branch']['dropped']})")
    allrec = [("L", b, r) for b, r in new["masks"]["L"].items()] + [("D", b, r) for b, r in new["masks"]["D"].items()]
    v, cnt, works, nhd, hdA = verdict_of(allrec, cert["n_masknodes"])
    new.update(verdict=v, counts=cnt, working_masks=works, head_determined_masks=nhd, head_determined_refuted_A=hdA)
    new["version"] = VERSION + "+refine1"
    new["refine"] = {"settings": rs, "at": time.strftime("%Y-%m-%d %H:%M:%S"), "newly_refuted": changed,
                     "stats": dict(stats), "cpu_secs": round(time.process_time() - c0, 2),
                     "previous_verdict": cert["verdict"]}
    return new, changed


def refine_dir(src, dst, cpu_cap=None, log=print, target=False):
    """Resumable refine pass over every certificate in src (results in dst, same file names)."""
    src, dst = Path(src), Path(dst)
    dst.mkdir(parents=True, exist_ok=True)
    cpu0 = time.process_time()
    done = 0
    for p in sorted(src.glob("*.json")):
        q = dst / p.name
        if q.exists():
            continue
        if cpu_cap is not None and time.process_time() - cpu0 > cpu_cap:
            log(f"cpu cap reached ({cpu_cap} s); stopping (resume later)")
            break
        if not on_ac():
            log("not on AC power: stopping")
            break
        c = json.loads(p.read_text(encoding="utf-8"))
        if "masks" not in c:
            continue
        new, ch = refine_cert(c, log=log)
        new["refine"]["source_file"] = str(p)
        new["refine"]["source_sha256"] = hashlib.sha256(p.read_bytes()).hexdigest()
        tmp = q.with_suffix(".tmp")
        tmp.write_text(json.dumps(new, indent=1), encoding="utf-8")
        os.replace(tmp, q)
        done += 1
        log(f"{c['id']}: {c['verdict']} -> {new['verdict']}  newly refuted {len(ch)}  {new['refine']['stats']}  "
            f"cpu={new['refine']['cpu_secs']}")
    used = time.process_time() - cpu0
    if target:
        cpu_ledger({"cpu": round(used, 2), "laws": done, "dir": str(dst), "kind": "refine",
                    "at": time.strftime("%Y-%m-%d %H:%M:%S")})
    return done, used


def selftest_inc(nlaws=10, cpu_cap=1200.0, per_call=2.0, out_name="selftest.json"):
    """Incremental, CPU-capped version of selftest() (added 2026-11-20 after the restart; development laws only).
    Same five tests, smaller per-law work (4 masks per law, 16 assignments per mask, `per_call` CPU-s per evaluator
    call), laws interleaved across the four development categories, and the result file rewritten after every law
    (field 'complete' false until the end), so a cut run still reports what it measured."""
    from protected.phase5.terms5 import parse_law, class_key
    from p8 import common
    ds = dev_sets()
    rng = random.Random(11)
    S = dict(DEFAULT_SETTINGS)
    S.update(e3_tables=S["e3_screen_tables"], e3_steps=S["e3_screen_steps"], e1_budget=20000)
    cats = [("devlaws", rng.sample(ds["devlaws"], min(nlaws, len(ds["devlaws"])))),
            ("known10", list(ds["known10"])),
            ("trivial", rng.sample(ds["trivial"], min(nlaws, len(ds["trivial"])))),
            ("rows_clause", rng.sample(ds["rows_clause"], min(nlaws, len(ds["rows_clause"]))))]
    order = []
    for i in range(max(len(v) for _, v in cats)):
        for c, v in cats:
            if i < len(v):
                order.append((c, v[i]))
    rc = json.loads((LAB / "runs8" / "clause" / "rows_clause.json").read_text(encoding="utf-8"))
    bad = common.firewall_keys()
    rcs = [r for r in rc if class_key(parse_law(r["law"])) not in bad]
    sound_laws = rng.sample(rcs, min(nlaws, len(rcs)))
    rep = {"started": time.strftime("%Y-%m-%d %H:%M:%S"), "version": "selftest_inc-1", "settings": S,
           "per_call_cpu_secs": per_call, "cpu_cap": cpu_cap, "complete": False, "laws_done": [],
           "construction_equal": Counter(), "e1_vs_e2": Counter(), "e1_vs_e3": Counter(), "mirror": Counter(),
           "derivations_recheck": Counter(), "certified_programs": Counter(), "examples": []}
    outp = OUT / out_name
    cpu0 = time.process_time()

    def dump(final=False):
        r = {k: (dict(v) if isinstance(v, Counter) else v) for k, v in rep.items()}
        r["derivations_recheck"] = {str(k): v for k, v in rep["derivations_recheck"].items()}
        r["cpu_secs"] = round(time.process_time() - cpu0, 1)
        r["updated"] = time.strftime("%Y-%m-%d %H:%M:%S")
        r["complete"] = final
        outp.write_text(json.dumps(r, indent=1), encoding="utf-8")

    def ev3(e3, law_text, env_s):
        done, r3 = with_timeout(per_call, e3.eval_law, law_text, env_s)
        return r3["verdict"] if done else "UNDEC", (r3 if done else None)

    jobs = [("eval", c, x) for c, x in order] + [("sound", "rows_clause", r) for r in sound_laws]
    # interleave the soundness jobs among the evaluation jobs
    ev_jobs = [j for j in jobs if j[0] == "eval"]
    so_jobs = [j for j in jobs if j[0] == "sound"]
    mixed = []
    while ev_jobs or so_jobs:
        for _ in range(3):
            if ev_jobs:
                mixed.append(ev_jobs.pop(0))
        if so_jobs:
            mixed.append(so_jobs.pop(0))
    for kind, cat, item in mixed:
        if time.process_time() - cpu0 > cpu_cap:
            rep["stopped"] = f"cpu cap {cpu_cap} s reached"
            break
        if not on_ac():
            rep["stopped"] = "not on AC power"
            break
        T = Trees()
        if kind == "eval":
            eid, text = item
            tL = law_text_of(oriented(text, "L"))
            tD = law_text_of(oriented(text, "D"))
            n = n_masknodes(parse_law(text))
            masks = sorted({"0" * n, "1" * n} | {"".join(rng.choice("01") for _ in range(n)) for _ in range(2)})
            for bits in masks:
                for o, tx in (("L", tL), ("D", tD)):
                    b2 = bits if o == "L" else mirror_bits(tL, tD, bits)
                    rep["construction_equal"][str(e1_mask_program(tx, b2) == ref_program(oriented(tx, "L"), b2))] += 1
                prog = ref_program(oriented(tL, "L"), bits)
                progD = ref_program(oriented(tD, "L"), mirror_bits(tL, tD, bits))
                F = Finder(tL, T, S)
                envs = [F.ground(k) for k in F.narrow(bits, 1, 4)] + [F.ground(k) for k in F.narrow(bits, 2, 4)]
                sm = F.small(rng, 30)
                envs += rng.sample(sm, min(8, len(sm)))
                ev = E1(prog, T, S["e1_budget"], S["e1_kmax"])
                evD = E1(progD, T, S["e1_budget"], S["e1_kmax"])
                e3 = E3(prog, S["e3_tables"], S["e3_answers"], S["e3_steps"])
                for env in envs:
                    done, r1 = with_timeout(per_call, ev.eval_law, F.law, env, S["e1_budget"])
                    if not done:
                        r1 = {"verdict": "UNDEC", "why": "timeout"}
                    done, r2 = with_timeout(per_call, e2_eval, tL, prog, {k: T.to_py(v) for k, v in env.items()},
                                            S["e2_max_depth"])
                    if not done:
                        r2 = {"verdict": "UNDEC"}
                    v3, r3 = ev3(e3, tL, env_show(T, env))
                    v1, v2 = r1["verdict"], r2["verdict"]
                    if v1 in ("HOLDS", "FAILS") and v3 in ("HOLDS", "FAILS"):
                        same = v1 == v3 and T.show(r1["value"]) == r3["value"]
                        rep["e1_vs_e3"]["both decided, agree" if same else "both decided, DISAGREE"] += 1
                        if not same and len(rep["examples"]) < 20:
                            rep["examples"].append({"law": tL, "bits": bits, "env": env_show(T, env), "e1": v1,
                                                    "e3": v3})
                    else:
                        rep["e1_vs_e3"][f"e1 {v1} / e3 {v3}"] += 1
                    if v1 in ("HOLDS", "FAILS") and v2 in ("HOLDS", "FAILS"):
                        same = v1 == v2 and T.to_py(r1["value"]) == r2["value"]
                        rep["e1_vs_e2"]["both decided, agree" if same else "both decided, DISAGREE"] += 1
                        if not same and len(rep["examples"]) < 20:
                            rep["examples"].append({"law": tL, "bits": bits, "env": env_show(T, env), "e1": v1,
                                                    "e2": v2})
                    else:
                        rep["e1_vs_e2"][f"e1 {v1} / e2 {v2}"] += 1
                    if v1 in ("HOLDS", "FAILS"):
                        envD = mirror_env(T, tL, tD, env)
                        done, rD = with_timeout(per_call, evD.eval_law, e1_parse_law(tD), envD, S["e1_budget"])
                        if done and rD["verdict"] in ("HOLDS", "FAILS"):
                            ok = rD["verdict"] == v1 and rD["value"] == T.mirror(r1["value"])
                            rep["mirror"]["agree" if ok else "DISAGREE"] += 1
                        else:
                            rep["mirror"]["D undecided"] += 1
                for (A, B), r in list(ev.memo.items()):
                    if r[0] == "FIRE":
                        rep["derivations_recheck"][ev.check_derivation(A, B, r[1])] += 1
            rep["laws_done"].append([cat, eid])
        else:
            r = item
            F = Finder(r["law"], T, S)
            ev = E1(r["target"], T, S["e1_budget"], S["e1_kmax"])
            envs = []
            for b in ["0" * len(F.nonroot), "1" * len(F.nonroot)]:
                envs += [F.ground(k) for k in F.narrow(b, 1, 6)] + [F.ground(k) for k in F.narrow(b, 2, 6)]
            envs += F.small(rng, 20)
            e3 = E3(r["target"], S["e3_tables"], S["e3_answers"], S["e3_steps"])
            for env in envs:
                done, r1 = with_timeout(per_call, ev.eval_law, F.law, env, S["e1_budget"])
                v1 = r1["verdict"] if done else "UNDEC"
                rep["certified_programs"]["E1 " + v1] += 1
                v3, _ = ev3(e3, r["law"], env_show(T, env))
                rep["certified_programs"]["E3 " + v3] += 1
                if (v1 == "FAILS" or v3 == "FAILS") and len(rep["examples"]) < 20:
                    rep["examples"].append({"certified_program_refuted": r["target"], "law": r["law"],
                                            "env": env_show(T, env), "e1": v1, "e3": v3})
            rep["laws_done"].append(["certified", r["law"]])
        dump()
    rep["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
    dump(final="stopped" not in rep)
    print(json.dumps({k: (dict(v) if isinstance(v, Counter) else v) for k, v in rep.items()
                      if k not in ("examples", "settings", "laws_done")}, indent=1, default=str))
    return 0


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "selftest2":
        _a = sys.argv[2:]
        sys.exit(selftest_inc(nlaws=int(_a[0]) if _a else 10, cpu_cap=float(_a[1]) if len(_a) > 1 else 1200.0) or 0)
    sys.exit(main() or 0)
