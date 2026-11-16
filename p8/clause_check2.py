"""Phase 8: an INDEPENDENT second checker for clause models (INVARIANTS A2), written to hunt for soundness bugs in
the trusted checker protected.phase6.clause6.check_law.  General machinery; it is never run on target laws here.

It shares NO code with clause6 / rewrite5 / clausedsl6: own terms, own unification (with occurs check), own parsers
(law text and program text), own evaluator.  The trusted checker is imported only by the cross-validation command.

SEMANTICS (from the docstring of clause6.py).  Carrier: finite trees over atoms with a free pairing <a, b>.
C is the LEAST relation with: C(a, b, o) if some clause instance theta has theta(pL, pR, pO) = (a, b, o) and every
premise S(theta p, theta q, theta h) holds, where S(a, b, o) <=> o = <a, b> or C(a, b, o).   a.b = o if C(a, b, o),
else <a, b>.

EVALUATOR (class Model2).  The clauses are a definite logic program:
    S(p,q,h) :- h = <p,q>.      S(p,q,h) :- C(p,q,h).      C(pL,pR,pO) :- S(p1,q1,h1), ..., S(pm,qm,hm).
C is its least Herbrand model, so for ground a, b the set {o : C(a, b, o)} is computed by SLD resolution of the query
C(a, b, O) with full unification.  EXISTENTIAL premise variables are therefore not enumerated over any finite pool:
they stay logic variables and are bound by unification only (the search is over SLD derivations, i.e. over ALL trees
symbolically).  Three devices, each exact:
  * dead-goal elimination: a goal S(p, q, h) whose h is an unbound variable occurring nowhere else (not in p, q,
    another goal or the output) is dropped, because h := <p, q> satisfies it for every instance of the rest;
  * identical-ancestor pruning: a selected atom C(p, q, h) identical to one of its proof-tree ancestors is not
    expanded (a minimal proof tree never repeats a ground atom on a path, and identical atoms stay identical);
  * a ground sub-query C(p, q, ?) not in progress is solved as an independent query and memoised when complete.
Every search has a step budget.  Verdict of a product a.b:
  exact    the SLD tree was exhausted: no answer (value <a, b>) or exactly one ground answer;
  assumed  one ground answer found, tree not exhausted: the value is that answer IF the program is functional;
  nonfunc  two different answers, or an answer with a free variable: C is provably not functional at (a, b);
  unknown  no answer found and the tree not exhausted: nothing is claimed.
A law assignment is REFUTING only if every product on the way is exact/assumed and the value differs from x, or a
product is nonfunc.  Both are real defects of a program presented as a model: every answer the search returns is a
genuine derivation (SLD soundness), and "no answer" is claimed only after exhausting the tree (finite failure).
Bounded tests never prove a program correct (INVARIANTS A2/I5): "pass" means "not refuted by these assignments".

  python -m p8.clause_check2 xval  --out runs8/agents/clause-check2/xval_base.jsonl --secs 100 --workers 2
  python -m p8.clause_check2 xval  --out runs8/agents/clause-check2/xval_mut.jsonl --mutants 2 --every 4 --secs 100
  python -m p8.clause_check2 table --dir runs8/agents/clause-check2
"""
from __future__ import annotations

import hashlib
import itertools
import json
import random
import re
import sys
import time
from pathlib import Path

sys.setrecursionlimit(20000)
LAWNAMES = "xyzwuv"
ATOMS = ("a", "b")


# ---------------------------------------------------------------- terms: variable = int, atom = str, pair = 2-tuple
def walk(t, s):
    while isinstance(t, int):
        u = s.get(t)
        if u is None:
            return t
        t = u
    return t


def resolve(t, s):
    t = walk(t, s)
    if isinstance(t, tuple):
        return (resolve(t[0], s), resolve(t[1], s))
    return t


def occurs(v, t, s):
    stack = [t]
    while stack:
        u = walk(stack.pop(), s)
        if isinstance(u, int):
            if u == v:
                return True
        elif isinstance(u, tuple):
            stack.append(u[0])
            stack.append(u[1])
    return False


def unify(a, b, s):
    """Extend the triangular substitution s so that a and b become equal; a new dict (s is not modified) or None.
    Occurs check included: a finite tree never contains itself."""
    cur = s
    own = False
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        x = walk(x, cur)
        y = walk(y, cur)
        if isinstance(x, int):
            if isinstance(y, int) and x == y:
                continue
            if occurs(x, y, cur):
                return None
            if not own:
                cur = dict(cur)
                own = True
            cur[x] = y
        elif isinstance(y, int):
            if occurs(y, x, cur):
                return None
            if not own:
                cur = dict(cur)
                own = True
            cur[y] = x
        elif isinstance(x, tuple):
            if not isinstance(y, tuple):
                return None
            stack.append((x[0], y[0]))
            stack.append((x[1], y[1]))
        else:                                   # x is an atom
            if x != y:
                return None
    return cur


def is_ground(t):
    stack = [t]
    while stack:
        u = stack.pop()
        if isinstance(u, int):
            return False
        if isinstance(u, tuple):
            stack.append(u[0])
            stack.append(u[1])
    return True


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    stack = [t]
    while stack:
        u = stack.pop()
        if isinstance(u, int):
            acc.add(u)
        elif isinstance(u, tuple):
            stack.append(u[0])
            stack.append(u[1])
    return acc


def _count(t, cnt):
    stack = [t]
    while stack:
        u = stack.pop()
        if isinstance(u, int):
            cnt[u] = cnt.get(u, 0) + 1
        elif isinstance(u, tuple):
            stack.append(u[0])
            stack.append(u[1])


def sub(t, m):
    if isinstance(t, int):
        return m.get(t, t)
    if isinstance(t, tuple):
        return (sub(t[0], m), sub(t[1], m))
    return t


def ren(t, off):
    if isinstance(t, int):
        return t + off
    if isinstance(t, tuple):
        return (ren(t[0], off), ren(t[1], off))
    return t


def pairings(t):
    n = 0
    stack = [t]
    while stack:
        u = stack.pop()
        if isinstance(u, tuple):
            n += 1
            stack.append(u[0])
            stack.append(u[1])
    return n


def gmatch(p, t, env):
    """One-way match of pattern p against the ground tree t (env is extended in place); True / False."""
    if isinstance(p, int):
        b = env.get(p)
        if b is None:
            env[p] = t
            return True
        return b == t
    if isinstance(p, tuple):
        return isinstance(t, tuple) and gmatch(p[0], t[0], env) and gmatch(p[1], t[1], env)
    return p == t


def show_tree(t):
    if isinstance(t, tuple):
        return f"<{show_tree(t[0])},{show_tree(t[1])}>"
    return str(t) if isinstance(t, str) else f"_{t}"


# ---------------------------------------------------------------- own parsers
def parse_law2(text: str):
    """'x = T' with single-letter variables x y z w u v (index = position in 'xyzwuv') and the operation '*'."""
    if text.count("=") != 1:
        raise ValueError("need exactly one '='")

    def side(s):
        toks = re.findall(r"[A-Za-z]|[()*]", s)
        if "".join(toks) != re.sub(r"\s+", "", s):
            raise ValueError("bad character in law")
        pos = [0]

        def term():
            tk = toks[pos[0]]
            pos[0] += 1
            if tk == "(":
                e = expr()
                if toks[pos[0]] != ")":
                    raise ValueError("expected )")
                pos[0] += 1
                return e
            return LAWNAMES.index(tk)

        def expr():
            e = term()
            while pos[0] < len(toks) and toks[pos[0]] == "*":
                pos[0] += 1
                e = (e, term())
            return e
        e = expr()
        if pos[0] != len(toks):
            raise ValueError("trailing tokens")
        return e
    l, r = text.split("=")
    return side(l), side(r)


_PTOK = re.compile(r"\s*(=>|[A-Za-z][A-Za-z0-9_']*|[(),<>;&])")


def parse_program2(text: str, nv: int):
    """Program text -> (clauses, names).  clauses: list of (prem, head), prem = [(p, q, h)], head = (L, R, O);
    the first nv letters of 'xyzwuv' are variables 0..nv-1, every other name gets the next integer.
    Variables are local to a clause (Model2 renames each clause apart)."""
    text = text.strip().rstrip(".")
    toks, pos = [], 0
    while pos < len(text):
        m = _PTOK.match(text, pos)
        if not m:
            raise ValueError(f"bad character at {pos}")
        toks.append(m.group(1))
        pos = m.end()
    names = {LAWNAMES[k]: k for k in range(nv)}
    i = [0]

    def peek():
        return toks[i[0]] if i[0] < len(toks) else None

    def eat(want=None):
        if i[0] >= len(toks):
            raise ValueError("unexpected end")
        tk = toks[i[0]]
        if want is not None and tk != want:
            raise ValueError(f"expected {want}, got {tk}")
        i[0] += 1
        return tk

    def term():
        if peek() == "<":
            eat("<")
            a = term()
            eat(",")
            b = term()
            eat(">")
            return (a, b)
        nm = eat()
        if not nm[0].isalpha() or nm in ("S", "C"):
            raise ValueError(f"bad term {nm}")
        if nm not in names:
            names[nm] = len(names)
        return names[nm]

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

    clauses = []
    while True:
        prem = []
        if peek() == "S":
            prem.append(atom("S"))
            while peek() == "&":
                eat("&")
                prem.append(atom("S"))
            eat("=>")
        elif peek() == "=>":
            eat("=>")
        clauses.append((prem, atom("C")))
        if peek() == ";":
            eat(";")
            if peek() is None:
                break
            continue
        break
    if peek() is not None:
        raise ValueError("trailing tokens")
    return clauses, {v: k for k, v in names.items()}


def show_program2(clauses, names) -> str:
    def t(u):
        return names[u] if isinstance(u, int) else f"<{t(u[0])},{t(u[1])}>"
    out = []
    for prem, head in clauses:
        ps = " & ".join(f"S({t(p)},{t(q)},{t(h)})" for p, q, h in prem)
        out.append((ps + " => " if ps else "=> ") + f"C({t(head[0])},{t(head[1])},{t(head[2])})")
    return " ; ".join(out)


# ---------------------------------------------------------------- the evaluator
class Incomplete(Exception):
    pass


def _big(t, limit):
    """More than `limit` nodes?  (early exit, so the cost is bounded even for exponentially large shared trees)"""
    n = 0
    stack = [t]
    while stack:
        u = stack.pop()
        n += 1
        if n > limit:
            return True
        if isinstance(u, tuple):
            stack.append(u[0])
            stack.append(u[1])
    return False


class _Cl:
    __slots__ = ("prem", "L", "R", "O", "k")

    def __init__(self, prem, head):
        vs = set()
        for p, q, h in prem:
            tvars(p, vs), tvars(q, vs), tvars(h, vs)
        for u in head:
            tvars(u, vs)
        m = {v: j for j, v in enumerate(sorted(vs))}
        self.prem = [(sub(p, m), sub(q, m), sub(h, m)) for p, q, h in prem]
        self.L, self.R, self.O = (sub(u, m) for u in head)
        self.k = len(m)


class Model2:
    """Exact-or-silent evaluation of a clause program on concrete trees (see the module docstring)."""

    def __init__(self, clauses, budget: int = 3000):
        self.clauses = [_Cl(prem, head) for prem, head in clauses]
        self.budget = budget
        self.max_nest = 20       # nesting of ground sub-queries
        self.max_size = 3000     # nodes of a tree a query may have
        self.max_anc = 6         # depth of non-ground clause expansions on one proof path
        self.max_secs = 0.25     # wall-clock cap of one product
        self.t_end = time.time() + 1e9
        self.steps = 0
        self.nfresh = 1
        self.ans = {}            # (a, b) -> frozenset of answers, only for exhausted searches
        self.opm = {}            # (a, b) -> (status, value)
        self.inprog = set()

    def _fresh(self, k):
        off = self.nfresh
        self.nfresh += max(k, 1)
        return off

    # all o with C(a, b, o), a and b ground -> (frozenset of answer terms, exhausted?)
    def answers(self, a, b):
        key = (a, b)
        r = self.ans.get(key)
        if r is not None:
            return r, True, False
        cands = [c for c in self.clauses if gmatch(c.L, a, e := {}) and gmatch(c.R, b, e)]
        if not cands:
            self.ans[key] = frozenset()
            return self.ans[key], True, False
        if len(self.inprog) > self.max_nest or _big(a, self.max_size) or _big(b, self.max_size):
            raise Incomplete()                         # nested too deep / trees too large: nothing is claimed
        acc = set()
        st = [True, False]       # [search exhausted, functionality pruning used]
        self.inprog.add(key)
        try:
            out = self._fresh(1)
            top = (a, (b, out))
            for c in cands:
                off = self._fresh(c.k)
                s1 = unify(top, (ren(c.L, off), (ren(c.R, off), ren(c.O, off))), {})
                if s1 is None:
                    continue
                goals = tuple((ren(p, off), ren(q, off), ren(h, off), (top,)) for p, q, h in c.prem)
                self._solve(goals, s1, out, acc, st)
        except Incomplete:
            st[0] = False
        finally:
            self.inprog.discard(key)
        res = frozenset(acc)
        if st[0] and not st[1]:
            self.ans[key] = res                        # context-free exact answer sets only
        return res, st[0], st[1]

    def _solve(self, goals, s, out, acc, st):
        self.steps += 1
        if self.steps > self.budget or ((self.steps & 31) == 0 and time.time() > self.t_end):
            raise Incomplete()
        out = resolve(out, s)
        goals = [(resolve(p, s), resolve(q, s), resolve(h, s), tuple(resolve(A, s) for A in anc))
                 for p, q, h, anc in goals]
        while goals:                                   # dead-goal elimination
            cnt = {}
            _count(out, cnt)
            for p, q, h, _ in goals:
                _count(p, cnt), _count(q, cnt), _count(h, cnt)
            keep = [g for g in goals if not (isinstance(g[2], int) and cnt[g[2]] == 1)]
            if len(keep) == len(goals):
                break
            goals = keep
        if not goals:
            acc.add(out)
            return
        best, bi = 9, 0                                # selection: ground inputs first, then ground output
        for j, (p, q, h, _) in enumerate(goals):
            pr = 0 if (is_ground(p) and is_ground(q)) else (1 if is_ground(h) else 2)
            if pr < best:
                best, bi = pr, j
        P, Q, H, anc = goals[bi]
        rest = tuple(goals[:bi] + goals[bi + 1:])
        s1 = unify(H, (P, Q), {})                      # (i) Raw: h = <p, q>
        if s1 is not None:
            self._solve(rest, s1, out, acc, st)
        atom = (P, (Q, H))                             # (ii) C(p, q, h) by a clause instance
        if atom in anc:
            return
        if best == 0:
            if (P, Q) in self.inprog:
                # C(P, Q, .) is being derived further up this proof path.  If the program is functional, a minimal
                # proof never needs the same input pair twice on a path; so this branch is cut and the verdict
                # becomes "assumed" (valid unless the program is not functional -- which is a defect either way).
                st[1] = True
                return
            got, full, fp = self.answers(P, Q)
            if not full:
                st[0] = False
            if fp:
                st[1] = True
            for o in got:
                if not is_ground(o):
                    o = ren(o, self._fresh(1 + max(tvars(o))))
                s1 = unify(H, o, {})
                if s1 is not None:
                    self._solve(rest, s1, out, acc, st)
            return
        for A in anc:
            if A[0] == P and A[1][0] == Q:             # same inputs as a proof-tree ancestor: as above
                st[1] = True
                return
        if len(anc) >= self.max_anc:                   # depth bound of non-ground expansions: nothing is claimed
            st[0] = False
            return
        anc2 = anc + (atom,)
        for c in self.clauses:
            off = self._fresh(c.k)
            s1 = unify(atom, (ren(c.L, off), (ren(c.R, off), ren(c.O, off))), {})
            if s1 is None:
                continue
            new = tuple((ren(p, off), ren(q, off), ren(h, off), anc2) for p, q, h in c.prem)
            self._solve(new + rest, s1, out, acc, st)

    def op(self, a, b):
        """(status, value): exact / assumed -> the product; nonfunc -> two witnesses; unknown -> None."""
        key = (a, b)
        r = self.opm.get(key)
        if r is not None:
            return r
        self.steps = 0
        self.t_end = time.time() + self.max_secs
        try:
            got, full, fp = self.answers(a, b)
        except Incomplete:
            got, full, fp = frozenset(), False, False
        if any(not is_ground(o) for o in got):
            o = next(o for o in got if not is_ground(o))
            v = sorted(tvars(o))[0]
            r = ("nonfunc", (sub(o, {v: "a"}), sub(o, {v: "b"})))
        elif len(got) >= 2:
            r = ("nonfunc", tuple(sorted(got, key=repr)[:2]))
        elif len(got) == 1:
            r = ("exact" if (full and not fp) else "assumed", next(iter(got)))
        elif full:
            r = ("exact" if not fp else "assumed", (a, b))
        else:
            r = ("unknown", None)
        self.opm[key] = r
        return r

    def eval_law(self, law, env):
        """Evaluate x = T under env (variable -> ground tree).  Returns (verdict, detail):
        ok | fail (value differs from x) | nonfunc | unknown; detail lists what was used."""
        x, t = law
        flags = {"assumed": 0}

        class _Stop(Exception):
            pass
        info = {}

        def ev(u):
            if isinstance(u, int):
                return env[u]
            A, B = ev(u[0]), ev(u[1])
            stt, v = self.op(A, B)
            if stt == "nonfunc":
                info.update(kind="nonfunc", at=(A, B), outs=v)
                raise _Stop()
            if stt == "unknown":
                info.update(kind="unknown", at=(A, B))
                raise _Stop()
            if stt == "assumed":
                flags["assumed"] += 1
            return v
        try:
            val = ev(t)
        except _Stop:
            return info["kind"], info
        if val == env[x]:
            return "ok", flags
        return "fail", {"value": val, "want": env[x], "assumed": flags["assumed"]}


# ---------------------------------------------------------------- a third, bottom-up evaluator (takeover 2026-11-16)
def _prem_join(prem, env, C, by_in, by_out, U):
    """All extensions of env (clause variable -> ground tree) making every premise S(p, q, h) true, where S holds by
    Raw (h = <p, q>) or by an atom of the current set C.  Ground matching only (gmatch); a premise whose inputs and
    output are both open is postponed, and if every remaining premise is open one variable is enumerated over U."""
    if not prem:
        yield env
        return
    pick = None
    for j, (p, q, h) in enumerate(prem):
        if is_ground(sub(p, env)) and is_ground(sub(q, env)):
            pick = (j, "in")
            break
        if pick is None and is_ground(sub(h, env)):
            pick = (j, "out")
    if pick is None:                                          # everything open: enumerate one variable over U
        v = min(tvars(sub(prem[0][0], env)) | tvars(sub(prem[0][1], env)) | tvars(sub(prem[0][2], env)))
        for t in U:
            e = dict(env)
            e[v] = t
            yield from _prem_join(prem, e, C, by_in, by_out, U)
        return
    j, how = pick
    p, q, h = prem[j]
    rest = prem[:j] + prem[j + 1:]
    if how == "in":
        P, Q = sub(p, env), sub(q, env)
        cands = [(P, Q)] + list(by_in.get((P, Q), ()))      # Raw output, then the outputs of C(P, Q, .)
        for o in cands:
            e = dict(env)
            if gmatch(h, o, e):
                yield from _prem_join(rest, e, C, by_in, by_out, U)
    else:
        H = sub(h, env)
        cands = ([H] if isinstance(H, tuple) else []) + list(by_out.get(H, ()))
        for ab in cands:
            a, b = ab[0], ab[1]
            e = dict(env)
            if gmatch(p, a, e) and gmatch(q, b, e):
                yield from _prem_join(rest, e, C, by_in, by_out, U)


def bounded_lfp(clauses, universe, max_rounds: int = 60):
    """A subset of the true C, computed bottom-up: the least set of atoms C(a, b, o) with a, b, o in U that is closed
    under the clauses when a premise S(p, q, h) counts as true only if h = <p, q> (Raw) or C(p, q, h) is already in the
    set (premise-only variables are found by joins over the set, or enumerated over U).  Every atom found has a
    genuine derivation, so the result is an UNDER-approximation of C on U (derivations through atoms outside U are
    missed).  Independent of Model2: ground matching and joins only, no unification, no SLD search.
    Returns (set of atoms, rounds, complete); complete is False if max_rounds was hit before the fixed point."""
    U = list(universe)
    uset = set(U)
    cls = [_Cl(prem, head) for prem, head in clauses]
    C = set()
    by_in, by_out = {}, {}
    for rnd in range(1, max_rounds + 1):
        new = set()
        for c in cls:
            for a in U:
                e0 = {}
                if not gmatch(c.L, a, e0):
                    continue
                for b in U:
                    env = dict(e0)
                    if not gmatch(c.R, b, env):
                        continue
                    for e in _prem_join(list(c.prem), env, C, by_in, by_out, U):
                        if not is_ground(sub(c.O, e)):                # output variable not determined: enumerate
                            free = sorted(tvars(sub(c.O, e)))
                            outs = [sub(c.O, {**e, **dict(zip(free, vs))})
                                    for vs in itertools.product(U, repeat=len(free))]
                        else:
                            outs = [sub(c.O, e)]
                        for o in outs:
                            if o in uset and (a, b, o) not in C:
                                new.add((a, b, o))
        if not new:
            return C, rnd, True
        C |= new
        for a, b, o in new:
            by_in.setdefault((a, b), set()).add(o)
            by_out.setdefault(o, set()).add((a, b))
    return C, max_rounds, False


def lfp_crosscheck(clauses, n_pairings: int = 2, budget: int = 3000):
    """Compare Model2 with bounded_lfp on every pair (a, b) of trees with <= n_pairings pairings over 2 atoms.
    A DISAGREEMENT is an atom C(a, b, o) of the bounded set (true by construction) that Model2 contradicts: Model2
    says exact/assumed with a value other than o, or two bounded outputs exist and Model2 does not say nonfunc.
    Returns counts and the first disagreements."""
    U = trees_upto(n_pairings)
    C, rounds, complete = bounded_lfp(clauses, U)
    by = {}
    for a, b, o in C:
        by.setdefault((a, b), set()).add(o)
    M = Model2(clauses, budget)
    out = {"universe": len(U), "atoms": len(C), "rounds": rounds, "complete": complete, "pairs_checked": 0,
           "agree": 0, "unknown": 0, "disagree": 0, "examples": []}
    for (a, b), outs in sorted(by.items(), key=repr):
        out["pairs_checked"] += 1
        st, v = M.op(a, b)
        if st == "unknown":
            out["unknown"] += 1
            continue
        good = (st == "nonfunc") if len(outs) > 1 else (st in ("exact", "assumed") and v in outs) or st == "nonfunc"
        if good:
            out["agree"] += 1
        else:
            out["disagree"] += 1
            if len(out["examples"]) < 5:
                out["examples"].append({"a": show_tree(a), "b": show_tree(b), "lfp": sorted(map(show_tree, outs)),
                                        "model2": [st, show_tree(v) if v is not None and st != "nonfunc" else repr(v)]})
    return out


# ---------------------------------------------------------------- assignments
def trees_exact(k, atoms=ATOMS, _memo={}):
    key = (k, atoms)
    if key not in _memo:
        if k == 0:
            _memo[key] = list(atoms)
        else:
            _memo[key] = [(l, r) for i in range(k) for l in trees_exact(i, atoms) for r in trees_exact(k - 1 - i, atoms)]
    return _memo[key]


def trees_upto(n, atoms=ATOMS):
    out = []
    for k in range(n + 1):
        out += trees_exact(k, atoms)
    return out


def exhaustive_depth(nv, cap):
    """Largest n with |trees with <= n pairings over 2 atoms| ** nv <= cap (at least 0)."""
    n = 0
    while n < 6 and len(trees_upto(n + 1)) ** nv <= cap:
        n += 1
    return n


def adversarial_trees(law, clauses, rng, per_clause=24, max_pairings=160):
    """Trees built by instantiating the clause patterns (head inputs, the free pair of the head, the output, the
    premise patterns) and the law's own right side with atoms (level 1) and then with level-1 trees (level 2):
    the head pattern nested into itself and into its own outputs."""
    cls = [_Cl(prem, head) for prem, head in clauses]

    def inst(c, pool):
        th = {v: rng.choice(pool) for v in range(c.k)}
        L, R = sub(c.L, th), sub(c.R, th)
        out = [L, R, (L, R), sub(c.O, th)]
        for p, q, h in c.prem:
            P, Q = sub(p, th), sub(q, th)
            out += [P, Q, (P, Q), sub(h, th)]
        return out
    x, t = law
    nv = 1 + max(tvars(t) | {x})
    lvl0 = list(ATOMS)
    lvl1 = set()
    for c in cls:
        for at in ATOMS:
            lvl1.update(inst(c, [at]))
        for _ in range(per_clause):
            lvl1.update(inst(c, lvl0))
    for _ in range(8):
        e = {v: rng.choice(lvl0) for v in range(nv)}
        lvl1.add(sub(t, e))
        lvl1.add(sub(t[0], e))
        lvl1.add(sub(t[1], e))
    lvl1 = sorted((u for u in lvl1 if pairings(u) <= max_pairings), key=lambda u: (pairings(u), repr(u)))
    pool1 = lvl0 + lvl1
    lvl2 = set()
    for c in cls:
        for _ in range(per_clause):
            lvl2.update(inst(c, pool1))
    for _ in range(8):
        e = {v: rng.choice(pool1) for v in range(nv)}
        lvl2.add(sub(t, e))
    s1_ = set(lvl1)
    lvl2 = sorted((u for u in lvl2 if 0 < pairings(u) <= max_pairings and u not in s1_),
                  key=lambda u: (pairings(u), repr(u)))
    return lvl0, lvl1, lvl2


def adversarial_envs(law, clauses, rng, n_random=300, n_single=40):
    x, t = law
    nv = 1 + max(tvars(t) | {x})
    lvl0, lvl1, lvl2 = adversarial_trees(law, clauses, rng)
    big = lvl1 + lvl2
    if not big:
        return
    for v in range(nv):                                   # one variable adversarial, the others atoms
        picks = big if len(big) <= n_single else rng.sample(big, n_single)
        for u in picks:
            for at in ATOMS:
                e = {w: at for w in range(nv)}
                e[v] = u
                yield e
    for _ in range(n_random):
        e = {}
        for v in range(nv):
            r = rng.random()
            e[v] = rng.choice(lvl0) if r < 0.4 or not lvl1 else (rng.choice(lvl1) if r < 0.75 or not lvl2
                                                                    else rng.choice(lvl2))
        yield e


def minimise(model, law, env):
    """Greedy shrinking of a refuting assignment: replace a variable's tree by a child or an atom while the
    assignment still refutes (fail or nonfunc)."""
    def bad(e):
        return model.eval_law(law, e)[0] in ("fail", "nonfunc")
    env = dict(env)
    changed = True
    while changed:
        changed = False
        for v in sorted(env):
            u = env[v]
            cands = list(ATOMS) + ([u[0], u[1]] if isinstance(u, tuple) else [])
            for c in cands:
                if pairings(c) < pairings(u) or (not isinstance(u, tuple) and c < u):
                    e2 = dict(env)
                    e2[v] = c
                    if bad(e2):
                        env = e2
                        changed = True
                        break
    return env


def test_program(law, clauses, cap=12000, n_random=300, seed=0, budget=3000, deadline=None, stop_at_first=True):
    """Exhaustive small assignments, then adversarial ones.  Returns a dict of counts and the first (minimised)
    refutation.  'refuted' is True iff some assignment gave fail or nonfunc."""
    x, t = law
    nv = 1 + max(tvars(t) | {x})
    M = Model2(clauses, budget)
    out = {"nv": nv, "exh_n": None, "exh": {"ok": 0, "fail": 0, "nonfunc": 0, "unknown": 0},
           "adv": {"ok": 0, "fail": 0, "nonfunc": 0, "unknown": 0}, "assumed_ok": 0, "max_pairings": 0,
           "refuted": False, "cex": None, "timeout": False}

    def run(envs, slot):
        for e in envs:
            if deadline is not None and time.time() > deadline:
                out["timeout"] = True
                return False
            v, d = M.eval_law(law, e)
            out[slot][v] += 1
            if v == "ok" and d.get("assumed"):
                out["assumed_ok"] += 1
            if v in ("fail", "nonfunc"):
                if out["cex"] is None:
                    m = minimise(M, law, e)
                    v2, d2 = M.eval_law(law, m)
                    out["refuted"] = True
                    out["cex"] = {"kind": v2, "env": {LAWNAMES[k]: show_tree(u) for k, u in sorted(m.items())},
                                  "pairings": sum(pairings(u) for u in m.values()),
                                  "detail": {k: (show_tree(w) if not isinstance(w, (int, dict)) and k in ("value", "want")
                                                 else repr(w)) for k, w in d2.items()}}
                if stop_at_first:
                    return False
            else:
                mp_ = max(pairings(u) for u in e.values())
                if mp_ > out["max_pairings"]:
                    out["max_pairings"] = mp_
        return True
    n = exhaustive_depth(nv, cap)
    out["exh_n"] = n
    pool = trees_upto(n)
    go = run(({v: c[v] for v in range(nv)} for c in itertools.product(pool, repeat=nv)), "exh")
    if go:
        run(adversarial_envs(law, clauses, random.Random(seed), n_random), "adv")
    return out


# ---------------------------------------------------------------- mutations
def mutants(clauses, rng, per_kind=2):
    """(kind, clauses) for: drop a premise; swap two variables in the head inputs only; change the output variable
    to another head-input variable."""
    out = []
    drops, swaps, outs = [], [], []
    for ci, (prem, head) in enumerate(clauses):
        for pi in range(len(prem)):
            drops.append((ci, pi))
        hv = sorted(tvars(head[0]) | tvars(head[1]))
        for a, b in itertools.combinations(hv, 2):
            m = {a: b, b: a}
            if (sub(head[0], m), sub(head[1], m)) != (head[0], head[1]):
                swaps.append((ci, a, b))
        if isinstance(head[2], int):
            for w in hv:
                if w != head[2]:
                    outs.append((ci, w))

    def take(xs):
        return xs if len(xs) <= per_kind else rng.sample(xs, per_kind)
    for ci, pi in take(drops):
        c2 = list(clauses)
        prem, head = clauses[ci]
        c2[ci] = (prem[:pi] + prem[pi + 1:], head)
        out.append(("drop_premise", c2))
    for ci, a, b in take(swaps):
        c2 = list(clauses)
        prem, head = clauses[ci]
        m = {a: b, b: a}
        c2[ci] = (prem, (sub(head[0], m), sub(head[1], m), head[2]))
        out.append(("swap_head_vars", c2))
    for ci, w in take(outs):
        c2 = list(clauses)
        prem, head = clauses[ci]
        c2[ci] = (prem, (head[0], head[1], w))
        out.append(("change_output", c2))
    return out


# ---------------------------------------------------------------- cross-validation against clause6.check_law
LAB = Path(__file__).resolve().parents[1]
HANDOFF = LAB.parent / "handoff" / "data"


_FW = []


def firewalled(law_text: str) -> bool:
    """True if the law's duality-class key is in p8.common.firewall_keys() (key comparison only).
    Takeover 2026-11-16: handoff/data/clause_rows*.json contain 9 such classes (INVARIANTS B2: ALPS hard-tier laws
    settled by the phase-6/7 symbolic generator, which are entries of the frozen open list); they are excluded from
    every load and every count."""
    from protected.phase5.terms5 import parse_law
    from p8.common import firewall_keys, key
    if not _FW:
        _FW.append(firewall_keys())
    return key(parse_law(law_text)) in _FW[0]


def load_pairs():
    """Every distinct (law text, program text) of the three NON-TARGET sources, with the list of sources; laws whose
    class key is in p8.common.firewall_keys() are dropped (see firewalled)."""
    from protected.phase5.terms5 import parse_law, dual, show_law
    pairs = {}
    for name in ("clause_rows.json", "clause_rows_patch.json"):
        for r in json.loads((HANDOFF / name).read_text(encoding="utf-8")):
            pairs.setdefault((r["law"], r["program"]), []).append(name)
    masks = json.loads((LAB / "runs8" / "probe" / "triv_masks.json").read_text(encoding="utf-8"))
    for text, v in masks.items():
        if not v:
            continue
        L = parse_law(text)
        if v["orientation"] == "dual":
            L = dual(L)
        pairs.setdefault((show_law(L), v["program"]), []).append("triv_masks.json")
    return [{"law": k[0], "program": k[1], "src": sorted(set(v))} for k, v in sorted(pairs.items())
            if not firewalled(k[0])]


def _trusted(law_text, prog_text, mb, depth):
    """The trusted checker, through its own parsers."""
    from protected.phase5.terms5 import parse_law
    from protected.phase6 import clause6 as C
    from protected.phase6 import clausedsl6 as D
    L = parse_law(law_text)
    t0 = time.time()
    try:
        ok, why = C.check_law(L, D.parse_program(prog_text, D.nvars(L)), max_branches=mb, depth=depth)
    except RecursionError:
        ok, why = False, "recursion"
    return bool(ok), str(why)[:80], round(time.time() - t0, 2), L


def xval_task(args):
    item, n_mut, cap, n_random, mb, mb_mut, budget = args[:7]
    base_light = len(args) > 7 and args[7]
    t0 = time.time()
    law_text, prog_text = item["law"], item["program"]
    rec = {"law": law_text, "program": prog_text, "src": item["src"]}
    ok, why, secs, L = _trusted(law_text, prog_text, mb, 2)
    law2 = parse_law2(law_text)
    rec["law_parse_agree"] = (law2 == L)
    nv = 1 + max(tvars(law2[1]) | {law2[0]})
    clauses, names = parse_program2(prog_text, nv)
    rec["trusted"] = {"ok": ok, "why": why, "secs": secs}
    if base_light:          # mutant runs: the base program is tested fully by the base run (xval_base.jsonl)
        rec["base_light"] = True
        rec["mine"] = test_program(law2, clauses, cap=300, n_random=0, budget=budget, deadline=time.time() + 3)
    else:
        rec["mine"] = test_program(law2, clauses, cap=cap, n_random=n_random, budget=budget,
                                   deadline=time.time() + 20)
    rec["mutants"] = []
    if n_mut:
        rng = random.Random(int(hashlib.sha1((law_text + "|" + prog_text).encode()).hexdigest()[:8], 16))
        for kind, c2 in mutants(clauses, rng, n_mut):
            text2 = show_program2(c2, names)
            mine = test_program(law2, c2, cap=cap, n_random=n_random, budget=budget, deadline=time.time() + 10)
            ok2, why2, secs2, _ = _trusted(law_text, text2, mb_mut, 2)
            rec["mutants"].append({"kind": kind, "program": text2, "trusted": {"ok": ok2, "why": why2, "secs": secs2},
                                   "mine": mine})
    rec["secs"] = round(time.time() - t0, 2)
    return rec


def cmd_xval(a):
    import multiprocessing as mp
    items = load_pairs()
    if a.every > 1:
        items = items[::a.every]
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = set()
    if out.exists():
        for line in out.read_text(encoding="utf-8").splitlines():
            r = json.loads(line)
            done.add((r["law"], r["program"]))
    todo = [it for it in items if (it["law"], it["program"]) not in done]
    print(f"pairs {len(items)} | done {len(done)} | todo {len(todo)}", flush=True)
    t_end = time.time() + a.secs
    jobs = [(it, a.mutants, a.cap, a.random, a.mb, a.mb_mut, a.budget, a.base_light) for it in todo]
    n = 0
    pool = mp.get_context("spawn").Pool(a.workers)
    try:
        it = pool.imap_unordered(xval_task, jobs)
        with out.open("a", encoding="utf-8") as fh:
            while True:
                left = t_end - time.time()
                if left <= 0:
                    break
                try:
                    rec = it.next(timeout=left)
                except StopIteration:
                    break
                except mp.TimeoutError:
                    break
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
                n += 1
    finally:
        pool.terminate()
        pool.join()
    print(f"wrote {n} records; remaining {len(todo) - n}", flush=True)


def summarise(recs):
    s = {"pairs": len(recs), "law_parse_disagree": 0, "trusted_accepts": 0, "trusted_rejects": 0,
         "accepted_and_refuted": [], "accepted_pass": 0, "accepted_with_unknown": 0, "accepted_timeout": 0,
         "rejected_and_refuted": 0, "rejected_pass": 0,
         "assign_exh": 0, "assign_adv": 0, "unknown_assign": 0, "assumed_ok_assign": 0, "max_pairings": 0,
         "exh_n_by_nv": {}, "by_src": {}, "mutants": {}}
    for r in recs:
        m = r["mine"]
        s["law_parse_disagree"] += 0 if r["law_parse_agree"] else 1
        s["assign_exh"] += sum(m["exh"].values())
        s["assign_adv"] += sum(m["adv"].values())
        s["unknown_assign"] += m["exh"]["unknown"] + m["adv"]["unknown"]
        s["assumed_ok_assign"] += m["assumed_ok"]
        s["max_pairings"] = max(s["max_pairings"], m["max_pairings"])
        s["exh_n_by_nv"][str(m["nv"])] = m["exh_n"]
        for src in r["src"]:
            d = s["by_src"].setdefault(src, {"pairs": 0, "trusted_accepts": 0, "refuted": 0})
            d["pairs"] += 1
            d["trusted_accepts"] += 1 if r["trusted"]["ok"] else 0
            d["refuted"] += 1 if m["refuted"] else 0
        if r["trusted"]["ok"]:
            s["trusted_accepts"] += 1
            if m["refuted"]:
                s["accepted_and_refuted"].append({"law": r["law"], "program": r["program"], "cex": m["cex"]})
            else:
                s["accepted_pass"] += 1
                s["accepted_with_unknown"] += 1 if (m["exh"]["unknown"] + m["adv"]["unknown"]) else 0
                s["accepted_timeout"] += 1 if m["timeout"] else 0
        else:
            s["trusted_rejects"] += 1
            if m["refuted"]:
                s["rejected_and_refuted"] += 1
            else:
                s["rejected_pass"] += 1
        for mu in r["mutants"]:
            d = s["mutants"].setdefault(mu["kind"], {"n": 0, "trusted_rejects": 0, "mine_refutes": 0,
                                                     "both_reject": 0, "trusted_accepts_mine_passes": 0,
                                                     "trusted_rejects_mine_passes": 0, "SOUNDNESS_BUG": []})
            d["n"] += 1
            ta, mr = mu["trusted"]["ok"], mu["mine"]["refuted"]
            d["trusted_rejects"] += 0 if ta else 1
            d["mine_refutes"] += 1 if mr else 0
            d["both_reject"] += 1 if (mr and not ta) else 0
            d["trusted_accepts_mine_passes"] += 1 if (ta and not mr) else 0
            d["trusted_rejects_mine_passes"] += 1 if (not ta and not mr) else 0
            if ta and mr:
                d["SOUNDNESS_BUG"].append({"law": r["law"], "program": mu["program"], "cex": mu["mine"]["cex"]})
    return s


def cmd_table(a):
    d = Path(a.dir)
    for name in ("xval_base", "xval_mut"):
        f = d / f"{name}.jsonl"
        if not f.exists():
            continue
        recs = [json.loads(line) for line in f.read_text(encoding="utf-8").splitlines() if line.strip()]
        n_fw = sum(1 for r in recs if firewalled(r["law"]))
        recs = [r for r in recs if not firewalled(r["law"])]       # firewall classes never counted
        s = summarise(recs)
        s["excluded_firewall_records"] = n_fw
        (d / f"{name}_summary.json").write_text(json.dumps(s, indent=1), encoding="utf-8")
        print(f"== {name}: {f}")
        for k, v in s.items():
            if k == "mutants":
                for kind, dd in v.items():
                    print(f"  mutant {kind}: " + ", ".join(f"{kk}={len(vv) if isinstance(vv, list) else vv}"
                                                          for kk, vv in dd.items()))
                    for bug in dd["SOUNDNESS_BUG"]:
                        print("    BUG?", json.dumps(bug))
            elif k == "accepted_and_refuted":
                print(f"  accepted_and_refuted: {len(v)}")
                for bug in v:
                    print("    BUG?", json.dumps(bug))
            else:
                print(f"  {k}: {v}")


def cmd_lfp(a):
    """Model2 against the bottom-up bounded_lfp on the programs of load_pairs() (every --every-th), resumable."""
    items = load_pairs()
    if a.every > 1:
        items = items[::a.every]
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = set()
    if out.exists():
        for line in out.read_text(encoding="utf-8").splitlines():
            r = json.loads(line)
            done.add((r["law"], r["program"]))
    t_end = time.time() + a.secs
    n = 0
    with out.open("a", encoding="utf-8") as fh:
        for it in items:
            if time.time() > t_end:
                break
            if (it["law"], it["program"]) in done:
                continue
            law2 = parse_law2(it["law"])
            nv = 1 + max(tvars(law2[1]) | {law2[0]})
            clauses, _ = parse_program2(it["program"], nv)
            if sum(_Cl(p, h).k for p, h in clauses) > 12 or max(
                    _Cl(p, h).k - len(tvars(h[0]) | tvars(h[1])) for p, h in clauses) > 2:
                rec = {"law": it["law"], "program": it["program"], "skipped": "more than 2 premise-only variables"}
            else:
                t0 = time.time()
                rec = {"law": it["law"], "program": it["program"], **lfp_crosscheck(clauses, a.lfp_n),
                       "secs": round(time.time() - t0, 2)}
            fh.write(json.dumps(rec) + "\n")
            fh.flush()
            n += 1
    print(f"lfp: wrote {n} records", flush=True)


def main(argv=None):
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["xval", "table", "lfp"])
    ap.add_argument("--lfp-n", type=int, default=2, help="lfp: universe = trees with <= n pairings over 2 atoms")
    ap.add_argument("--out", default=str(LAB / "runs8" / "agents" / "clause-check2" / "xval_base.jsonl"))
    ap.add_argument("--dir", default=str(LAB / "runs8" / "agents" / "clause-check2"))
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--secs", type=float, default=100)
    ap.add_argument("--mutants", type=int, default=0, help="mutants per kind (0 = base programs only)")
    ap.add_argument("--every", type=int, default=1, help="take every k-th pair")
    ap.add_argument("--cap", type=int, default=12000, help="max exhaustive assignments per program")
    ap.add_argument("--random", type=int, default=300, help="random adversarial assignments per program")
    ap.add_argument("--mb", type=int, default=5000, help="check_law branch limit, base programs")
    ap.add_argument("--mb-mut", type=int, default=2000, help="check_law branch limit, mutants")
    ap.add_argument("--budget", type=int, default=3000, help="SLD step budget per product")
    ap.add_argument("--base-light", action="store_true", help="xval with mutants: light test of the base program")
    a = ap.parse_args(argv)
    a.workers = min(a.workers, 2)
    a.secs = min(a.secs, 280)        # takeover 2026-11-16: the rule is now 300 s of wall time per command
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
