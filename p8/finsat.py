"""p8/finsat.py -- swarm role A3 (2026-11-20): EXACT search for nontrivial finite models of a magma law.

General machinery (INVARIANTS A1): built, tuned and benchmarked on NON-TARGET laws only (ALPS HAS_FINITE_MODEL and
TRIVIAL laws off the frozen open list, the ten public Austin laws KNOWN_AUSTIN_10, p8.common.dev_laws()); run on
targets only through `cmd_targets` with the settings frozen in FROZEN below.  Nothing in this file mentions a target.
Credit: human-written general machinery (lab agent, swarm role A3), the z3 SAT core (Microsoft Research), the least
number heuristic of SEM/Mace4 (Zhang & Zhang; McCune), Paradox-style flattening (Claessen & Soerensson).

Mathematics
-----------
A law s = t holds in a magma (M, *) iff every ground instance holds.  For |M| = n the question "is there a model with
n >= 2 elements" is a finite constraint problem over the n^2 table cells T(i, j) in [n].

ENGINE 'sat' (CNF + z3's CDCL core).  Boolean c[i][j][v] <=> T(i, j) = v, exactly one v per cell.  Every compound
subterm s = s1*s2 with variable set V(s) gets, unless both children are variables (then its value IS a cell), auxiliary
variables e[s][sigma][v] for the n^|V(s)| assignments sigma of V(s), defined FORWARD only:
    [s1 = a] & [s2 = b] & c[a][b][v]  ->  e[s][sigma][v].
The equation itself at the root: [lhs = v] & [t1 = a] & [t2 = b] -> c[a][b][v]  (lhs a variable: v = sigma(x)).
MONOTONICITY LEMMA: auxiliary variables occur positively only as the conclusion of their own definition, so in any
satisfying assignment the true value of every subterm instance is forced true by induction on the term, and the root
clauses at the true values say that the table is a model (soundness); conversely a model with the auxiliaries set to
the true values satisfies every clause (completeness).  Any further clause that the true assignment of EVERY finite
model satisfies (an implied constraint) keeps both properties.  Large joins use a row (column) function
R[a][sigma2][v] <=> T(a, s2(sigma2)) = v, defined forward and used only negatively, so the lemma still applies.
IMPLIED CONSTRAINTS (valid in every FINITE model; they may fail in infinite ones, which is irrelevant here):
    if the law is x = A*B with x not in A, then for fixed values of the other variables x |-> A*B(x) is the identity,
    so the left translation by every value of A is surjective, hence (finite!) bijective, and x |-> B(x) is a
    bijection; recursing along the path to x while x occurs on one side only gives a list of translations that are
    permutations.  A variable sibling makes every row (column) a permutation; a compound sibling makes the row
    (column) of each value in its image a permutation (indicator variables P_row[a], P_col[b]).
SYMMETRY BREAKING (least number heuristic, static form): cells in layered order q_0 = (0,0), (0,1), (1,0), (1,1),
(0,2), (1,2), (2,0), (2,1), (2,2), ...; then val(q_k) <= 1 + max(layer(q_k), val(q_0..q_{k-1})).  Every model has an
isomorphic copy satisfying it: label elements while walking the cells, a position label being assigned (to any
unlabelled element) when first needed and a value label when the value first appears.

ENGINE 'sem' (own propagation search, independent code, no z3): depth-first search over cells with domains as bit
masks; each ground instance is evaluated as far as the partial table allows and watches the first unknown cell it
needs; when only the root product is unknown its cell is FORCED to the other side's value; when the implied
constraints say all rows (columns) are permutations, Latin propagation (naked and hidden singles); dynamic least
number heuristic: a cell is given values <= 1 + max(element used so far, its own indices).

INDEPENDENT CHECKER `ic_check`: its own tokenizer and shunting-yard parser of the law TEXT, a stack machine over all
n^k assignments; it shares no code with the engines, with protected.phase5 or with p8.finmodel.

What a result means (A2, I5): a table accepted by ic_check (and by p8.finmodel.check_table) is a checker-accepted
nontrivial finite model; it becomes Verified only with a compiled Lean certificate.  'unsat' at size n from an engine
is the bounded fact "no nontrivial model of size n" (from that engine; both engines when they agree), never an
entailment.

CLI (from lab/):  python -m p8.finsat <cmd> ...   (see main()).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import random
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "swarm" / "A3"

# ================================================================================================ independent checker
# Written separately from every engine: own tokenizer, shunting-yard parser, RPN stack machine.

_IC_OPS = ("*", "◇", "⋄")          # '*', the ALPS diamond, the ETP diamond


def _ic_tokens(text: str) -> list:
    toks, i = [], 0
    while i < len(text):
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "()=" or ch in _IC_OPS:
            toks.append("*" if ch in _IC_OPS else ch)
            i += 1
        elif ch.isalpha():
            j = i + 1
            while j < len(text) and text[j].isdigit():
                j += 1
            toks.append(text[i:j])
            i = j
        else:
            raise ValueError(f"ic: bad character {ch!r} in {text!r}")
    return toks


def _ic_rpn(toks: list) -> list:
    """Shunting-yard for one binary left-associative operator; output: names and '*'."""
    out, stack = [], []
    expect_operand = True
    for tk in toks:
        if tk == "(":
            if not expect_operand:
                raise ValueError("ic: '(' after an operand")
            stack.append(tk)
        elif tk == ")":
            if expect_operand:
                raise ValueError("ic: ')' where an operand was expected")
            while stack and stack[-1] != "(":
                out.append(stack.pop())
            if not stack:
                raise ValueError("ic: unbalanced ')'")
            stack.pop()
        elif tk == "*":
            if expect_operand:
                raise ValueError("ic: '*' where an operand was expected")
            while stack and stack[-1] == "*":
                out.append(stack.pop())
            stack.append(tk)
            expect_operand = True
            continue
        else:
            if not expect_operand:
                raise ValueError("ic: two operands in a row")
            out.append(tk)
        expect_operand = tk in ("(", "*")
    if expect_operand:
        raise ValueError("ic: incomplete expression")
    while stack:
        op = stack.pop()
        if op == "(":
            raise ValueError("ic: unbalanced '('")
        out.append(op)
    return out


def ic_parse(text: str):
    """-> (rpn_lhs, rpn_rhs, names) with names in order of first occurrence."""
    toks = _ic_tokens(text)
    if toks.count("=") != 1:
        raise ValueError("ic: need exactly one '='")
    k = toks.index("=")
    left, right = _ic_rpn(toks[:k]), _ic_rpn(toks[k + 1:])
    names = []
    for tk in toks:
        if tk not in ("(", ")", "=", "*") and tk not in names:
            names.append(tk)
    return left, right, names


def _ic_run(rpn, env, tab):
    st = []
    for tk in rpn:
        if tk == "*":
            b = st.pop()
            a = st.pop()
            st.append(tab[a][b])
        else:
            st.append(env[tk])
    return st[0]


def ic_check(text: str, table, max_assign: int = 50_000_000) -> dict:
    """Exact check of the law TEXT in the finite magma `table` (table[i][j] = i*j).  'model' iff the law holds in
    every one of the n^k assignments and n >= 2."""
    left, right, names = ic_parse(text)
    tab = [list(map(int, row)) for row in table]
    n = len(tab)
    if n < 1 or any(len(row) != n for row in tab) or any(v < 0 or v >= n for row in tab for v in row):
        raise ValueError("ic: not a square table over range(n)")
    k = len(names)
    if n ** k > max_assign:
        raise ValueError("ic: too many assignments")
    bad, first = 0, None
    for vals in itertools.product(range(n), repeat=k):
        env = dict(zip(names, vals))
        if _ic_run(left, env, tab) != _ic_run(right, env, tab):
            bad += 1
            if first is None:
                first = dict(env)
    return {"ok": bad == 0, "n": n, "nvars": k, "assignments": n ** k, "violations": bad, "counterexample": first,
            "model": bad == 0 and n >= 2}


def table_sha(table) -> str:
    return hashlib.sha256(json.dumps([[int(v) for v in r] for r in table], separators=(",", ":")).encode()).hexdigest()


# ================================================================================================ law analysis
from protected.phase5.terms5 import (canon, class_key, dual, is_var, mirror, order, parse_law,  # noqa: E402
                                     show, show_law, variables)


def law_of(law):
    return parse_law(law) if isinstance(law, str) else canon(law[0], law[1])


def lvars(t) -> tuple:
    return tuple(sorted(variables(t)))


def all_vars(law) -> tuple:
    return tuple(sorted(variables(law[1], variables(law[0]))))


def implied_translations(law) -> list:
    """Translations that are permutations in every FINITE model of x = t: [('row'|'col', sibling_term), ...].
    Empty unless the law has the shape variable = term with the variable inside the term."""
    lhs, rhs = law
    if not is_var(lhs) or is_var(rhs):
        return []
    x = lhs
    if x not in variables(rhs):
        return []
    out, node = [], rhs
    while not is_var(node):
        a, b = node
        xa, xb = x in variables(a), x in variables(b)
        if xa and xb:
            break
        if xb:
            out.append(("row", a))
            node = b
        else:
            out.append(("col", b))
            node = a
    return out


def path_maps(law) -> list:
    """Subterms B on the path to x (x occurring on one side only above B) such that x |-> B(x, rest) is a bijection
    for every value of the other variables, in every finite model (see implied_translations)."""
    lhs, rhs = law
    if not is_var(lhs) or is_var(rhs) or lhs not in variables(rhs):
        return []
    x, out, node = lhs, [], rhs
    while not is_var(node):
        a, b = node
        xa, xb = x in variables(a), x in variables(b)
        if xa and xb:
            break
        node = b if xb else a
        if not is_var(node):
            out.append(node)
    return out


# ================================================================================================ engine 'sat'

DEFAULT_SAT_OPTS = {"implied": True, "pathmap": False, "lnh": True, "aux_alo": False, "trick": True, "seed": 0,
                    "clause_cap": 8_000_000, "rlimit_rate": 5e6}


class TooLarge(Exception):
    pass


class _CNF:
    def __init__(self, nfirst: int):
        self.nv = nfirst
        self.cl = []

    def new(self, count: int) -> int:
        base = self.nv + 1
        self.nv += count
        return base


def encode_cnf(law, n: int, opts: dict | None = None) -> dict:
    """CNF (list of DIMACS clause strings) whose models are exactly (up to the LNH representative choice) the
    nontrivial size-n models of the law.  Cell variable c(i, j, v) = 1 + (i*n + j)*n + v."""
    o = dict(DEFAULT_SAT_OPTS)
    o.update(opts or {})
    lhs, rhs = law
    cnf = _CNF(n ** 3)
    CL = cnf.cl

    def cell(i, j, v):
        return 1 + (i * n + j) * n + v

    # ---- cells: exactly one value
    for i in range(n):
        for j in range(n):
            b = cell(i, j, 0)
            CL.append(" ".join(str(b + v) for v in range(n)) + " 0")
            for v in range(n):
                for w in range(v + 1, n):
                    CL.append(f"-{b + v} -{b + w} 0")

    # ---- subterms
    info = {}            # term -> dict(kind, vars, base)

    def radix_index(vs, sig):
        r = 0
        for u in vs:
            r = r * n + sig[u]
        return r

    def lits(t, sig):
        """[(value, literal)] for term t under sig (dict var -> value); literal 0 means TRUE."""
        if is_var(t):
            return [(sig[t], 0)]
        inf = info[t]
        if inf["kind"] == "cellref":
            a, b = sig[t[0]], sig[t[1]]
            base = cell(a, b, 0)
            return [(v, base + v) for v in range(n)]
        base = inf["base"] + radix_index(inf["vars"], sig) * n
        return [(v, base + v) for v in range(n)]

    rowfun = {}          # (child term, 'R'|'L') -> base of R[a][sigma2][v] (row a applied to child) or L[b][sigma1][v]

    def define_rowfun(child, side):
        key = (child, side)
        if key in rowfun:
            return rowfun[key]
        vs = lvars(child)
        base = cnf.new(n * n ** len(vs) * n)
        rowfun[key] = base
        for asg in itertools.product(range(n), repeat=len(vs)):
            sig = dict(zip(vs, asg))
            ridx = radix_index(vs, sig)
            for w, lw in lits(child, sig):
                for a in range(n):
                    rb = base + (a * n ** len(vs) + ridx) * n
                    for v in range(n):
                        c = cell(a, w, v) if side == "R" else cell(w, a, v)
                        if lw:
                            CL.append(f"-{lw} -{c} {rb + v} 0")
                        else:
                            CL.append(f"-{c} {rb + v} 0")
        return base

    def cost_direct(t):
        a, b = t
        na = 1 if is_var(a) else n
        nb = 1 if is_var(b) else n
        return n ** len(lvars(t)) * na * nb * n

    def define(t):
        if is_var(t) or t in info:
            return
        a, b = t
        define(a)
        define(b)
        if len(CL) > o["clause_cap"]:
            raise TooLarge(len(CL))
        vs = lvars(t)
        if is_var(a) and is_var(b):
            info[t] = {"kind": "cellref", "vars": vs}
            return
        base = cnf.new(n ** len(vs) * n)
        info[t] = {"kind": "aux", "vars": vs, "base": base}
        choice = "direct"
        if o["trick"] and not is_var(a) and not is_var(b):
            cd = cost_direct(t)
            cr = (0 if (b, "R") in rowfun else n ** len(lvars(b)) * n ** 3) + n ** len(vs) * n * n
            cl_ = (0 if (a, "L") in rowfun else n ** len(lvars(a)) * n ** 3) + n ** len(vs) * n * n
            if min(cr, cl_) < cd:
                choice = "R" if cr <= cl_ else "L"
        info[t]["enc"] = choice
        if choice == "direct":
            for asg in itertools.product(range(n), repeat=len(vs)):
                sig = dict(zip(vs, asg))
                eb = base + radix_index(vs, sig) * n
                la_, lb_ = lits(a, sig), lits(b, sig)
                for va, la in la_:
                    for vb, lb in lb_:
                        cb = cell(va, vb, 0)
                        pre = (f"-{la} " if la else "") + (f"-{lb} " if lb else "")
                        for v in range(n):
                            CL.append(f"{pre}-{cb + v} {eb + v} 0")
        elif choice == "R":
            rb0 = define_rowfun(b, "R")
            vb_ = lvars(b)
            for asg in itertools.product(range(n), repeat=len(vs)):
                sig = dict(zip(vs, asg))
                eb = base + radix_index(vs, sig) * n
                ridx = radix_index(vb_, sig)
                for va, la in lits(a, sig):
                    rb = rb0 + (va * n ** len(vb_) + ridx) * n
                    pre = f"-{la} " if la else ""
                    for v in range(n):
                        CL.append(f"{pre}-{rb + v} {eb + v} 0")
        else:
            lb0 = define_rowfun(a, "L")
            va_ = lvars(a)
            for asg in itertools.product(range(n), repeat=len(vs)):
                sig = dict(zip(vs, asg))
                eb = base + radix_index(vs, sig) * n
                lidx = radix_index(va_, sig)
                for vb, lb in lits(b, sig):
                    rb = lb0 + (vb * n ** len(va_) + lidx) * n
                    pre = f"-{lb} " if lb else ""
                    for v in range(n):
                        CL.append(f"{pre}-{rb + v} {eb + v} 0")

    # ---- the equation
    if is_var(rhs) and not is_var(lhs):
        lhs, rhs = rhs, lhs
    V = all_vars((lhs, rhs))
    if is_var(rhs):
        # x = x is a tautology (every table); x = y forces n = 1: no nontrivial model, so a contradiction
        if lhs != rhs and n >= 2:
            CL.append(f"{cell(0, 0, 0)} 0")
            CL.append(f"-{cell(0, 0, 0)} 0")
    else:
        t1, t2 = rhs
        define(t1)
        define(t2)
        if not is_var(lhs):
            define(lhs)
        if len(CL) > o["clause_cap"]:
            raise TooLarge(len(CL))
        for asg in itertools.product(range(n), repeat=len(V)):
            sig = dict(zip(V, asg))
            Ls = lits(lhs, sig)
            l1, l2 = lits(t1, sig), lits(t2, sig)
            for vv, lv in Ls:
                pv = f"-{lv} " if lv else ""
                for va, la in l1:
                    for vb, lb in l2:
                        pre = pv + (f"-{la} " if la else "") + (f"-{lb} " if lb else "")
                        CL.append(f"{pre}{cell(va, vb, vv)} 0")

    # ---- optional ALO on auxiliaries (implied: every subterm has a value)
    if o["aux_alo"]:
        for t, inf in info.items():
            if inf["kind"] != "aux":
                continue
            for idx in range(n ** len(inf["vars"])):
                b = inf["base"] + idx * n
                CL.append(" ".join(str(b + v) for v in range(n)) + " 0")

    # ---- implied constraints (finite models only)
    nimpl = 0
    if o["implied"]:
        law0 = (lhs, rhs)
        trans = implied_translations(law0)
        allrow = any(k == "row" and is_var(t) for k, t in trans)
        allcol = any(k == "col" and is_var(t) for k, t in trans)
        prow = pcol = None

        def latin(line_cells, guard):
            g = f"-{guard} " if guard else ""
            cnt = 0
            for v in range(n):
                cs = [cell(i, j, v) for (i, j) in line_cells]
                CL.append(g + " ".join(map(str, cs)) + " 0")
                cnt += 1
                for p in range(len(cs)):
                    for q in range(p + 1, len(cs)):
                        CL.append(f"{g}-{cs[p]} -{cs[q]} 0")
                        cnt += 1
            return cnt

        if is_var(lhs) and not is_var(rhs) and lhs in variables(rhs):
            # x = t1*t2: every element is a product (surjectivity of the operation)
            for v in range(n):
                CL.append(" ".join(str(cell(i, j, v)) for i in range(n) for j in range(n)) + " 0")
                nimpl += 1
        if allrow:
            for i in range(n):
                nimpl += latin([(i, j) for j in range(n)], 0)
        if allcol:
            for j in range(n):
                nimpl += latin([(i, j) for i in range(n)], 0)
        for kind, t in trans:
            if is_var(t):
                continue
            if kind == "row" and allrow or kind == "col" and allcol:
                continue
            define(t)
            if kind == "row":
                if prow is None:
                    prow = cnf.new(n)
                    for a in range(n):
                        nimpl += latin([(a, j) for j in range(n)], prow + a)
                P = prow
            else:
                if pcol is None:
                    pcol = cnf.new(n)
                    for b in range(n):
                        nimpl += latin([(i, b) for i in range(n)], pcol + b)
                P = pcol
            vs = lvars(t)
            for asg in itertools.product(range(n), repeat=len(vs)):
                sig = dict(zip(vs, asg))
                for v, lv in lits(t, sig):
                    if lv:
                        CL.append(f"-{lv} {P + v} 0")
                    nimpl += 1
        if o["pathmap"]:
            x = lhs
            for B in path_maps(law0):
                define(B)
                vs = lvars(B)
                rest = [u for u in vs if u != x]
                for asg in itertools.product(range(n), repeat=len(rest)):
                    sig = dict(zip(rest, asg))
                    cols = []
                    for xv in range(n):
                        sig[x] = xv
                        cols.append(dict(lits(B, sig)))
                    for v in range(n):
                        ls = [cols[xv][v] for xv in range(n)]
                        if all(ls):
                            CL.append(" ".join(map(str, ls)) + " 0")
                            nimpl += 1
                            for p in range(n):
                                for q in range(p + 1, n):
                                    CL.append(f"-{ls[p]} -{ls[q]} 0")
                                    nimpl += 1

    # ---- symmetry breaking: static least number heuristic
    if o["lnh"] and n >= 2:
        order_ = []
        for m in range(n):
            order_ += [(i, m) for i in range(m)] + [(m, j) for j in range(m + 1)]
        # W[k][d] <=> max(val(q_0..q_{k-1})) >= d, for k = 1..N-1, d = 1..n-1
        N = len(order_)
        Wb = cnf.new(N * n)

        def W(k, d):
            return Wb + k * n + d

        for k in range(N):
            i, j = order_[k]
            lay = max(i, j)
            # constraint on q_k: value v >= lay + 2 needs W[k][v-1]
            for v in range(lay + 2, n):
                if k == 0:
                    CL.append(f"-{cell(i, j, v)} 0")
                else:
                    CL.append(f"-{cell(i, j, v)} {W(k, v - 1)} 0")
            if k + 1 < N:
                for d in range(1, n):
                    # W[k+1][d] <=> W[k][d] or val(q_k) >= d
                    ge = [cell(i, j, v) for v in range(d, n)]
                    if k == 0:
                        CL.append(f"-{W(k + 1, d)} " + " ".join(map(str, ge)) + " 0")
                    else:
                        CL.append(f"-{W(k + 1, d)} {W(k, d)} " + " ".join(map(str, ge)) + " 0")
                        CL.append(f"-{W(k, d)} {W(k + 1, d)} 0")
                    for c in ge:
                        CL.append(f"-{c} {W(k + 1, d)} 0")
            if k == 0:
                for d in range(1, n):
                    CL.append(f"-{W(0, d)} 0")
    return {"nvars": cnf.nv, "clauses": CL, "n": n, "implied_clauses": nimpl,
            "enc": {show(t): inf.get("enc", inf["kind"]) for t, inf in info.items()}}


def _z3_solve_dimacs(dimacs: str, timeout_s: float, seed: int = 0, rlimit_rate: float = 0.0):
    """dimacs: the CNF as DIMACS text (z3's from_string recognises 'p cnf'; no temporary file, which on this shared
    machine cost up to a minute of wall time per file).  rlimit_rate > 0: a DETERMINISTIC budget of
    timeout_s * rlimit_rate z3 resource units (about 5e6 per CPU-second on this laptop, measured 2026-11-20:
    4.5e6-6.7e6) with a wall-clock safety net of 5 * timeout_s + 10 s; otherwise a wall-clock limit of timeout_s."""
    import z3
    s = z3.Solver()
    if rlimit_rate > 0:
        s.set("rlimit", max(1, int(timeout_s * rlimit_rate)))
        s.set("timeout", max(1, int((5 * timeout_s + 10) * 1000)))
    else:
        s.set("timeout", max(1, int(timeout_s * 1000)))
    s.set("random_seed", seed)
    s.from_string(dimacs)
    r = s.check()
    if r == z3.sat:
        m = s.model()
        true = set()
        for d in m.decls():
            nm = d.name()
            if nm.startswith("k!") and z3.is_true(m[d]):
                true.add(int(nm[2:]))
        return "sat", true
    if r == z3.unsat:
        return "unsat", None
    return "unknown", s.reason_unknown()


def sat_size(law, n: int, timeout_s: float = 60.0, opts: dict | None = None, tmpdir: str | None = None) -> dict:
    """One size: {'n', 'status' sat|unsat|unknown, 'table' (sat), 'secs', 'encode_secs', 'vars', 'clauses'}."""
    law = law_of(law)
    o = dict(DEFAULT_SAT_OPTS)
    o.update(opts or {})
    t0 = time.perf_counter()
    try:
        enc = encode_cnf(law, n, o)
    except TooLarge as e:
        return {"n": n, "status": "too_large", "secs": round(time.perf_counter() - t0, 3), "clauses": e.args[0]}
    dimacs = f"p cnf {enc['nvars']} {len(enc['clauses'])}\n" + "\n".join(enc["clauses"]) + "\n"
    t1 = time.perf_counter()
    rate = o.get("rlimit_rate", 0.0)
    # deterministic budget with rlimit (encoding time not subtracted); otherwise what is left of the wall limit
    status, payload = _z3_solve_dimacs(dimacs, timeout_s if rate > 0 else max(0.05, timeout_s - (t1 - t0)),
                                       o["seed"], rate)
    del dimacs
    t2 = time.perf_counter()
    res = {"n": n, "status": status, "secs": round(t2 - t0, 3), "encode_secs": round(t1 - t0, 3),
           "solve_secs": round(t2 - t1, 3), "vars": enc["nvars"], "clauses": len(enc["clauses"])}
    if status == "sat":
        tab = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                vals = [v for v in range(n) if 1 + (i * n + j) * n + v in payload]
                if len(vals) != 1:
                    raise AssertionError(f"decoding: cell {(i, j)} has values {vals}")
                tab[i][j] = vals[0]
        res["table"] = tab
    elif status == "unknown":
        res["reason"] = str(payload)
    return res


# ================================================================================================ engine 'sem'
# Own propagation search; shares no code with the CNF encoder or z3.

class _Timeout(Exception):
    pass


def sem_size(law, n: int, timeout_s: float = 60.0, latin: bool = True, lnh: bool = True,
             max_nodes: int = 10 ** 12, negprop: bool = True) -> dict:
    """Depth-first search for a size-n model.  {'n', 'status' sat|unsat|unknown, 'table', 'secs', 'nodes'}.
    timeout_s is CPU seconds of this process."""
    law = law_of(law)
    lhs, rhs = law
    t0 = time.perf_counter()
    c0 = time.process_time()
    k = len(all_vars(law))
    nodes, index = [], {}

    def comp(t):
        if is_var(t):
            return -(t + 1)
        if t in index:
            return index[t]
        a, b = comp(t[0]), comp(t[1])
        index[t] = len(nodes)
        nodes.append((a, b))
        return index[t]

    Lref, Rref = comp(lhs), comp(rhs)
    NL = [a for a, _ in nodes]
    NR = [b for _, b in nodes]
    nn = len(nodes)
    NN = n * n
    full = (1 << n) - 1
    T = [-1] * NN
    D = [full] * NN
    trans = implied_translations(law)
    lat_r = latin and any(kd == "row" and is_var(t) for kd, t in trans)
    lat_c = latin and any(kd == "col" and is_var(t) for kd, t in trans)
    rowcnt = [[n] * n for _ in range(n)]
    colcnt = [[n] * n for _ in range(n)]
    insts = list(itertools.product(range(n), repeat=k))
    W = [[] for _ in range(NN)]
    trail = []
    queue = []                    # assigned cells whose consequences are pending
    hidden = []                   # (kind, line, value) whose count dropped to 1
    st = {"mdn": -1, "nodes": 0}

    def evaluate(sig):
        vals = [0] * nn
        block = -1
        for j in range(nn):
            l, r = NL[j], NR[j]
            a = sig[-l - 1] if l < 0 else vals[l]
            b = sig[-r - 1] if r < 0 else vals[r]
            if a < 0 or b < 0:
                vals[j] = -1
                continue
            c = a * n + b
            v = T[c]
            vals[j] = v
            if v < 0 and block < 0:
                block = c
        L = sig[-Lref - 1] if Lref < 0 else vals[Lref]
        R = sig[-Rref - 1] if Rref < 0 else vals[Rref]
        return L, R, block, vals

    def remove_values(c, removed):
        """bookkeeping for values removed from D[c] (Latin counts)."""
        if not (lat_r or lat_c):
            return True
        i, j = divmod(c, n)
        w = 0
        while removed:
            if removed & 1:
                if lat_r:
                    rc = rowcnt[i]
                    rc[w] -= 1
                    if rc[w] == 0:
                        return False
                    if rc[w] == 1:
                        hidden.append((0, i, w))
                if lat_c:
                    cc = colcnt[j]
                    cc[w] -= 1
                    if cc[w] == 0:
                        return False
                    if cc[w] == 1:
                        hidden.append((1, j, w))
            removed >>= 1
            w += 1
        return True

    def restrict(c, newmask):
        old = D[c]
        if newmask == old:
            return True
        if newmask == 0:
            return False
        trail.append((0, c, old))
        D[c] = newmask
        if not remove_values(c, old & ~newmask):
            return False
        if T[c] < 0 and newmask & (newmask - 1) == 0:
            return assign(c, newmask.bit_length() - 1)
        return True

    def assign(c, v):
        if T[c] >= 0:
            return T[c] == v
        if not (D[c] >> v) & 1:
            return False
        T[c] = v
        trail.append((1, c))
        i, j = divmod(c, n)
        m = max(i, j, v)
        if m > st["mdn"]:
            trail.append((3, st["mdn"]))
            st["mdn"] = m
        queue.append(c)
        return restrict(c, 1 << v)

    def process(ii):
        sig = insts[ii]
        L, R, block, vals = evaluate(sig)
        if L >= 0 and R >= 0:
            return L == R
        if L >= 0 or R >= 0:
            ref, want = (Rref, L) if L >= 0 else (Lref, R)
            if ref >= 0:
                l, r = NL[ref], NR[ref]
                a = sig[-l - 1] if l < 0 else vals[l]
                b = sig[-r - 1] if r < 0 else vals[r]
                if a >= 0 and b >= 0:
                    return assign(a * n + b, want)
                if negprop:
                    # one level below the root: T(a, T(p,q)) = want (or T(T(p,q), b) = want) filters D(p,q)
                    child, known, side = (r, a, 0) if a >= 0 else (l, b, 1)
                    if known >= 0 and child >= 0:
                        p_, q_ = NL[child], NR[child]
                        pv = sig[-p_ - 1] if p_ < 0 else vals[p_]
                        qv = sig[-q_ - 1] if q_ < 0 else vals[q_]
                        if pv >= 0 and qv >= 0:
                            cpq = pv * n + qv
                            allowed = 0
                            if side == 0:
                                base = known * n
                                for w in range(n):
                                    if (D[base + w] >> want) & 1:
                                        allowed |= 1 << w
                            else:
                                for w in range(n):
                                    if (D[w * n + known] >> want) & 1:
                                        allowed |= 1 << w
                            if not restrict(cpq, D[cpq] & allowed):
                                return False
        W[block].append(ii)
        trail.append((2, block))
        return True

    def propagate():
        while queue or hidden:
            if hidden:
                kind, line, w = hidden.pop()
                if kind == 0:
                    cells = [line * n + j for j in range(n)]
                else:
                    cells = [i * n + line for i in range(n)]
                pos = [c for c in cells if (D[c] >> w) & 1]
                if not pos:
                    return False
                if len(pos) == 1 and T[pos[0]] < 0:
                    if not assign(pos[0], w):
                        return False
                continue
            c = queue.pop()
            v = T[c]
            i, j = divmod(c, n)
            bit = 1 << v
            if lat_r:
                for jj in range(n):
                    cc = i * n + jj
                    if cc != c and D[cc] & bit:
                        if not restrict(cc, D[cc] & ~bit):
                            return False
            if lat_c:
                for ii_ in range(n):
                    cc = ii_ * n + j
                    if cc != c and D[cc] & bit:
                        if not restrict(cc, D[cc] & ~bit):
                            return False
            wl = W[c]
            for q in range(len(wl)):
                if not process(wl[q]):
                    return False
        return True

    def undo(mark):
        while len(trail) > mark:
            e = trail.pop()
            typ = e[0]
            if typ == 0:
                c, old = e[1], e[2]
                removed = old & ~D[c]
                D[c] = old
                if lat_r or lat_c:
                    i, j = divmod(c, n)
                    w = 0
                    while removed:
                        if removed & 1:
                            if lat_r:
                                rowcnt[i][w] += 1
                            if lat_c:
                                colcnt[j][w] += 1
                        removed >>= 1
                        w += 1
            elif typ == 1:
                T[e[1]] = -1
            elif typ == 2:
                W[e[1]].pop()
            else:
                st["mdn"] = e[1]
        queue.clear()
        hidden.clear()

    def choose():
        lim = n - 1 if not lnh else min(n - 1, st["mdn"] + 1)
        best, bsz = -1, n + 1
        for i in range(lim + 1):
            base = i * n
            for j in range(lim + 1):
                c = base + j
                if T[c] < 0:
                    sz = D[c].bit_count()
                    if sz < bsz:
                        best, bsz = c, sz
                        if sz <= 2:
                            return best
        if best < 0 and lim < n - 1:
            for c in range(NN):
                if T[c] < 0:
                    return c
        return best

    def dfs():
        st["nodes"] += 1
        if st["nodes"] > max_nodes or (st["nodes"] & 255) == 0 and time.process_time() - c0 > timeout_s:
            raise _Timeout
        c = choose()
        if c < 0:
            return True
        i, j = divmod(c, n)
        top = n - 1 if not lnh else min(n - 1, max(st["mdn"], i, j) + 1)
        dom = D[c]
        for v in range(top + 1):
            if not (dom >> v) & 1:
                continue
            mark = len(trail)
            if assign(c, v) and propagate() and dfs():
                return True
            undo(mark)
        return False

    status = "unsat"
    try:
        ok = True
        for ii in range(len(insts)):
            if not process(ii):
                ok = False
                break
        ok = ok and propagate()
        if ok and dfs():
            status = "sat"
    except _Timeout:
        status = "unknown"
    res = {"n": n, "status": status, "secs": round(time.perf_counter() - t0, 3), "nodes": st["nodes"],
           "latin_rows": lat_r, "latin_cols": lat_c}
    if status == "sat":
        if any(v < 0 for v in T):
            raise AssertionError("sem: incomplete table at a solution")
        res["table"] = [T[i * n:(i + 1) * n] for i in range(n)]
    return res


# ================================================================================================ drivers

def verify_model(text: str, table) -> dict:
    """Independent checker + the lab's existing numpy checker (p8.finmodel.check_table) + the transpose against the
    dual law.  'accepted' iff all three accept and n >= 2."""
    from p8 import finmodel as F
    ic = ic_check(text, table)
    fm = F.check_table(table, text)
    tr = [list(r) for r in zip(*table)]
    du = ic_check(show_law(dual(parse_law(text))), tr)
    return {"ic": ic["model"], "finmodel": bool(fm["model"]), "dual_transpose": du["model"],
            "accepted": bool(ic["model"] and fm["model"] and du["model"]), "n": len(table),
            "sha256": table_sha(table)}


def hunt(text: str, nmin: int = 2, nmax: int = 8, engine: str = "sat", size_timeout: float = 60.0,
         total_timeout: float = 600.0, opts: dict | None = None, stop_at_first: bool = True) -> dict:
    """Sizes nmin..nmax in increasing order with one engine.  Returns per-size results, the first model (verified),
    and 'unsat_upto' = the largest m such that every size nmin..m was reported unsat (the bounded fact)."""
    law = law_of(text)
    t0 = time.perf_counter()
    c0 = time.process_time()             # budgets are CPU seconds (the machine is shared; wall time is not a budget)
    sizes, first, unsat_upto, stop = [], None, None, None
    for n in range(nmin, nmax + 1):
        # every size gets the same budget (deterministic with rlimit); a size starts only if it fits in the law budget
        if (time.process_time() - c0) + size_timeout > total_timeout:
            stop = "total_timeout"
            break
        tl = size_timeout
        if engine == "sat":
            r = sat_size(law, n, tl, opts)
        else:
            o = opts or {}
            r = sem_size(law, n, tl, latin=o.get("implied", True), lnh=o.get("lnh", True))
        row = {q: r.get(q) for q in ("n", "status", "secs", "nodes", "vars", "clauses", "encode_secs")
               if r.get(q) is not None}
        if r["status"] == "sat":
            v = verify_model(text, r["table"])
            row["verify"] = v
            if first is None:
                first = {"n": n, "table": r["table"], "verify": v}
        sizes.append(row)
        if r["status"] == "unsat" and (unsat_upto == n - 1 or (unsat_upto is None and n == nmin)):
            unsat_upto = n
        if r["status"] != "unsat" and r["status"] != "sat":
            stop = r["status"]                      # 'unknown' (time limit) or 'too_large' (clause cap)
            break
        if r["status"] == "sat" and stop_at_first:
            break
    return {"law": text, "engine": engine, "sizes": sizes, "first_model": first, "unsat_upto": unsat_upto,
            "stop": stop, "secs": round(time.perf_counter() - t0, 3), "hunt_cpu": round(time.process_time() - c0, 3)}


# ================================================================================================ data sets

def heldout(text: str) -> bool:
    """Swarm HELD-OUT rule: sha256(str(class_key(law)))[0] in '0123'."""
    return hashlib.sha256(str(class_key(parse_law(text))).encode()).hexdigest()[0] in "0123"


_EXCL = None


def excluded_keys() -> set:
    """Classes never used for development: p8.common.firewall_keys() (frozen open list, listed order-five laws except
    KNOWN_AUSTIN_10, ladder units) and every ALPS class labelled NO_FINITE_MODEL, OPEN or AUSTIN_PROVEN."""
    global _EXCL
    if _EXCL is None:
        from p8.common import firewall_keys
        bad = set(firewall_keys())
        rows = json.load(open(LAB / "runs8" / "alps_status.json", encoding="utf-8"))["rows"]
        bad |= {str(class_key(parse_law(r["law"]))) for r in rows
                if r["status"] in ("NO_FINITE_MODEL", "OPEN", "AUSTIN_PROVEN")}
        _EXCL = bad
    return _EXCL


def dev_set(name: str) -> list:
    """[(id, law text)] of a NON-TARGET development set, one law per duality class, in a fixed order.
    pos: ALPS HAS_FINITE_MODEL; triv: ALPS TRIVIAL; austin: KNOWN_AUSTIN_10 (public, allowed); dev: dev_laws()."""
    from protected.phase5.record5 import KNOWN_AUSTIN_10
    if name == "austin":
        return [(f"KA{k}", t) for k, t in sorted(KNOWN_AUSTIN_10.items())]
    bad = excluded_keys()
    if name in ("pos", "triv"):
        st = "HAS_FINITE_MODEL" if name == "pos" else "TRIVIAL"
        rows = json.load(open(LAB / "runs8" / "alps_status.json", encoding="utf-8"))["rows"]
        texts = sorted({r["law"] for r in rows if r["status"] == st}, key=lambda s: hashlib.sha1(s.encode()).hexdigest())
        prefix = "P" if name == "pos" else "T"
    elif name == "dev":
        from p8.common import dev_laws
        texts = [t for _, t in dev_laws()]
        prefix = "D"
    else:
        raise ValueError(name)
    out, seen = [], set()
    for t in texts:
        kk = str(class_key(parse_law(t)))
        if kk in bad or kk in seen:
            continue
        seen.add(kk)
        out.append((f"{prefix}{len(out):04d}", t))
    return out


def _load(path) -> list:
    p = Path(path)
    if not p.exists():
        return []
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def _sha_file(p) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def _now() -> str:
    return time.strftime("%Y-%m-%d %H:%M:%S")


def _on_ac() -> bool:
    from p8.common import on_ac
    return on_ac()


# ================================================================================================ commands

def cmd_bench(a):
    """Resumable benchmark of one engine on one development set."""
    laws = dev_set(a.set)
    if a.split != "all":
        laws = [(i, t) for i, t in laws if heldout(t) == (a.split == "heldout")]
    if a.limit:
        laws = laws[:a.limit]
    opts = json.loads(a.opts) if a.opts else {}
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {r["id"] for r in _load(out)}
    prov = out.with_suffix(".prov.json")
    if not prov.exists():
        prov.write_text(json.dumps({"cmd": "bench", "set": a.set, "split": a.split, "limit": a.limit,
                                    "engine": a.engine, "opts": opts, "nmin": a.nmin, "nmax": a.nmax,
                                    "size_timeout": a.size_timeout, "total_timeout": a.total_timeout,
                                    "started": _now(), "code_sha256": _sha_file(__file__),
                                    "laws": len(laws)}, indent=1))
    t0 = time.time()
    with open(out, "a", encoding="utf-8") as f:
        for lid, text in laws:
            if lid in done:
                continue
            if a.budget and time.time() - t0 > a.budget:
                print("budget reached; run again to resume", flush=True)
                break
            if not _on_ac():
                print("on battery: stopping (resumable)", flush=True)
                return 2
            c0 = time.process_time()
            r = hunt(text, a.nmin, a.nmax, a.engine, a.size_timeout, a.total_timeout, opts)
            r.update({"id": lid, "set": a.set, "heldout": heldout(text), "opts": opts,
                      "cpu": round(time.process_time() - c0, 3)})
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
            f.flush()
            fm = r["first_model"]
            print(lid, r["engine"], "first", fm["n"] if fm else None, "unsat_upto", r["unsat_upto"], "stop", r["stop"],
                  "secs", r["secs"], flush=True)
    return 0


def cmd_finmodel(a):
    """The lab's existing portfolio p8.finmodel.find_model on the same laws (comparison arm)."""
    from p8 import finmodel as F
    laws = dev_set(a.set)
    if a.split != "all":
        laws = [(i, t) for i, t in laws if heldout(t) == (a.split == "heldout")]
    if a.limit:
        laws = laws[:a.limit]
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {r["id"] for r in _load(out)}
    t0 = time.time()
    with open(out, "a", encoding="utf-8") as f:
        for lid, text in laws:
            if lid in done:
                continue
            if a.budget and time.time() - t0 > a.budget:
                print("budget reached; run again to resume", flush=True)
                break
            t1 = time.perf_counter()
            r = F.find_model(text, sls_secs=a.sls_secs, max_n=30)
            row = {"id": lid, "law": text, "set": a.set, "heldout": heldout(text), "found": r is not None,
                   "n": r["n"] if r else None, "method": r["method"] if r else None,
                   "secs": round(time.perf_counter() - t1, 3), "sls_secs": a.sls_secs,
                   "code_sha256": _sha_file(LAB / "p8" / "finmodel.py")}
            if r:
                row["ic"] = ic_check(text, r["table"])["model"]
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
            f.flush()
            print(lid, row["found"], row["n"], row["method"], row["secs"], flush=True)
    return 0


ABLATIONS = {
    "base": {},
    "no_implied": {"implied": False},
    "no_lnh": {"lnh": False},
    "no_trick": {"trick": False},
    "pathmap": {"pathmap": True},
    "aux_alo": {"aux_alo": True},
}


def cmd_ablate(a):
    """Each option variant on the TRAIN split (never held-out laws): statuses must agree; times are compared."""
    sets = []
    for name, lim in (("pos", a.limit), ("austin", 0), ("triv", a.limit // 2)):
        laws = [(i, t) for i, t in dev_set(name) if not heldout(t)]
        sets += laws[:lim] if lim else laws
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {(r["id"], r["variant"]) for r in _load(out)}
    with open(out, "a", encoding="utf-8") as f:
        for lid, text in sets:
            for var, opt in ABLATIONS.items():
                if (lid, var) in done:
                    continue
                c0 = time.process_time()
                r = hunt(text, 2, a.nmax, "sat", a.size_timeout, a.total_timeout, opt)
                row = {"id": lid, "variant": var, "law": text, "first_n": r["first_model"]["n"] if r["first_model"] else None,
                       "unsat_upto": r["unsat_upto"], "stop": r["stop"], "secs": r["secs"],
                       "cpu": round(time.process_time() - c0, 3),
                       "sizes": [(s["n"], s["status"], s["secs"]) for s in r["sizes"]],
                       "accepted": bool(r["first_model"] and r["first_model"]["verify"]["accepted"])}
                f.write(json.dumps(row, ensure_ascii=False) + "\n")
                f.flush()
            print(lid, flush=True)
    return 0


def cmd_crosscheck(a):
    """Engine 'sem' against engine 'sat' size by size (independent code), and both against exhaustive enumeration
    (p8.finmodel.exhaustive) at sizes 2 and 3."""
    from p8 import finmodel as F
    sets = []
    for name in a.sets.split(","):
        laws = dev_set(name)
        if a.split != "all":
            laws = [(i, t) for i, t in laws if heldout(t) == (a.split == "heldout")]
        sets += laws[:a.limit] if a.limit else laws
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {r["id"] for r in _load(out)}
    t0 = time.time()
    with open(out, "a", encoding="utf-8") as f:
        for lid, text in sets:
            if lid in done:
                continue
            if a.budget and time.time() - t0 > a.budget:
                print("budget reached; run again to resume", flush=True)
                break
            row = {"id": lid, "law": text, "sizes": []}
            for n in range(2, a.nmax + 1):
                s1 = sat_size(text, n, a.size_timeout)
                s2 = sem_size(text, n, a.size_timeout)
                ent = {"n": n, "sat": s1["status"], "sem": s2["status"], "sat_secs": s1["secs"],
                       "sem_secs": s2["secs"], "sem_nodes": s2["nodes"]}
                for nm, r in (("sat", s1), ("sem", s2)):
                    if r["status"] == "sat":
                        ent[nm + "_ic"] = ic_check(text, r["table"])["model"]
                if n <= 3:
                    ent["exhaustive_models"] = len(F.exhaustive(text, n))
                row["sizes"].append(ent)
                if s1["status"] == "sat" and s2["status"] == "sat":
                    break
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
            f.flush()
            print(lid, [(e["n"], e["sat"][:3], e["sem"][:3]) for e in row["sizes"]], flush=True)
    return 0


# ================================================================================================ targets (frozen)
# The settings below are fixed BEFORE any target is touched (A1).  `freeze` writes them, with the sha256 of the engine
# section of this file, to runs8/swarm/A3/targets/frozen_settings.json; `targets` refuses to run if the engine section
# changed since the freeze.

TDIR = OUT / "targets"
ENGINE_END_MARK = "# " + "=" * 96 + " data sets"


def engine_sha() -> str:
    """sha256 of this file up to the data-set section (checker, encoder, both engines, verify_model, hunt)."""
    txt = Path(__file__).read_text(encoding="utf-8")
    i = txt.index(ENGINE_END_MARK)
    return hashlib.sha256(txt[:i].encode("utf-8")).hexdigest()


FROZEN = {
    "version": 3,                # v2 = v1 with the CNF passed to z3 as a string (I/O only; settings identical)
    # v3 = v2 plus the 'open_deep' stage (a later session: it needs about 11 x 600 CPU-s); engine unchanged
    "open_deep": {"nmax": 14, "size_timeout": 300.0, "law_cpu_cap": 600.0},
    # chosen on the TRAIN split (runs8/swarm/A3/ablate_train.jsonl): every option on except pathmap and aux_alo
    "sat_opts": {"implied": True, "pathmap": False, "lnh": True, "aux_alo": False, "trick": True, "seed": 0,
                 "clause_cap": 8_000_000, "rlimit_rate": 5e6},
    # budgets in CPU seconds (z3: rlimit = seconds * rlimit_rate, deterministic); a size starts only if it fits
    "open": {"nmin": 2, "nmax": 14, "size_timeout": 60.0, "law_cpu_cap": 75.0},
    "open_sem": {"nmin": 2, "nmax": 6, "size_timeout": 20.0, "law_cpu_cap": 25.0},
    "hard": {"nmin": 2, "nmax": 9, "size_timeout": 5.0},
    "session_cpu_cap": 1500.0,
}


def target_lists() -> dict:
    """The candidate laws on record (ids and law texts only; programs are not read).
    open: accepted rows of runs8/clause/open_probe.jsonl and the ALPS-OPEN rows of runs8/clause/r10_s0_vet.jsonl;
    hard: accepted H rows of runs8/sweep/clause.jsonl and runs8/sweep/budget_probe.jsonl and the H rows of
    runs8/clause/r10_s0_vet.jsonl.  Law texts are cross-checked against runs8/sets/open_all.json and the frozen open
    list (research/hunt_open_list.json, sha256 checked by p8.common.open_list)."""
    from p8.common import open_list
    oall = json.load(open(LAB / "runs8" / "sets" / "open_all.json", encoding="utf-8"))["laws"]
    hl = {e["id"]: e["law"] for e in open_list()["entries"]}
    src = {"open_probe": LAB / "runs8" / "clause" / "open_probe.jsonl",
           "vet": LAB / "runs8" / "clause" / "r10_s0_vet.jsonl",
           "clause": LAB / "runs8" / "sweep" / "clause.jsonl",
           "budget": LAB / "runs8" / "sweep" / "budget_probe.jsonl"}
    opn, hard, issues = {}, {}, []

    def add(d, i, law, ref):
        if ref is not None and str(class_key(parse_law(law))) != str(class_key(parse_law(ref))):
            issues.append({"id": i, "row_law": law, "reference_law": ref})
        d.setdefault(i, law)

    for r in _load(src["open_probe"]):
        if r.get("accepted"):
            i = r["id"].split(":")[-1]
            add(opn, i, r.get("law") or oall[i], oall.get(i))
    for r in _load(src["vet"]):
        i = r["id"].split(":")[-1]
        if i.startswith("O"):
            add(opn, i, r["law"], oall.get(i))
        elif i.startswith("H"):
            add(hard, i, r["law"], hl.get(i))
    for name in ("clause", "budget"):
        for r in _load(src[name]):
            if r.get("accepted") and r["id"].startswith("H"):
                add(hard, r["id"], r.get("law") or hl[r["id"]], hl.get(r["id"]))
    return {"open": sorted(opn.items()), "hard": sorted(hard.items()), "issues": issues,
            "sources": {k: {"path": str(p.relative_to(LAB)).replace("\\", "/"), "sha256": _sha_file(p)}
                        for k, p in src.items()}}


def _ledger_used(session: str) -> float:
    return sum(r["cpu"] for r in _load(TDIR / "cpu_ledger.jsonl") if r.get("session") == session)


def _ledger_add(session: str, stage: str, lid: str, cpu: float):
    with open(TDIR / "cpu_ledger.jsonl", "a", encoding="utf-8") as f:
        f.write(json.dumps({"session": session, "stage": stage, "id": lid, "cpu": round(cpu, 3), "at": _now()}) + "\n")


def cmd_freeze(a):
    TDIR.mkdir(parents=True, exist_ok=True)
    p = TDIR / f"frozen_settings_v{FROZEN['version']}.json"
    if p.exists():
        print("already frozen:", p)
        return 1
    rec = {"frozen_at": _now(), "settings": FROZEN, "engine_sha256": engine_sha(),
           "file_sha256_at_freeze": _sha_file(__file__), "note": a.note}
    p.write_text(json.dumps(rec, indent=1), encoding="utf-8")
    print(json.dumps(rec, indent=1))
    return 0


def _frozen(version: int) -> dict:
    rec = json.loads((TDIR / f"frozen_settings_v{version}.json").read_text(encoding="utf-8"))
    if rec["engine_sha256"] != engine_sha():
        raise SystemExit("the engine section changed since the freeze: write a new freeze version first")
    return rec


def cmd_targets(a):
    """Frozen run on targets.  Stage 'open': per law a SAT hunt (sizes increasing until the first model or the first
    size that runs out of time), then the SEM cross-check on small sizes.  Stage 'hard': level by level (every law at
    size n before any law at size n+1).  Every unit of work is charged to the CPU ledger; nothing starts past the
    session cap.  Resumable."""
    rec = _frozen(a.version)
    S_ = rec["settings"]
    TDIR.mkdir(parents=True, exist_ok=True)
    if not _on_ac():
        print("on battery: not starting")
        return 2
    tl = target_lists()
    inp = TDIR / f"inputs_{a.stage}.json"
    if not inp.exists():
        inp.write_text(json.dumps({"written": _now(), "stage": a.stage, "laws": tl[a.stage.split("-")[0]],
                                   "issues": tl["issues"],
                                   "sources": tl["sources"], "frozen": rec}, ensure_ascii=False, indent=1),
                       encoding="utf-8")
    cap = a.cpu_cap if a.cpu_cap else S_["session_cpu_cap"]
    used = _ledger_used(a.session)
    print(f"session {a.session}: {used:.1f} of {cap:.1f} CPU-s used; {len(tl[a.stage.split('-')[0]])} laws in "
          f"stage {a.stage}", flush=True)
    if a.stage == "open-deep":
        # continue each ALPS-OPEN law above its v2 bounded fact with the larger frozen budgets
        P = S_["open_deep"]
        prev = {r["id"]: r for r in _load(TDIR / "open_sat.jsonl")}
        out = TDIR / "open_deep_sat.jsonl"
        done = {r["id"] for r in _load(out)}
        for lid, text in tl["open"]:
            if lid in done or lid not in prev or prev[lid]["first_model"]:
                continue
            start = (prev[lid]["unsat_upto"] or 1) + 1
            if _ledger_used(a.session) + P["law_cpu_cap"] > cap:
                print("session CPU cap reached; resumable", flush=True)
                return 0
            if not _on_ac():
                print("on battery: stopping (resumable)", flush=True)
                return 2
            c0 = time.process_time()
            r = hunt(text, start, P["nmax"], "sat", P["size_timeout"], P["law_cpu_cap"], S_["sat_opts"])
            cpu = time.process_time() - c0
            r.update({"id": lid, "stage": "open-deep", "start_n": start, "cpu": round(cpu, 3), "at": _now(),
                      "frozen_version": a.version, "engine_sha256": rec["engine_sha256"]})
            with open(out, "a", encoding="utf-8") as f:
                f.write(json.dumps(r, ensure_ascii=False) + "\n")
            _ledger_add(a.session, "open-deep", lid, cpu)
            fm = r["first_model"]
            print(lid, "MODEL n=%d" % fm["n"] if fm else "no model", "unsat from", start, "to", r["unsat_upto"],
                  "stop", r["stop"], "cpu", round(cpu, 1), flush=True)
        return 0
    if a.stage == "open":
        P, Q = S_["open"], S_["open_sem"]
        outp, outq = TDIR / "open_sat.jsonl", TDIR / "open_sem.jsonl"
        done_p = {r["id"] for r in _load(outp)}
        done_q = {r["id"] for r in _load(outq)}
        for lid, text in tl["open"]:
            for eng, prm, out, done in (("sat", P, outp, done_p), ("sem", Q, outq, done_q)):
                if lid in done:
                    continue
                if _ledger_used(a.session) + prm["law_cpu_cap"] > cap:
                    print("session CPU cap reached; resumable", flush=True)
                    return 0
                c0 = time.process_time()
                r = hunt(text, prm["nmin"], prm["nmax"], eng, prm["size_timeout"], prm["law_cpu_cap"],
                         S_["sat_opts"] if eng == "sat" else {})
                cpu = time.process_time() - c0
                r.update({"id": lid, "stage": "open", "cpu": round(cpu, 3), "at": _now(),
                          "frozen_version": a.version, "engine_sha256": rec["engine_sha256"]})
                with open(out, "a", encoding="utf-8") as f:
                    f.write(json.dumps(r, ensure_ascii=False) + "\n")
                _ledger_add(a.session, "open-" + eng, lid, cpu)
                fm = r["first_model"]
                print(lid, eng, "MODEL n=%d" % fm["n"] if fm else "no model", "unsat_upto", r["unsat_upto"],
                      "stop", r["stop"], "cpu", round(cpu, 1), flush=True)
        return 0
    # stage hard: level by level
    P = S_["hard"]
    out = TDIR / "hard_sat.jsonl"
    rows = _load(out)
    status = {}
    for r in rows:
        status[(r["id"], r["n"])] = r["status"]
    used_now = [_ledger_used(a.session)]            # running total (the ledger is read once, then appended)
    for n in range(P["nmin"], P["nmax"] + 1):
        todo = []
        for lid, text in tl["hard"]:
            if (lid, n) in status:
                continue
            if any(status.get((lid, m)) == "sat" for m in range(P["nmin"], n)):
                continue
            if n > P["nmin"] and status.get((lid, n - 1)) != "unsat":
                continue
            todo.append((lid, text))
        if not todo:
            continue
        print(f"level n={n}: {len(todo)} laws", flush=True)
        with open(out, "a", encoding="utf-8") as f:
            for lid, text in todo:
                if used_now[0] + P["size_timeout"] > cap:
                    print("session CPU cap reached; resumable", flush=True)
                    return 0
                if not _on_ac():
                    print("on battery: stopping (resumable)", flush=True)
                    return 2
                c0 = time.process_time()
                r = sat_size(text, n, P["size_timeout"], S_["sat_opts"])
                cpu = time.process_time() - c0
                row = {"id": lid, "law": text, "n": n, "status": r["status"], "secs": r["secs"], "cpu": round(cpu, 3),
                       "at": _now(), "frozen_version": a.version}
                if r["status"] == "sat":
                    row["table"] = r["table"]
                    row["verify"] = verify_model(text, r["table"])
                    print("!!! MODEL FOUND for an H candidate:", lid, n, row["verify"], flush=True)
                status[(lid, n)] = r["status"]
                f.write(json.dumps(row, ensure_ascii=False) + "\n")
                f.flush()
                _ledger_add(a.session, "hard", f"{lid}@{n}", cpu)
                used_now[0] += cpu
    return 0


def _read_law_file(path) -> list:
    """[(id, law)] from a .json ({id: law} or {id: {'law': ..}} or [{'id', 'law'}] or {'laws': ...}) or .jsonl file
    (rows with 'law' and optionally 'id')."""
    p = Path(path)
    if p.suffix == ".jsonl":
        rows = _load(p)
        return [(str(r.get("id", i)), r["law"]) for i, r in enumerate(rows) if r.get("law")]
    d = json.loads(p.read_text(encoding="utf-8"))
    if isinstance(d, dict) and "laws" in d:
        d = d["laws"]
    if isinstance(d, dict):
        return [(str(k), v if isinstance(v, str) else v["law"]) for k, v in d.items()]
    return [(str(r.get("id", i)), r["law"]) for i, r in enumerate(d)]


def cmd_hunt(a):
    """The FROZEN hunter on any law file, e.g. the laws another role claims to have only trivial finite models
    (purpose (b): a model found here refutes such a claim).  CPU is charged to the target ledger when --target is
    given (laws of the open list or ALPS-OPEN laws are targets)."""
    rec = _frozen(a.version)
    S_ = rec["settings"]
    laws = _read_law_file(a.laws)
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    done = {r["id"] for r in _load(out)}
    cap = S_["session_cpu_cap"]
    for lid, text in laws:
        if lid in done:
            continue
        if a.target and _ledger_used(a.session) + a.law_cpu_cap > cap:
            print("session CPU cap reached; resumable", flush=True)
            return 0
        c0 = time.process_time()
        r = hunt(text, 2, a.nmax, "sat", a.size_timeout, a.law_cpu_cap, S_["sat_opts"])
        cpu = time.process_time() - c0
        r.update({"id": lid, "cpu": round(cpu, 3), "at": _now(), "frozen_version": a.version,
                  "source": str(a.laws)})
        with open(out, "a", encoding="utf-8") as f:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
        if a.target:
            TDIR.mkdir(parents=True, exist_ok=True)
            _ledger_add(a.session, "hunt", lid, cpu)
        fm = r["first_model"]
        print(lid, "MODEL n=%d" % fm["n"] if fm else "no model", "unsat_upto", r["unsat_upto"], "stop", r["stop"],
              flush=True)
    return 0


# ================================================================================================ Lean certificates

def cmd_lean(a):
    """Core Lean 4 certificate (p8.finmodel.lean_certificate: table as a numeral, law and two distinct elements by
    `decide +kernel`) for every model in the input jsonl (fields 'table' or 'first_model'), compiled here; records
    ok, axioms, sha256 and seconds."""
    from p8 import finmodel as F
    outdir = Path(a.out_dir)
    if not outdir.is_absolute():
        outdir = LAB / outdir
    outdir.mkdir(parents=True, exist_ok=True)
    res = outdir / "lean_results.jsonl"
    done = {(r["src_id"], r["n"]) for r in _load(res)}
    lookup = dict(_read_law_file(a.laws_from)) if a.laws_from else {}
    k = 0
    for r in _load(a.inp):
        tab = r.get("table") or (r.get("first_model") or {}).get("table")
        if not tab:
            continue
        lid = r.get("id", "?")
        n = len(tab)
        if (lid, n) in done:
            continue
        if a.limit and k >= a.limit:
            break
        text = r.get("law") or lookup.get(lid)
        if not text:
            continue
        v = verify_model(text, tab)
        if not v["accepted"]:
            print(lid, n, "table REJECTED by the checkers; no certificate", v, flush=True)
            continue
        k += 1
        src = F.lean_certificate(tab, text, kernel=True)
        fn = outdir / f"{lid}_n{n}.lean"
        fn.write_text(src, encoding="utf-8")
        c = F.lean_compile(str(fn), timeout=a.timeout)
        row = {"src_id": lid, "law": text, "n": n, "nvars": len(all_vars(law_of(text))), "ok": c["ok"],
               "axioms": c["axioms"], "sha256": c["sha256"], "secs": c["secs"], "timed_out": c["timed_out"],
               "file": str(fn.relative_to(LAB)).replace("\\", "/"), "table_sha256": table_sha(tab), "at": _now()}
        with open(res, "a", encoding="utf-8") as f:
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
        print(lid, n, "ok" if c["ok"] else "FAILED", c["secs"], c["axioms"], flush=True)
    return 0


# ================================================================================================ summary

def _stats(v):
    v = sorted(v)
    if not v:
        return None
    return {"n": len(v), "median": v[len(v) // 2], "mean": round(sum(v) / len(v), 3), "max": v[-1]}


def cmd_summary(a):
    """Every number of the report, computed from the stored files."""
    S_ = {"written": _now()}
    # --- positives: our engine vs finmodel, held-out split
    for tag in a.tags.split(","):
        ours = {r["id"]: r for r in _load(OUT / f"bench_{tag}.jsonl")}
        if not ours:
            continue
        ent = {"laws": len(ours)}
        found = {i: r["first_model"]["n"] for i, r in ours.items() if r["first_model"]}
        ent["found"] = len(found)
        ent["accepted_all_three_checkers"] = sum(1 for r in ours.values()
                                                 if r["first_model"] and r["first_model"]["verify"]["accepted"])
        ent["size_hist"] = {str(k): sum(1 for v in found.values() if v == k) for k in sorted(set(found.values()))}
        ent["stop_hist"] = {}
        for r in ours.values():
            s = str(r["stop"])
            ent["stop_hist"][s] = ent["stop_hist"].get(s, 0) + 1
        ent["unsat_upto_hist_no_model"] = {}
        for r in ours.values():
            if not r["first_model"]:
                s = str(r["unsat_upto"])
                ent["unsat_upto_hist_no_model"][s] = ent["unsat_upto_hist_no_model"].get(s, 0) + 1
        per = {}
        for r in ours.values():
            for s in r["sizes"]:
                per.setdefault((s["n"], s["status"]), []).append(s["secs"])
        ent["secs_by_size_status"] = {f"{n}:{st}": _stats(v) for (n, st), v in sorted(per.items())}
        ent["law_secs"] = _stats([r["secs"] for r in ours.values()])
        fm = {r["id"]: r for r in _load(OUT / f"finmodel_{tag}.jsonl")}
        if fm:
            both = [i for i in ours if i in fm]
            ent["finmodel_compared_laws"] = len(both)
            ent["finmodel_found"] = sum(1 for i in both if fm[i]["found"])
            ent["finmodel_found_n_le_nmax"] = sum(1 for i in both if fm[i]["found"] and fm[i]["n"] <= a.nmax)
            ent["ours_only"] = sorted(i for i in both if i in found and not fm[i]["found"])
            ent["finmodel_only"] = sorted(i for i in both if fm[i]["found"] and i not in found)
            ent["finmodel_only_sizes"] = {i: fm[i]["n"] for i in ent["finmodel_only"]}
            ent["union_found"] = sum(1 for i in both if i in found or fm[i]["found"])
            # completeness check: a model of size m <= nmax known from finmodel => ours must have first_n <= m
            viol = [i for i in both if fm[i]["found"] and fm[i]["n"] <= a.nmax and ours[i]["unsat_upto"] is not None
                    and ours[i]["unsat_upto"] >= fm[i]["n"]]
            ent["completeness_violations"] = viol
            ent["smaller_model_than_finmodel"] = sum(1 for i in both if i in found and fm[i]["found"]
                                                     and found[i] < fm[i]["n"])
            ent["finmodel_secs"] = _stats([fm[i]["secs"] for i in both])
            ent["finmodel_method_hist"] = {}
            for i in both:
                m = (fm[i]["method"] or "none").split(":")[0]
                ent["finmodel_method_hist"][m] = ent["finmodel_method_hist"].get(m, 0) + 1
        S_[tag] = ent
    # --- cross-check
    cc = _load(OUT / "crosscheck.jsonl")
    if cc:
        pairs = [(r["id"], e) for r in cc for e in r["sizes"]]
        both = [(i, e) for i, e in pairs if e["sat"] in ("sat", "unsat") and e["sem"] in ("sat", "unsat")]
        S_["crosscheck"] = {"laws": len(cc), "law_sizes": len(pairs), "both_decided": len(both),
                            "agree": sum(1 for _, e in both if e["sat"] == e["sem"]),
                            "disagree": [(i, e["n"]) for i, e in both if e["sat"] != e["sem"]],
                            "sem_unknown": sum(1 for _, e in pairs if e["sem"] == "unknown"),
                            "exhaustive_checked": sum(1 for _, e in pairs if "exhaustive_models" in e),
                            "exhaustive_disagree": [(i, e["n"]) for i, e in pairs if "exhaustive_models" in e and
                                                    (e["sat"] == "sat") != (e["exhaustive_models"] > 0)
                                                    and e["sat"] != "unknown"],
                            "models_ic_rejected": sum(1 for _, e in pairs for q in ("sat_ic", "sem_ic")
                                                      if q in e and not e[q])}
    # --- ablation
    ab = _load(OUT / "ablate_train.jsonl")
    if ab:
        base = {r["id"]: r for r in ab if r["variant"] == "base"}
        var = {}
        for r in ab:
            v = var.setdefault(r["variant"], {"laws": 0, "secs": 0.0, "cpu": 0.0, "found": 0, "stops": 0,
                                              "disagree_first_n": [], "deeper_unsat": 0, "shallower_unsat": 0})
            v["laws"] += 1
            v["secs"] = round(v["secs"] + r["secs"], 3)
            v["cpu"] = round(v["cpu"] + r["cpu"], 3)
            v["found"] += r["first_n"] is not None
            v["stops"] += r["stop"] is not None
            b = base.get(r["id"])
            if b and r["stop"] is None and b["stop"] is None and r["first_n"] != b["first_n"]:
                v["disagree_first_n"].append(r["id"])
            if b and (r["unsat_upto"] or 0) > (b["unsat_upto"] or 0):
                v["deeper_unsat"] += 1
            if b and (r["unsat_upto"] or 0) < (b["unsat_upto"] or 0):
                v["shallower_unsat"] += 1
        S_["ablation"] = var
    # --- targets
    op = _load(TDIR / "open_sat.jsonl")
    if op:
        oq = {r["id"]: r for r in _load(TDIR / "open_sem.jsonl")}
        S_["targets_open"] = [{"id": r["id"], "law": r["law"], "sat_first_model_n": r["first_model"]["n"]
                               if r["first_model"] else None, "sat_unsat_upto": r["unsat_upto"], "sat_stop": r["stop"],
                               "sat_cpu": r["cpu"], "sat_last_sizes": [(s["n"], s["status"], s["secs"])
                                                                       for s in r["sizes"][-3:]],
                               "sem_unsat_upto": oq[r["id"]]["unsat_upto"] if r["id"] in oq else None,
                               "sem_first_model_n": oq[r["id"]]["first_model"]["n"]
                               if r["id"] in oq and oq[r["id"]]["first_model"] else None}
                              for r in op]
    hd = _load(TDIR / "hard_sat.jsonl")
    if hd:
        best = {}
        for r in hd:
            b = best.setdefault(r["id"], {"unsat": [], "sat": None, "other": []})
            if r["status"] == "unsat":
                b["unsat"].append(r["n"])
            elif r["status"] == "sat":
                b["sat"] = r["n"]
            else:
                b["other"].append((r["n"], r["status"]))
        upto = {}
        for i, b in best.items():
            m, s = 1, set(b["unsat"])
            while m + 1 in s:
                m += 1
            upto[i] = m
        hist = {}
        for v in upto.values():
            hist[str(v)] = hist.get(str(v), 0) + 1
        S_["targets_hard"] = {"laws_touched": len(best), "models_found": sorted(i for i, b in best.items() if b["sat"]),
                              "unsat_upto_hist": hist,
                              "unknown_or_too_large": sum(1 for b in best.values() if b["other"]),
                              "rows": len(hd), "cpu": round(sum(r["cpu"] for r in hd), 1)}
    led = _load(TDIR / "cpu_ledger.jsonl")
    if led:
        S_["cpu_ledger"] = {}
        for r in led:
            S_["cpu_ledger"][r["session"]] = round(S_["cpu_ledger"].get(r["session"], 0.0) + r["cpu"], 1)
    lr = _load(OUT / "lean" / "lean_results.jsonl") + _load(TDIR / "lean" / "lean_results.jsonl")
    if lr:
        S_["lean"] = [{q: r[q] for q in ("src_id", "n", "nvars", "ok", "axioms", "secs", "sha256")} for r in lr]
    (OUT / "summary.json").write_text(json.dumps(S_, indent=1, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(S_, indent=1, ensure_ascii=True))
    return 0


def cmd_tables(a):
    """Markdown tables for the report, computed from the stored files (runs8/swarm/A3/tables.md)."""
    L = []
    rows_open = {r["id"]: r for r in _load(TDIR / "open_sat.jsonl")}
    rows_sem = {r["id"]: r for r in _load(TDIR / "open_sem.jsonl")}
    if rows_open:
        L += ["### ALPS-OPEN laws with clause models (frozen v%s)" % next(iter(rows_open.values()))["frozen_version"],
              "", "| id | law | sat: model | sat: no model of size <= | sat: stopped | sat CPU s | largest sizes "
              "(n, status, wall s) | sem: no model of size <= | sem: model |", "|---|---|---|---|---|---|---|---|---|"]
        for i in sorted(rows_open):
            r = rows_open[i]
            q = rows_sem.get(i)
            fm = r["first_model"]
            L.append("| %s | `%s` | %s | %s | %s | %.1f | %s | %s | %s |" % (
                i, r["law"], ("n=%d (%s)" % (fm["n"], "accepted" if fm["verify"]["accepted"] else "REJECTED"))
                if fm else "none", r["unsat_upto"], r["stop"] or "nmax", r["cpu"],
                ", ".join("(%d, %s, %.1f)" % (s["n"], s["status"], s["secs"]) for s in r["sizes"][-2:]),
                q["unsat_upto"] if q else "-", ("n=%d" % q["first_model"]["n"]) if q and q["first_model"] else
                ("none" if q else "-")))
        L.append("")
    hd = _load(TDIR / "hard_sat.jsonl")
    if hd:
        best = {}
        for r in hd:
            best.setdefault(r["id"], []).append(r)
        upto, found, other = {}, [], 0
        for i, rs in best.items():
            un = {r["n"] for r in rs if r["status"] == "unsat"}
            m = 1
            while m + 1 in un:
                m += 1
            upto[i] = m
            if any(r["status"] == "sat" for r in rs):
                found.append(i)
            if any(r["status"] not in ("sat", "unsat") for r in rs):
                other += 1
        L += ["### H candidates (ALPS: no nontrivial finite model)", "",
              "| laws touched | models found | laws with a size out of budget | CPU s |", "|---|---|---|---|",
              "| %d | %d %s | %d | %.1f |" % (len(best), len(found), ("(" + ", ".join(sorted(found)) + ")") if found
                                            else "", other, sum(r["cpu"] for r in hd)), "",
              "| no model of size <= m, m = | laws |", "|---|---|"]
        for m in sorted(set(upto.values())):
            L.append("| %d | %d |" % (m, sum(1 for v in upto.values() if v == m)))
        L.append("")
    for tag, title in (("pos_heldout", "ALPS HAS_FINITE_MODEL, held-out split"), ("austin", "KNOWN_AUSTIN_10"),
                       ("triv_heldout", "ALPS TRIVIAL, held-out split"), ("dev_heldout", "dev_laws, held-out split")):
        rows = _load(OUT / f"bench_{tag}.jsonl")
        if not rows:
            continue
        prov = json.loads((OUT / f"bench_{tag}.prov.json").read_text(encoding="utf-8"))
        found = [r for r in rows if r["first_model"]]
        acc = sum(1 for r in found if r["first_model"]["verify"]["accepted"])
        L += [f"### {title}: engine sat, sizes {prov['nmin']}..{prov['nmax']}, {prov['size_timeout']} CPU-s per size, "
              f"{prov['total_timeout']} CPU-s per law", "",
              "| laws | model found | accepted by all three checkers | no model, stopped by budget | no model, all "
              "sizes unsat | CPU s total | wall s total |", "|---|---|---|---|---|---|---|",
              "| %d | %d | %d | %d | %d | %.1f | %.1f |" % (
                  len(rows), len(found), acc, sum(1 for r in rows if not r["first_model"] and r["stop"]),
                  sum(1 for r in rows if not r["first_model"] and not r["stop"]), sum(r["cpu"] for r in rows),
                  sum(r["secs"] for r in rows)), ""]
        if found:
            L += ["| smallest model size | laws | median wall s (whole hunt) | max wall s |", "|---|---|---|---|"]
            for m in sorted({r["first_model"]["n"] for r in found}):
                v = sorted(r["secs"] for r in found if r["first_model"]["n"] == m)
                L.append("| %d | %d | %.2f | %.2f |" % (m, len(v), v[len(v) // 2], v[-1]))
            L.append("")
        nf = [r for r in rows if not r["first_model"]]
        if nf:
            L += ["| no model: largest m with every size 2..m unsat | laws |", "|---|---|"]
            for m in sorted({r["unsat_upto"] or 0 for r in nf}):
                L.append("| %d | %d |" % (m, sum(1 for r in nf if (r["unsat_upto"] or 0) == m)))
            L.append("")
        fm = {r["id"]: r for r in _load(OUT / f"finmodel_{tag}.jsonl")}
        if fm:
            ours = {r["id"]: r for r in rows}
            both = sorted(i for i in ours if i in fm)
            fo = {i for i in both if ours[i]["first_model"]}
            ff = {i for i in both if fm[i]["found"]}
            L += [f"Comparison with `p8.finmodel.find_model` (exhaustive 2-3, affine Z_2..Z_30 and GF(4,8,9), SLS 4..8) "
                  f"on the {len(both)} laws both arms ran:", "",
                  "| arm | models found | only this arm | wall s total |", "|---|---|---|---|",
                  "| finsat sat (sizes <= %d) | %d | %d | %.1f |" % (prov["nmax"], len(fo), len(fo - ff),
                                                                  sum(ours[i]["secs"] for i in both)),
                  "| finmodel portfolio | %d | %d | %.1f |" % (len(ff), len(ff - fo), sum(fm[i]["secs"] for i in both)),
                  ""]
            only = sorted(ff - fo)
            if only:
                L.append("finmodel-only laws and their model sizes: " + ", ".join(f"{i} (n={fm[i]['n']}, "
                                                                                   f"{fm[i]['method']})" for i in only))
                L.append("")
            viol = [i for i in both if fm[i]["found"] and fm[i]["n"] <= prov["nmax"] and
                    (ours[i]["unsat_upto"] or 0) >= fm[i]["n"]]
            L.append(f"Completeness check (finmodel model of size m <= {prov['nmax']} but finsat reports every size "
                     f"<= m unsat): {len(viol)} violations {viol}.")
            L.append("")
    cc = _load(OUT / "crosscheck.jsonl") + _load(OUT / "crosscheck2.jsonl")
    if cc:
        pairs = [e for r in cc for e in r["sizes"]]
        both = [e for e in pairs if e["sat"] in ("sat", "unsat") and e["sem"] in ("sat", "unsat")]
        ex = [e for e in pairs if "exhaustive_models" in e and e["sat"] in ("sat", "unsat")]
        L += ["### Cross-check of the two independent engines (and exhaustive enumeration at n <= 3)", "",
              "| file | laws | law-sizes | both decided | agree | sem out of budget | exhaustive checks | "
              "exhaustive agree |", "|---|---|---|---|---|---|---|---|"]
        for fn in ("crosscheck.jsonl", "crosscheck2.jsonl"):
            rr = _load(OUT / fn)
            if not rr:
                continue
            pp = [e for r in rr for e in r["sizes"]]
            bb = [e for e in pp if e["sat"] in ("sat", "unsat") and e["sem"] in ("sat", "unsat")]
            xx = [e for e in pp if "exhaustive_models" in e and e["sat"] in ("sat", "unsat")]
            L.append("| %s | %d | %d | %d | %d | %d | %d | %d |" % (
                fn, len(rr), len(pp), len(bb), sum(1 for e in bb if e["sat"] == e["sem"]),
                sum(1 for e in pp if e["sem"] == "unknown"), len(xx),
                sum(1 for e in xx if (e["sat"] == "sat") == (e["exhaustive_models"] > 0))))
        L.append("")
    lr = _load(OUT / "lean" / "lean_results.jsonl") + _load(TDIR / "lean" / "lean_results.jsonl")
    if lr:
        L += ["### Lean 4 kernel certificates of finite models (core Lean, `decide +kernel`)", "",
              "| source | n | variables | ok | axioms | wall s | sha256 (first 16) |", "|---|---|---|---|---|---|---|"]
        for r in lr:
            L.append("| %s | %d | %d | %s | %s | %.1f | %s |" % (r["src_id"], r["n"], r["nvars"], r["ok"],
                                                                 r["axioms"], r["secs"], r["sha256"][:16]))
        L.append("")
    txt = "\n".join(L)
    (OUT / "tables.md").write_text(txt, encoding="utf-8")
    print(txt.encode("ascii", "replace").decode())
    return 0


def _extra_parsers(sub):
    sub.add_parser("tables")
    z = sub.add_parser("freeze")
    z.add_argument("--note", default="")
    t = sub.add_parser("targets")
    t.add_argument("--stage", choices=["open", "hard", "open-deep"], required=True)
    t.add_argument("--version", type=int, default=2)
    t.add_argument("--session", default="2026-11-20")
    t.add_argument("--cpu-cap", dest="cpu_cap", type=float, default=0.0)
    lp = sub.add_parser("lean")
    lp.add_argument("--inp", required=True)
    lp.add_argument("--out-dir", dest="out_dir", required=True)
    lp.add_argument("--limit", type=int, default=0)
    lp.add_argument("--timeout", type=float, default=300.0)
    lp.add_argument("--laws-from", dest="laws_from", default="",
                    help="law texts by id for input rows without a 'law' field (e.g. runs8/sets/open_all.json)")
    s = sub.add_parser("summary")
    s.add_argument("--tags", default="pos_heldout,austin,triv_heldout,dev_heldout")
    s.add_argument("--nmax", type=int, default=10)
    h = sub.add_parser("hunt")
    h.add_argument("--laws", required=True)
    h.add_argument("--out", required=True)
    h.add_argument("--nmax", type=int, default=10)
    h.add_argument("--size-timeout", dest="size_timeout", type=float, default=30.0)
    h.add_argument("--law-cpu-cap", dest="law_cpu_cap", type=float, default=60.0)
    h.add_argument("--target", action="store_true", help="charge CPU to the target ledger (target laws)")
    h.add_argument("--session", default="2026-11-20")
    h.add_argument("--version", type=int, default=2)


# ================================================================================================ CLI

def main(argv=None):
    ap = argparse.ArgumentParser(description="exact finite-model hunter (swarm role A3)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("bench")
    b.add_argument("--set", default="pos")
    b.add_argument("--split", default="heldout", choices=["train", "heldout", "all"])
    b.add_argument("--limit", type=int, default=0)
    b.add_argument("--engine", default="sat", choices=["sat", "sem"])
    b.add_argument("--opts", default="")
    b.add_argument("--nmin", type=int, default=2)
    b.add_argument("--nmax", type=int, default=10)
    b.add_argument("--size-timeout", dest="size_timeout", type=float, default=30.0)
    b.add_argument("--total-timeout", dest="total_timeout", type=float, default=120.0)
    b.add_argument("--budget", type=float, default=0.0)
    b.add_argument("--out", required=True)
    f = sub.add_parser("finmodel")
    f.add_argument("--set", default="pos")
    f.add_argument("--split", default="heldout", choices=["train", "heldout", "all"])
    f.add_argument("--limit", type=int, default=0)
    f.add_argument("--sls-secs", dest="sls_secs", type=float, default=1.2)
    f.add_argument("--budget", type=float, default=0.0)
    f.add_argument("--out", required=True)
    x = sub.add_parser("ablate")
    x.add_argument("--limit", type=int, default=30)
    x.add_argument("--nmax", type=int, default=8)
    x.add_argument("--size-timeout", dest="size_timeout", type=float, default=20.0)
    x.add_argument("--total-timeout", dest="total_timeout", type=float, default=60.0)
    x.add_argument("--out", required=True)
    c = sub.add_parser("crosscheck")
    c.add_argument("--sets", default="pos,austin,triv")
    c.add_argument("--split", default="all", choices=["train", "heldout", "all"])
    c.add_argument("--limit", type=int, default=20)
    c.add_argument("--nmax", type=int, default=5)
    c.add_argument("--size-timeout", dest="size_timeout", type=float, default=20.0)
    c.add_argument("--budget", type=float, default=0.0)
    c.add_argument("--out", required=True)
    for extra in EXTRA_PARSERS:
        extra(sub)
    a = ap.parse_args(argv)
    # Normal priority on purpose: with 20 agents at about 90 % CPU, a below-normal process (p8.common.low_priority)
    # got about 1 % of a core (2026-11-20 13:19: 0.28 CPU-s in 75 s of wall time).  Our own process only.
    return COMMANDS[a.cmd](a)


EXTRA_PARSERS = [_extra_parsers]
COMMANDS = {"bench": cmd_bench, "finmodel": cmd_finmodel, "ablate": cmd_ablate, "crosscheck": cmd_crosscheck,
            "freeze": cmd_freeze, "targets": cmd_targets, "lean": cmd_lean, "summary": cmd_summary,
            "hunt": cmd_hunt, "tables": cmd_tables}


if __name__ == "__main__":
    sys.exit(main() or 0)
