"""p8/finmodel.py -- the FINITE side: exact checker, model searcher and Lean certificates for finite magmas.

General machinery, built and tested on NON-TARGET laws only (INVARIANTS A1): nothing here is tailored to a target.

  (1) check_table(table, law)        exact check of a finite magma table against a law (numpy), with nontriviality;
      check_table_slow(table, law)   the same in plain Python, written independently (second checker, A2).
  (2) searchers for nontrivial finite models of a law
      exhaustive(law, n)             every table of size n = 2 or 3;
      sls(law, n, ...)               stochastic local search on tables (cost = number of violated assignments,
                                     focused moves on the cells a violated assignment uses, tabu list, restarts);
      affine_models(law, ring)       x*y = a x + b y + c over a finite commutative ring: Z_n (ring_zn) or
                                     GF(4), GF(8), GF(9) (ring_gf); exact by comparing coefficients;
      structured_search(law)         the affine family over Z_2..Z_30 and the three fields;
      direct_product(t1, t2)         the product of two models (a model again, of size n1*n2).
  (3) lean_certificate(table, law)   a core Lean 4 file: the table as a function on Fin n, the law and two distinct
                                     elements by `decide`; lean_compile(path) runs Lean on it.
  (4) serendipity(tables, laws)      INVARIANTS A6 hook: every (table, law) pair in which the table is a nontrivial
                                     model of the law, confirmed by BOTH checkers (fast numpy + independent plain
                                     Python).  A later run passes the frozen list of finite-side open entries as
                                     `laws`; it is never run here on a target (rule A1).
      excluded_keys()                class keys that a development run must skip: p8.common.firewall_keys() plus the
                                     classes of ALPS's NO_FINITE_MODEL and OPEN rows (status labels only).

A law is a text 'x = T' (operation * or the ALPS diamond) or a pair of terms5 terms.  A table is an n x n list
(or array) with table[i][j] = i*j, entries in range(n).  A "nontrivial model" is a model with n >= 2.
Bounded searches that find nothing are bounded facts (I5), never proofs that no finite model exists.

Command line (from lab/):  python -m p8.finmodel eval|lean-scale|lean-pos|summary|serendipity  --out <dir>
Credit (A1): human-written general machinery (lab agents 'finite-machinery', 2026-11-13, completed 2026-11-16).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import random
import subprocess
import sys
import time

import numpy as np

from protected.phase5.terms5 import NAMES, canon, is_var, order, parse_law, show_law, variables

LEAN = ["C:/Users/dimen/.elan/bin/lean.exe", "+leanprover/lean4:v4.35.0"]
GF_SPECS = {4: (2, 2, (1, 1)), 8: (2, 3, (1, 1, 0)), 9: (3, 2, (1, 0))}   # q: (p, m, low coefficients of t^m + ...)


# ----------------------------------------------------------------------------------------------- basics

def as_law(law):
    """Text or pair of terms -> canonical law (variables 0..k-1 in order of first occurrence)."""
    if isinstance(law, str):
        return parse_law(law)
    return canon(law[0], law[1])


def n_vars(law) -> int:
    return len(variables(law[1], variables(law[0])))


def as_table(table) -> np.ndarray:
    T = np.asarray(table)
    if T.ndim != 2 or T.shape[0] != T.shape[1] or T.shape[0] < 1:
        raise ValueError("table must be a square n x n array, n >= 1")
    if not np.issubdtype(T.dtype, np.integer):
        raise ValueError("table entries must be integers")
    n = T.shape[0]
    if T.min() < 0 or T.max() >= n:
        raise ValueError("table entries must lie in range(n)")
    return T.astype(np.intp)


def _ev(term, TT, M, n, k, fixed):
    """Value of term for every table of the stack TT (m, n, n) and every assignment: broadcast shape (m, n, ..., n)."""
    if is_var(term):
        if term in fixed:
            return np.full((1,) * (k + 1), fixed[term], dtype=np.intp)
        sh = [1] * (k + 1)
        sh[term + 1] = n
        return np.arange(n, dtype=np.intp).reshape(sh)
    return TT[M, _ev(term[0], TT, M, n, k, fixed), _ev(term[1], TT, M, n, k, fixed)]


def _neq(law, TT, n, k, fixed=None):
    """Bool array (m, n, ..., n) (axis of size 1 for a fixed variable): True where the law is violated."""
    fixed = fixed or {}
    m = TT.shape[0]
    M = np.arange(m, dtype=np.intp).reshape((m,) + (1,) * k)
    L = _ev(law[0], TT, M, n, k, fixed)
    R = _ev(law[1], TT, M, n, k, fixed)
    shape = (m,) + tuple(1 if v in fixed else n for v in range(k))
    return np.broadcast_to(L != R, shape)


def violations(law, TT) -> np.ndarray:
    """Number of violated assignments for each table of the stack TT (m, n, n)."""
    law = as_law(law)
    TT = np.asarray(TT, dtype=np.intp)
    n, k = TT.shape[1], n_vars(law)
    return np.count_nonzero(_neq(law, TT, n, k).reshape(TT.shape[0], -1), axis=1)


# ----------------------------------------------------------------------------------------------- (1) checkers

def check_table(table, law, cap: int = 2_000_000) -> dict:
    """Exact check: every one of the n^k assignments.  'model' is True iff the law holds and n >= 2."""
    law = as_law(law)
    T = as_table(table)
    n, k = T.shape[0], n_vars(law)
    f = 0
    while f < k and n ** (k - f) > cap:
        f += 1                                   # fix the first f variables in an outer loop to bound memory
    bad, cex = 0, None
    TT = T[None]
    for vals in itertools.product(range(n), repeat=f):
        neq = _neq(law, TT, n, k, dict(zip(range(f), vals)))[0]
        c = int(np.count_nonzero(neq))
        if c and cex is None:
            idx = np.argwhere(neq)[0]
            cex = tuple(vals) + tuple(int(i) for i in idx[f:])
        bad += c
    return {"ok": bad == 0, "n": n, "nvars": k, "assignments": n ** k, "violations": bad, "counterexample": cex,
            "nontrivial": n >= 2, "model": bad == 0 and n >= 2}


def check_table_slow(table, law) -> int:
    """Independent plain-Python checker: the number of violated assignments (0 = the law holds)."""
    law = as_law(law)
    tab = [[int(v) for v in row] for row in table]
    n, k = len(tab), n_vars(law)
    if any(len(row) != n for row in tab) or any(not 0 <= v < n for row in tab for v in row):
        raise ValueError("bad table")

    def ev(t, asg):
        return asg[t] if is_var(t) else tab[ev(t[0], asg)][ev(t[1], asg)]

    return sum(1 for asg in itertools.product(range(n), repeat=k) if ev(law[0], asg) != ev(law[1], asg))


# ----------------------------------------------------------------------------------------------- (2a) exhaustive

def all_tables(n: int) -> np.ndarray:
    if n not in (1, 2, 3):
        raise ValueError("exhaustive enumeration is for n <= 3 (n = 4 has 4^16 tables)")
    idx = np.indices((n,) * (n * n))
    return idx.reshape(n * n, -1).T.reshape(-1, n, n).astype(np.intp)


def _collapse(t):
    return 0 if is_var(t) else (_collapse(t[0]), _collapse(t[1]))


def exhaustive(law, n: int) -> list:
    """Every table of size n (2 or 3) that satisfies the law, as lists.  Exact and complete for that size."""
    law = as_law(law)
    k = n_vars(law)
    TT = all_tables(n)
    diag = (_collapse(law[0]), _collapse(law[1]))            # all variables equal: a cheap necessary condition
    TT = TT[np.count_nonzero(_neq(diag, TT, n, 1).reshape(len(TT), -1), axis=1) == 0]
    out = []
    chunk = max(1, 2_000_000 // n ** k)
    for i in range(0, len(TT), chunk):
        part = TT[i:i + chunk]
        v = np.count_nonzero(_neq(law, part, n, k).reshape(len(part), -1), axis=1)
        out.extend(t.tolist() for t in part[v == 0])
    return out


# ----------------------------------------------------------------------------------------------- (2b) local search

def _trace(term, T, asg, cells):
    if is_var(term):
        return int(asg[term])
    a = _trace(term[0], T, asg, cells)
    b = _trace(term[1], T, asg, cells)
    cells.add((a, b))
    return int(T[a, b])


def sls(law, n: int, seed: int = 0, time_limit: float = 1.0, max_steps: int = 10 ** 9, tabu_len: int | None = None,
        noise: float = 0.05, stall: int | None = None, assign_cap: int = 300_000) -> dict:
    """Stochastic local search for a table of size n satisfying the law.

    State: a table.  Cost: the number of violated assignments (exact, all n^k of them).  A step picks one violated
    assignment at random, takes the cells that the two sides use at it, scores every change of one such cell
    (batched), and applies the best change that is not tabu (a tabu change is allowed if it beats the best cost of
    the run); with probability `noise` a random one.  A cell may not return to its old value for about `tabu_len`
    steps.  The run restarts from a random table after `stall` steps without a new best.
    A returned table has cost 0 by the search's own count; callers re-check it with check_table.
    """
    law = as_law(law)
    k = n_vars(law)
    t0 = time.perf_counter()
    res = {"found": False, "n": n, "steps": 0, "restarts": 0, "best_cost": None, "table": None, "seed": seed}
    if n < 2 or n ** k > assign_cap:
        res["skipped"] = "n < 2" if n < 2 else f"n^k = {n ** k} > assign_cap"
        res["secs"] = 0.0
        return res
    rng = random.Random(seed)
    nprng = np.random.default_rng(seed)
    tabu_len = tabu_len or max(4, n)
    stall = stall or 60 * n * n
    full = (n,) * k
    steps = 0
    best_ever = None
    while time.perf_counter() - t0 < time_limit and steps < max_steps:
        res["restarts"] += 1
        T = nprng.integers(0, n, size=(n, n)).astype(np.intp)
        mask = _neq(law, T[None], n, k)[0]
        cost = int(np.count_nonzero(mask))
        best, since, tabu = cost, 0, {}
        while cost and since < stall and steps < max_steps and time.perf_counter() - t0 < time_limit:
            steps += 1
            flat = np.flatnonzero(mask)
            asg = np.unravel_index(int(flat[rng.randrange(len(flat))]), full)
            cells = set()
            _trace(law[0], T, asg, cells)
            _trace(law[1], T, asg, cells)
            moves = [(i, j, v) for (i, j) in sorted(cells) for v in range(n) if v != T[i, j]]
            m = len(moves)
            TT = np.repeat(T[None], m, axis=0)
            mv = np.array(moves, dtype=np.intp)
            TT[np.arange(m), mv[:, 0], mv[:, 1]] = mv[:, 2]
            masks = _neq(law, TT, n, k)
            costs = np.count_nonzero(masks.reshape(m, -1), axis=1)
            allowed = [q for q in range(m) if tabu.get(moves[q], -1) < steps or costs[q] < best]
            if not allowed:
                allowed = list(range(m))
            if rng.random() < noise:
                q = rng.choice(allowed)
            else:
                cmin = min(int(costs[q]) for q in allowed)
                q = rng.choice([q for q in allowed if costs[q] == cmin])
            i, j, v = moves[q]
            tabu[(i, j, int(T[i, j]))] = steps + tabu_len + rng.randrange(3)
            T[i, j] = v
            mask = masks[q]
            cost = int(costs[q])
            if cost < best:
                best, since = cost, 0
            else:
                since += 1
        if best_ever is None or best < best_ever:
            best_ever = best
        if cost == 0:
            res["found"], res["table"] = True, T.tolist()
            break
    res["steps"], res["best_cost"], res["secs"] = steps, best_ever, round(time.perf_counter() - t0, 4)
    return res


def sls_sizes(law, sizes=range(2, 9), secs_total: float = 1.2, seed: int = 0) -> list:
    """Run sls on each size in turn with an equal share of secs_total; stop at the first model found."""
    sizes = list(sizes)
    out = []
    for n in sizes:
        r = sls(law, n, seed=seed + n, time_limit=secs_total / len(sizes))
        out.append(r)
        if r["found"]:
            break
    return out


# ----------------------------------------------------------------------------------------------- (2c) structured

def ring_zn(n: int) -> dict:
    a = np.arange(n, dtype=np.intp)
    return {"name": f"Z{n}", "q": n, "add": (a[:, None] + a[None, :]) % n, "mul": (a[:, None] * a[None, :]) % n}


def ring_gf(q: int) -> dict:
    """GF(4), GF(8) or GF(9) as tables; element index = sum of c_i p^i for the polynomial sum of c_i t^i."""
    p, m, low = GF_SPECS[q]

    def dec(e):
        return [(e // p ** i) % p for i in range(m)]

    def enc(cs):
        return sum(c * p ** i for i, c in enumerate(cs))

    add = np.zeros((q, q), dtype=np.intp)
    mul = np.zeros((q, q), dtype=np.intp)
    for x in range(q):
        for y in range(q):
            cx, cy = dec(x), dec(y)
            add[x, y] = enc([(u + v) % p for u, v in zip(cx, cy)])
            prod = [0] * (2 * m - 1)
            for i, u in enumerate(cx):
                for j, v in enumerate(cy):
                    prod[i + j] = (prod[i + j] + u * v) % p
            for d in range(2 * m - 2, m - 1, -1):          # t^m = -(low[0] + low[1] t + ...)
                c = prod[d]
                if c:
                    prod[d] = 0
                    for i, lo in enumerate(low):
                        prod[d - m + i] = (prod[d - m + i] - c * lo) % p
            mul[x, y] = enc(prod[:m])
    return {"name": f"GF{q}", "q": q, "add": add, "mul": mul}


def affine_models(law, ring: dict, with_c: bool = True) -> list:
    """All (a, b, c) of the ring such that x*y = a x + b y + c satisfies the law (c = 0 only if not with_c).

    Exact for the family: under such an operation a term is an affine form  sum_i coef_i x_i + const,  and two
    affine forms over a commutative ring with 1 agree at every assignment iff their constants agree (all variables
    0) and their coefficients agree (one variable 1).  If (a, b, c) is a solution then so is (a, b, 0).
    """
    law = as_law(law)
    k, q, add, mul = n_vars(law), ring["q"], ring["add"], ring["mul"]
    qc = q if with_c else 1
    shape = (q, q, qc)
    A = np.broadcast_to(np.arange(q, dtype=np.intp)[:, None, None], shape)
    B = np.broadcast_to(np.arange(q, dtype=np.intp)[None, :, None], shape)
    C = np.broadcast_to(np.arange(qc, dtype=np.intp)[None, None, :], shape)
    zero = np.zeros(shape, dtype=np.intp)
    one = np.ones(shape, dtype=np.intp)

    def form(t):
        if is_var(t):
            return [one if i == t else zero for i in range(k)], zero
        (cl, dl), (cr, dr) = form(t[0]), form(t[1])
        coefs = [add[mul[A, cl[i]], mul[B, cr[i]]] for i in range(k)]
        return coefs, add[add[mul[A, dl], mul[B, dr]], C]

    (cl, dl), (cr, dr) = form(law[0]), form(law[1])
    ok = dl == dr
    for i in range(k):
        ok = ok & (cl[i] == cr[i])
    return [tuple(int(v) for v in s) for s in np.argwhere(ok)]


def affine_table(ring: dict, a: int, b: int, c: int) -> list:
    q, add, mul = ring["q"], ring["add"], ring["mul"]
    return [[int(add[add[mul[a, x], mul[b, y]], c]) for y in range(q)] for x in range(q)]


def structured_search(law, max_n: int = 30, fields=(4, 8, 9), with_c: bool = True) -> list:
    """The affine family over Z_2..Z_max_n and over the given fields: one row per ring that has a solution."""
    law = as_law(law)
    out = []
    rings = [ring_zn(n) for n in range(2, max_n + 1)] + [ring_gf(q) for q in fields]
    for ring in rings:
        sols = affine_models(law, ring, with_c)
        if sols:
            out.append({"ring": ring["name"], "n": ring["q"], "count": len(sols), "first": list(sols[0])})
    return out


def direct_product(t1, t2) -> list:
    """Table of the direct product: element (i, j) is numbered i * n2 + j."""
    n1, n2 = len(t1), len(t2)
    n = n1 * n2
    return [[t1[x // n2][y // n2] * n2 + t2[x % n2][y % n2] for y in range(n)] for x in range(n)]


def find_model(law, sls_secs: float = 1.2, max_n: int = 30, seed: int = 0) -> dict | None:
    """Portfolio: exhaustive 2 and 3, the affine families, then local search on sizes 4..8.  Smallest model first.

    Returns {'table', 'n', 'method'} for a model that check_table accepted, or None (a bounded fact, not a proof).
    """
    law = as_law(law)
    cands = []
    for n in (2, 3):
        models = exhaustive(law, n)
        if models:
            cands.append((n, f"exhaustive{n}", models[0]))
            break
    if not cands:
        for row in structured_search(law, max_n):
            ring = ring_gf(row["n"]) if row["ring"].startswith("GF") else ring_zn(row["n"])
            cands.append((row["n"], "affine:" + row["ring"], affine_table(ring, *row["first"])))
        for r in sls_sizes(law, range(4, 9), sls_secs, seed):
            if r["found"]:
                cands.append((r["n"], "sls", r["table"]))
    for n, method, table in sorted(cands, key=lambda c: c[0]):
        if check_table(table, law)["model"]:
            return {"table": table, "n": n, "method": method}
    return None


# ----------------------------------------------------------------------------------------------- (4) serendipity

def serendipity(tables: dict, laws: dict, slow_cap: int = 200_000, cross_cap: int = 2_000) -> list:
    """tables: {table_id: n x n table}; laws: {law_id: law text or term pair}.

    Returns one record per (table, law) pair in which the table is a NONTRIVIAL model of the law (n >= 2):
    {'table_id', 'law_id', 'n', 'nvars', 'checkers'}.  'checkers' is 'fast+slow' when the independent plain-Python
    checker (check_table_slow) confirmed it (always when n^k <= slow_cap), else 'fast only'.  The slow checker also
    re-checks every rejected pair with n^k <= cross_cap; a pair on which the two checkers disagree raises (that would
    be a checker bug).  Exact, no search: this is the A6 channel for finite structures, run by a later pipeline
    against the frozen open list (never here on a target)."""
    parsed = {lid: as_law(t) for lid, t in laws.items()}
    out = []
    for tid, table in tables.items():
        T = as_table(table)
        n = T.shape[0]
        if n < 2:
            continue
        for lid, law in parsed.items():
            r = check_table(T, law)
            k = r["nvars"]
            cap = slow_cap if r["ok"] else cross_cap
            slow = check_table_slow(T.tolist(), law) if n ** k <= cap else None
            if slow is not None and (slow == 0) != r["ok"]:
                raise AssertionError(f"checkers disagree on table {tid} and law {lid}")
            if r["model"]:
                out.append({"table_id": tid, "law_id": lid, "n": n, "nvars": k,
                            "checkers": "fast+slow" if slow is not None else "fast only"})
    return out


_EXCLUDED = None


def excluded_keys() -> set:
    """Duality-class keys a DEVELOPMENT run must skip: p8.common.firewall_keys() and the classes of ALPS's
    NO_FINITE_MODEL and OPEN rows (runs8/alps_status.json; law texts are only turned into keys, never shown)."""
    global _EXCLUDED
    if _EXCLUDED is None:
        from p8.common import LAB, firewall_keys, key
        bad = set(firewall_keys())
        rows = json.load(open(LAB / "runs8" / "alps_status.json", encoding="utf-8"))["rows"]
        bad |= {key(parse_law(r["law"])) for r in rows if r["status"] in ("NO_FINITE_MODEL", "OPEN")}
        _EXCLUDED = bad
    return _EXCLUDED


def is_excluded(law) -> bool:
    from p8.common import key
    return key(as_law(law)) in excluded_keys()


# ----------------------------------------------------------------------------------------------- (3) Lean

def _lean_term(t, names, op):
    if is_var(t):
        return names[t]
    return f"({op} {_lean_term(t[0], names, op)} {_lean_term(t[1], names, op)})"


def cert_id(table, law) -> str:
    law = as_law(law)
    blob = show_law(law) + "|" + json.dumps([[int(v) for v in row] for row in table], separators=(",", ":"))
    return hashlib.sha1(blob.encode()).hexdigest()[:12]


def lean_certificate(table, law, kernel: bool = True, name: str | None = None) -> str:
    """Core Lean 4 source: the table as a function on Fin n, the law and two distinct elements by `decide`.

    The table is one base-n numeral (digit i*n + j is i*j), so the kernel evaluates a product with its built-in
    arithmetic.  kernel=True uses `decide +kernel` (the proof term is still checked by the kernel, no native code,
    no extra axiom); kernel=False uses plain `decide` with a raised recursion depth.  Refuses a table that the
    exact checker rejects.
    """
    law = as_law(law)
    T = as_table(table)
    n, k = T.shape[0], n_vars(law)
    if n < 2:
        raise ValueError("a nontrivial model needs n >= 2")
    chk = check_table(T, law)
    if not chk["ok"]:
        raise ValueError(f"table does not satisfy the law: {chk['counterexample']}")
    names = [NAMES[i] for i in range(k)] if k <= 6 else [f"v{i}" for i in range(k)]
    ns = name or "FinModel_" + cert_id(T.tolist(), law)
    num = sum(int(T[i, j]) * n ** (i * n + j) for i in range(n) for j in range(n))
    binder = " ".join(names)

    def stmt(op):
        return f"∀ {binder} : Fin {'n' if op == 'op' else n}, " \
               f"{_lean_term(law[0], names, op)} = {_lean_term(law[1], names, op)}"

    tactic = "by decide +kernel" if kernel else "by decide"
    opts = "" if kernel else "set_option maxRecDepth 1000000 in\n"
    rows = "\n".join("  " + " ".join(str(int(v)) for v in row) for row in T.tolist())
    return f"""/-
Finite model certificate, generated by lab/p8/finmodel.py (core Lean 4, no imports).
law : {show_law(law)}
size: {n}        variables: {k}        assignments checked by the kernel: {n ** k}
table (row i, column j = i*j):
{rows}
-/
namespace {ns}

/-- The table as one base-{n} numeral: digit number i * {n} + j is the product i*j. -/
def tbl : Nat := {num}

/-- The operation on `Fin {n}`. -/
def mul (a b : Fin {n}) : Fin {n} := ⟨(tbl / {n} ^ (a.val * {n} + b.val)) % {n}, Nat.mod_lt _ (by decide)⟩

{opts}theorem law_holds : {stmt('mul')} := {tactic}

theorem two_distinct : ∃ a b : Fin {n}, a ≠ b := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩

/-- The law has a nontrivial finite model. -/
theorem has_nontrivial_finite_model :
    ∃ (n : Nat) (op : Fin n → Fin n → Fin n), ({stmt('op')}) ∧ ∃ a b : Fin n, a ≠ b :=
  ⟨{n}, mul, law_holds, two_distinct⟩

end {ns}

#print axioms {ns}.has_nontrivial_finite_model
"""


def lean_compile(path: str, timeout: float = 60.0) -> dict:
    """Run Lean on a file.  ok iff exit code 0, no 'error', no 'sorry' and the axioms line is acceptable."""
    t0 = time.perf_counter()
    try:
        p = subprocess.run(LEAN + [path], capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=timeout)
        out, code, timed_out = (p.stdout or "") + (p.stderr or ""), p.returncode, False
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        code, timed_out = None, True
    secs = round(time.perf_counter() - t0, 2)
    axioms = None
    if "does not depend on any axioms" in out:
        axioms = []
    elif "depends on axioms:" in out:
        tail = out.split("depends on axioms:", 1)[1]
        axioms = sorted(a.strip() for a in tail.strip().strip("[]").split("]")[0].split(",") if a.strip())
    std = {"propext", "Classical.choice", "Quot.sound"}
    ok = (code == 0 and not timed_out and "error" not in out and "sorry" not in out
          and axioms is not None and set(axioms) <= std)
    sha = hashlib.sha256(open(path, "rb").read()).hexdigest()
    return {"ok": ok, "secs": secs, "timed_out": timed_out, "returncode": code, "axioms": axioms,
            "sha256": sha, "output": out.strip()[-400:]}


# ----------------------------------------------------------------------------------------------- evaluation CLI

def _sha(s: str) -> str:
    return hashlib.sha1(s.encode()).hexdigest()


def test_sets(n_pos: int = 40, n_neg: int = 20) -> dict:
    """Positives: ALPS laws with the public status HAS_FINITE_MODEL (law text and status only).
    Negatives: trivial laws of runs8/data/proof_rows.json.  Both: the first n by sha1 of the law text."""
    rows = json.load(open("runs8/alps_status.json", encoding="utf-8"))["rows"]
    pos = sorted({r["law"] for r in rows if r["status"] == "HAS_FINITE_MODEL"}, key=_sha)[:n_pos]
    neg = sorted({r["law"] for r in json.load(open("runs8/data/proof_rows.json", encoding="utf-8"))},
                 key=_sha)[:n_neg]
    return {"pos": pos, "neg": neg}


def eval_law(text: str, sls_secs: float, seed: int = 0) -> dict:
    law = as_law(text)
    k = n_vars(law)
    row = {"law": text, "canon": show_law(law), "nvars": k, "ops": order(law[0]) + order(law[1]), "models": []}

    def verify(table, method):
        chk = check_table(table, law)
        n = len(table)
        slow = check_table_slow(table, law) if n ** k <= 200_000 else None
        row["models"].append({"method": method, "n": n, "fast_ok": chk["model"], "slow_violations": slow,
                              "table": table})
        return chk["model"] and slow in (0, None)

    for n in (2, 3):
        t = time.perf_counter()
        ms = exhaustive(law, n)
        row[f"ex{n}"] = {"count": len(ms), "secs": round(time.perf_counter() - t, 4),
                         "verified": bool(ms) and verify(ms[0], f"exhaustive{n}")}
    t = time.perf_counter()
    runs = sls_sizes(law, range(2, 9), sls_secs, seed)
    hit = next((r for r in runs if r["found"]), None)
    row["sls"] = {"found_n": hit["n"] if hit else None, "secs": round(time.perf_counter() - t, 4),
                  "runs": [{q: r.get(q) for q in ("n", "found", "steps", "restarts", "best_cost", "secs", "skipped")}
                           for r in runs],
                  "verified": bool(hit) and verify(hit["table"], "sls")}
    t = time.perf_counter()
    st = structured_search(law, 30)
    zn = [r for r in st if r["ring"].startswith("Z")]
    gf = [r for r in st if r["ring"].startswith("GF")]
    row["zn"] = {"sizes": [r["n"] for r in zn], "min_n": zn[0]["n"] if zn else None, "rows": zn[:3],
                 "verified": bool(zn) and verify(affine_table(ring_zn(zn[0]["n"]), *zn[0]["first"]), "affineZn")}
    row["gf"] = {"sizes": [r["n"] for r in gf], "rows": gf,
                 "verified": bool(gf) and verify(affine_table(ring_gf(gf[0]["n"]), *gf[0]["first"]), "affineGF")}
    row["structured_secs"] = round(time.perf_counter() - t, 4)
    ok_models = sorted((m for m in row["models"] if m["fast_ok"]), key=lambda m: m["n"])
    row["product"] = None
    if ok_models:
        a, b = ok_models[0], ok_models[min(1, len(ok_models) - 1)]
        if (a["n"] * b["n"]) ** k <= 2_000_000:
            pt = direct_product(a["table"], b["table"])
            row["product"] = {"n": len(pt), "ok": check_table(pt, law)["model"]}
    row["min_n"] = ok_models[0]["n"] if ok_models else None
    return row


def cmd_eval(args):
    os.makedirs(args.out, exist_ok=True)
    sets = test_sets(args.n_pos, args.n_neg)
    json.dump(sets, open(os.path.join(args.out, "test_sets.json"), "w", encoding="utf-8"), ensure_ascii=False,
              indent=1)
    path = os.path.join(args.out, f"eval_{args.which}.jsonl")
    done = set()
    if os.path.exists(path):
        done = {json.loads(l)["law"] for l in open(path, encoding="utf-8") if l.strip()}
    t0 = time.perf_counter()
    with open(path, "a", encoding="utf-8") as f:
        for text in sets[args.which]:
            if text in done:
                continue
            if time.perf_counter() - t0 > args.budget:
                print("budget reached; run again to resume")
                break
            row = eval_law(text, args.sls_secs)
            row["set"] = args.which
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
            f.flush()
            print(args.which, row["nvars"], row["ops"], "ex2", row["ex2"]["count"], "ex3", row["ex3"]["count"],
                  "sls", row["sls"]["found_n"], "zn", row["zn"]["min_n"], "gf", row["gf"]["sizes"],
                  "min", row["min_n"], flush=True)
    print("elapsed", round(time.perf_counter() - t0, 1))


def _load(path):
    return [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()] if os.path.exists(path) else []


def cmd_summary(args):
    out = {}
    for which in ("pos", "neg"):
        rows = _load(os.path.join(args.out, f"eval_{which}.jsonl"))
        n = len(rows)
        s = {"laws": n}
        for key, hit in (("exhaustive2", lambda r: r["ex2"]["count"] > 0), ("exhaustive3", lambda r: r["ex3"]["count"] > 0),
                         ("sls_2to8", lambda r: r["sls"]["found_n"] is not None),
                         ("affine_Zn_2to30", lambda r: bool(r["zn"]["sizes"])),
                         ("affine_GF_4_8_9", lambda r: bool(r["gf"]["sizes"])),
                         ("any_method", lambda r: r["min_n"] is not None)):
            s[key] = sum(1 for r in rows if hit(r))
        s["sls_only"] = sum(1 for r in rows if r["sls"]["found_n"] is not None and not r["ex2"]["count"]
                            and not r["ex3"]["count"] and not r["zn"]["sizes"] and not r["gf"]["sizes"])
        s["affine_only"] = sum(1 for r in rows if (r["zn"]["sizes"] or r["gf"]["sizes"]) and not r["ex2"]["count"]
                               and not r["ex3"]["count"] and r["sls"]["found_n"] is None)
        s["min_model_size_hist"] = {}
        for r in rows:
            q = str(r["min_n"])
            s["min_model_size_hist"][q] = s["min_model_size_hist"].get(q, 0) + 1
        s["sls_found_size_hist"] = {}
        for r in rows:
            q = str(r["sls"]["found_n"])
            s["sls_found_size_hist"][q] = s["sls_found_size_hist"].get(q, 0) + 1
        s["models_recorded"] = sum(len(r["models"]) for r in rows)
        s["models_fast_ok"] = sum(1 for r in rows for m in r["models"] if m["fast_ok"])
        s["models_slow_checked"] = sum(1 for r in rows for m in r["models"] if m["slow_violations"] is not None)
        s["models_slow_ok"] = sum(1 for r in rows for m in r["models"] if m["slow_violations"] == 0)
        s["products_checked"] = sum(1 for r in rows if r["product"])
        s["products_ok"] = sum(1 for r in rows if r["product"] and r["product"]["ok"])
        s["nvars_hist"] = {}
        for r in rows:
            s["nvars_hist"][str(r["nvars"])] = s["nvars_hist"].get(str(r["nvars"]), 0) + 1
        for key, get in (("ex2_secs", lambda r: r["ex2"]["secs"]), ("ex3_secs", lambda r: r["ex3"]["secs"]),
                         ("sls_secs", lambda r: r["sls"]["secs"]), ("structured_secs", lambda r: r["structured_secs"])):
            v = sorted(get(r) for r in rows)
            s[key] = {"mean": round(sum(v) / len(v), 4), "median": v[len(v) // 2], "max": v[-1]} if v else None
        out[which] = s
    for name in ("lean_scale.jsonl", "lean_pos.jsonl"):
        rows = _load(os.path.join(args.out, name))
        out[name] = [{q: r.get(q) for q in ("law", "n", "nvars", "ops", "assignments", "mode", "ok", "secs",
                                            "timed_out", "axioms", "file")} for r in rows]
    json.dump(out, open(os.path.join(args.out, "summary.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(json.dumps(out, ensure_ascii=True, indent=1))       # ascii: the Windows console cannot print the diamond


def cmd_lean_scale(args):
    """Compile certificates of growing size for one positive law (the one whose Z_n family covers most sizes)."""
    os.makedirs(os.path.join(args.out, "lean"), exist_ok=True)
    t0 = time.perf_counter()
    sizes = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 30]
    best = None
    for text in ([args.law] if args.law else test_sets(args.n_pos, 0)["pos"]):
        law = as_law(text)
        if args.law:
            args.nvars = n_vars(law)
        if n_vars(law) != args.nvars:
            continue
        have = {r["n"]: r for r in structured_search(law, 30, fields=()) }
        cover = [n for n in sizes if n in have]
        if best is None or len(cover) > len(best[1]):
            best = (text, cover, have)
    if best is None:
        print("no law with", args.nvars, "variables")
        return
    text, cover, have = best
    law = as_law(text)
    path = os.path.join(args.out, "lean_scale.jsonl")
    done = {(r["law"], r["n"], r["mode"]): r for r in _load(path)}
    mode = "kernel" if args.kernel else "plain"
    print("law", text, "sizes", cover, "mode", mode)
    for n in cover:
        key = (text, n, mode)
        if key in done:
            if not done[key]["ok"]:
                print("stopped earlier at n =", n)
                return
            continue
        if time.perf_counter() - t0 + args.timeout + 3 > args.budget:
            print("budget reached; run again to resume")
            return
        table = affine_table(ring_zn(n), *have[n]["first"])
        src = lean_certificate(table, law, kernel=args.kernel)
        fn = os.path.join(args.out, "lean", f"scale_{mode}_{_sha(text)[:6]}_v{n_vars(law)}_n{n}.lean")
        open(fn, "w", encoding="utf-8").write(src)
        r = lean_compile(fn, args.timeout)
        r.update({"law": text, "n": n, "nvars": n_vars(law), "ops": order(law[0]) + order(law[1]),
                  "assignments": n ** n_vars(law), "mode": mode, "file": fn.replace("\\", "/")})
        open(path, "a", encoding="utf-8").write(json.dumps(r, ensure_ascii=False) + "\n")
        print("n", n, "ok", r["ok"], "secs", r["secs"], "axioms", r["axioms"], flush=True)
        if not r["ok"]:
            print(r["output"])
            return


def cmd_lean_pos(args):
    """Compile a certificate for the smallest verified model of each positive law of eval_pos.jsonl."""
    os.makedirs(os.path.join(args.out, "lean"), exist_ok=True)
    t0 = time.perf_counter()
    path = os.path.join(args.out, "lean_pos.jsonl")
    done = {r["law"] for r in _load(path)}
    for row in _load(os.path.join(args.out, "eval_pos.jsonl")):
        models = sorted((m for m in row["models"] if m["fast_ok"]), key=lambda m: m["n"])
        if row["law"] in done or not models:
            continue
        if time.perf_counter() - t0 + args.timeout + 3 > args.budget:
            print("budget reached; run again to resume")
            return
        m = models[0]
        law = as_law(row["law"])
        fn = os.path.join(args.out, "lean", f"pos_{cert_id(m['table'], law)}.lean")
        open(fn, "w", encoding="utf-8").write(lean_certificate(m["table"], law, kernel=args.kernel))
        r = lean_compile(fn, args.timeout)
        r.update({"law": row["law"], "n": m["n"], "nvars": row["nvars"], "ops": row["ops"], "method": m["method"],
                  "assignments": m["n"] ** row["nvars"], "mode": "kernel" if args.kernel else "plain",
                  "file": fn.replace("\\", "/")})
        open(path, "a", encoding="utf-8").write(json.dumps(r, ensure_ascii=False) + "\n")
        print("n", m["n"], "ok", r["ok"], "secs", r["secs"], "axioms", r["axioms"], flush=True)


def dev_unsolved() -> dict:
    """{id: law}: development laws of runs8/sets/dev.json with ids below L0300 (the others stay untouched), without a
    Vampire collapse proof in runs8/probe/triv_tier1/2.jsonl and outside the excluded classes (excluded_keys)."""
    from p8.common import LAB
    dev = json.load(open(LAB / "runs8" / "sets" / "dev.json", encoding="utf-8"))["laws"]
    proved = set()
    for f in ("triv_tier1.jsonl", "triv_tier2.jsonl"):
        p = LAB / "runs8" / "probe" / f
        if p.exists():
            for line in open(p, encoding="utf-8"):
                if line.strip():
                    r = json.loads(line)
                    if r.get("status") == "Theorem" or r.get("proof"):
                        proved.add(r.get("id"))
    return {i: t for i, t in sorted(dev.items()) if i < "L0300" and i not in proved and not is_excluded(t)}


def cmd_devscreen(args):
    """Finite-model screen of the unsolved development laws (non-target): the affine families (Z_n, n <= 30, and
    GF(4), GF(8), GF(9)), then SLS on sizes 4..8 when --sls-secs > 0.  Every model is re-checked by both checkers.
    Resumable (devscreen.jsonl), at most --budget seconds per invocation.  A law without a model found is a bounded
    fact only (I5)."""
    os.makedirs(args.out, exist_ok=True)
    laws = dev_unsolved()
    path = os.path.join(args.out, "devscreen.jsonl")
    done = {r["id"] for r in _load(path)}
    if args.sls_retry:
        # second pass: SLS (sizes 4..8, --sls-secs per law) on the laws the affine pass left without a model
        first = {r["id"]: r for r in _load(path)}
        path = os.path.join(args.out, "devscreen_sls.jsonl")
        done = {r["id"] for r in _load(path)}
        laws = {i: t for i, t in laws.items() if i in first and not first[i]["n"]}
    t0 = time.perf_counter()
    with open(path, "a", encoding="utf-8") as f:
        for lid, text in laws.items():
            if lid in done:
                continue
            if time.perf_counter() - t0 > args.budget:
                print("budget reached; run again to resume")
                break
            law = as_law(text)
            t = time.perf_counter()
            row = {"id": lid, "nvars": n_vars(law), "method": None, "n": None, "sls_secs": args.sls_secs}
            st = [] if args.sls_retry else structured_search(law, 30)
            if st:
                r0 = min(st, key=lambda r: r["n"])
                ring = ring_gf(r0["n"]) if r0["ring"].startswith("GF") else ring_zn(r0["n"])
                table = affine_table(ring, *r0["first"])
                row.update(method="affine:" + r0["ring"], n=r0["n"], rings=[r["ring"] for r in st])
            elif args.sls_secs > 0:
                hit = next((r for r in sls_sizes(law, range(4, 9), args.sls_secs, 0) if r["found"]), None)
                if hit:
                    table = hit["table"]
                    row.update(method="sls", n=hit["n"])
            if row["n"]:
                ok_fast = check_table(table, law)["model"]
                slow = check_table_slow(table, law) if row["n"] ** row["nvars"] <= 200_000 else None
                row.update(fast_ok=ok_fast, slow_violations=slow, table=table)
            row["secs"] = round(time.perf_counter() - t, 3)
            f.write(json.dumps(row) + "\n")
            f.flush()
    rows = _load(path)
    summ = {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "laws_in_scope": len(laws), "screened": len(rows),
            "with_model": sum(1 for r in rows if r["n"]),
            "verified_both": sum(1 for r in rows if r["n"] and r["fast_ok"] and r["slow_violations"] == 0),
            "by_method": {}, "size_hist": {}, "sls_tried": sum(1 for r in rows if r["sls_secs"] > 0 and not
                                                            (r["method"] or "").startswith("affine"))}
    for r in rows:
        if r["n"]:
            m = r["method"].split(":")[0]
            summ["by_method"][m] = summ["by_method"].get(m, 0) + 1
            summ["size_hist"][str(r["n"])] = summ["size_hist"].get(str(r["n"]), 0) + 1
    name = "devscreen_sls_summary.json" if args.sls_retry else "devscreen_summary.json"
    json.dump(summ, open(os.path.join(args.out, name), "w", encoding="utf-8"), indent=1)
    print(json.dumps(summ, indent=1))


def _read_laws(path):
    d = json.load(open(path, encoding="utf-8"))
    if isinstance(d, dict):
        return {str(k): (v if isinstance(v, str) else v["law"]) for k, v in d.items()}
    return {str(r["id"]): r["law"] for r in d}


def cmd_serendipity(args):
    """Check finite tables against a list of laws (A6).  --tables: jsonl lines {'id', 'table'}; --laws: json
    {id: law} or [{'id', 'law'}].  Without them: the PILOT on non-target data, i.e. the smallest verified model of
    every positive law of eval_pos.jsonl against all laws of test_sets.json (positives and negatives), which measures
    how often a model found for one law also models another law (the serendipity base rate)."""
    os.makedirs(args.out, exist_ok=True)
    t0 = time.perf_counter()
    if args.tables:
        tables = {str(r["id"]): r["table"] for r in _load(args.tables)}
        laws = _read_laws(args.laws)
        tag = "serendipity"
    else:
        tables, owner = {}, {}
        for i, row in enumerate(_load(os.path.join(args.out, "eval_pos.jsonl"))):
            ms = sorted((m for m in row["models"] if m["fast_ok"]), key=lambda m: m["n"])
            if ms:
                tables[f"T{i:02d}"] = ms[0]["table"]
                owner[f"T{i:02d}"] = f"pos{i:02d}"
        sets = json.load(open(os.path.join(args.out, "test_sets.json"), encoding="utf-8"))
        laws = {f"pos{i:02d}": t for i, t in enumerate(sets["pos"])}
        laws.update({f"neg{i:02d}": t for i, t in enumerate(sets["neg"])})
        tag = "serendipity_pilot"
    skipped = sorted(lid for lid, t in laws.items() if is_excluded(t))
    laws = {lid: t for lid, t in laws.items() if lid not in skipped}
    hits = serendipity(tables, laws)
    path = os.path.join(args.out, f"{tag}.jsonl")
    with open(path, "w", encoding="utf-8") as f:
        for h in hits:
            f.write(json.dumps(h) + "\n")
    summ = {"written": time.strftime("%Y-%m-%d %H:%M:%S"), "tables": len(tables), "laws": len(laws),
            "excluded_laws_skipped": len(skipped), "pairs": len(tables) * len(laws), "hits": len(hits),
            "fast+slow": sum(h["checkers"] == "fast+slow" for h in hits), "secs": round(time.perf_counter() - t0, 2)}
    if not args.tables:
        own = sum(1 for h in hits if owner[h["table_id"]] == h["law_id"])
        other = [h for h in hits if owner[h["table_id"]] != h["law_id"]]
        summ.update(own_law_hits=own, other_law_hits=len(other),
                    other_law_hits_on_negatives=sum(h["law_id"].startswith("neg") for h in other),
                    tables_modelling_another_law=len({h["table_id"] for h in other}),
                    other_pairs=len(tables) * len(laws) - len(tables),
                    laws_modelled_by_another_laws_table=len({h["law_id"] for h in other}))
    json.dump(summ, open(os.path.join(args.out, f"{tag}_summary.json"), "w", encoding="utf-8"), indent=1)
    print(json.dumps(summ, indent=1))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("cmd", choices=["eval", "summary", "lean-scale", "lean-pos", "serendipity", "devscreen"])
    ap.add_argument("--tables", default=None, help="serendipity: jsonl of {'id', 'table'}")
    ap.add_argument("--laws", default=None, help="serendipity: json {id: law} or [{'id', 'law'}]")
    ap.add_argument("--out", default="runs8/agents/finite-machinery")
    ap.add_argument("--which", choices=["pos", "neg"], default="pos")
    ap.add_argument("--n-pos", type=int, default=40)
    ap.add_argument("--n-neg", type=int, default=20)
    ap.add_argument("--sls-secs", type=float, default=1.2)
    ap.add_argument("--budget", type=float, default=100.0, help="seconds of wall time for this invocation")
    ap.add_argument("--timeout", type=float, default=60.0, help="Lean timeout per file")
    ap.add_argument("--nvars", type=int, default=3)
    ap.add_argument("--law-file", default=None, help="lean-scale: a file with one law text (a workload law)")
    ap.add_argument("--plain", dest="kernel", action="store_false", help="plain `decide` instead of `decide +kernel`")
    ap.add_argument("--sls-retry", action="store_true", help="devscreen: SLS pass on the laws without an affine model")
    args = ap.parse_args(argv)
    from p8.common import low_priority
    low_priority()                       # below-normal priority; Lean and other children inherit it (shared CPU)
    args.law = open(args.law_file, encoding="utf-8").read().strip() if args.law_file else None
    {"eval": cmd_eval, "summary": cmd_summary, "lean-scale": cmd_lean_scale, "lean-pos": cmd_lean_pos,
     "serendipity": cmd_serendipity, "devscreen": cmd_devscreen}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
