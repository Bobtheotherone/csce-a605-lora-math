"""PROTECTED (phase 3). Law grammar G3: syntax, canonical form, exact evaluation on finite magmas, enumeration.

Terms: ('v', i) with i in {0,1,2,3} printed x, y, z, w; ('*', s, t).  Each term has at most 3 operations.
Laws:  ('EQ', (s, t))            means  for all variables: s = t
       ('IMP', (s, t), (u, v))   means  for all variables: s = t -> u = v
Total operations per law in [1, 8].  Canonical form: the lexicographically smallest printed string over the
orientations of every equation, with variables renamed by first occurrence (x, y, z, w).  Not laws: s identical to
t, a trivially true consequent, a consequent identical to the antecedent (as unordered equations).
"""
from __future__ import annotations

import functools
import itertools
import random
import re
from typing import List, Optional

import numpy as np

VARS = "xyzw"
MAX_TERM_OPS, MAX_LAW_OPS, MAX_VARS = 3, 8, 4


# ------------------------------------------------------------------ syntax
def ops(t) -> int:
    return 0 if t[0] == "v" else 1 + ops(t[1]) + ops(t[2])


def show_term(t, top: bool = True) -> str:
    if t[0] == "v":
        return VARS[t[1]]
    s = f"{show_term(t[1], False)}*{show_term(t[2], False)}"
    return s if top else f"({s})"


def show_eq(e) -> str:
    return f"{show_term(e[0])} = {show_term(e[1])}"


def show(law) -> str:
    return show_eq(law[1]) if law[0] == "EQ" else f"{show_eq(law[1])} -> {show_eq(law[2])}"


def law_ops(law) -> int:
    return sum(ops(t) for e in law[1:] for t in e)


def _tokens(text: str):
    text = (text.replace("·", "*").replace("∘", "*").replace("⋅", "*").replace("→", "->").replace("=>", "->")
            .replace("⇒", "->").replace("−>", "->"))
    return re.findall(r"->|[xyzw]|\*|\(|\)|=|\S", text)


def parse(text: str):
    """text -> law (not canonicalised) or None.  Juxtaposition is not multiplication; x*y*z is read (x*y)*z."""
    toks = _tokens(text.strip().rstrip(".").strip())
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def eat(tok=None):
        t = peek()
        if t is None or (tok is not None and t != tok):
            raise ValueError
        pos[0] += 1
        return t

    def factor():
        t = peek()
        if t == "(":
            eat("(")
            r = term()
            eat(")")
            return r
        if t is not None and t in VARS:
            eat()
            return ("v", VARS.index(t))
        raise ValueError

    def term():
        r = factor()
        while peek() == "*":
            eat("*")
            r = ("*", r, factor())
        return r

    def eq():
        a = term()
        eat("=")
        return (a, term())
    try:
        e1 = eq()
        if peek() == "->":
            eat("->")
            e2 = eq()
            law = ("IMP", e1, e2)
        else:
            law = ("EQ", e1)
        if peek() is not None:
            return None
        return law
    except (ValueError, IndexError):
        return None


# ------------------------------------------------------------------ canonical form
def _rename_seq(terms):
    m = {}

    def walk(t):
        if t[0] == "v":
            if t[1] not in m:
                m[t[1]] = len(m)
            return ("v", m[t[1]])
        return ("*", walk(t[1]), walk(t[2]))
    return [walk(t) for t in terms]


def canonical(law):
    """canonical law or None if not a law of G3 (trivial or over the size limits)."""
    if law is None:
        return None
    eqs = law[1:]
    if any(ops(t) > MAX_TERM_OPS for e in eqs for t in e):
        return None
    tot = law_ops(law)
    if not 1 <= tot <= MAX_LAW_OPS:
        return None
    if eqs[0][0] == eqs[0][1]:
        return None
    if law[0] == "IMP":
        a, c = eqs
        if c[0] == c[1] or {a[0], a[1]} == {c[0], c[1]}:
            return None
    best = None
    for orient in itertools.product((False, True), repeat=len(eqs)):
        seq = []
        for e, o in zip(eqs, orient):
            seq += [e[1], e[0]] if o else [e[0], e[1]]
        r = _rename_seq(seq)
        if max((v for t in r for v in _vars(t)), default=-1) >= MAX_VARS:
            return None
        cand = ("EQ", (r[0], r[1])) if law[0] == "EQ" else ("IMP", (r[0], r[1]), (r[2], r[3]))
        s = show(cand)
        if best is None or s < best[0]:
            best = (s, cand)
    return best[1]


def _vars(t):
    return {t[1]} if t[0] == "v" else _vars(t[1]) | _vars(t[2])


def nvars(law) -> int:
    return len(set().union(*(_vars(t) for e in law[1:] for t in e)))


def key(law) -> Optional[str]:
    c = canonical(law)
    return None if c is None else show(c)


def parse_canonical(text: str):
    return canonical(parse(text))


# ------------------------------------------------------------------ exact evaluation on batches of tables
@functools.lru_cache(maxsize=256)
def _assign(n: int, k: int):
    if k == 0:
        return np.zeros((0, 1), dtype=np.int64)
    return np.indices((n,) * k).reshape(k, -1).astype(np.int64)


def _ev(t, flat, V, n, S, A):
    if t[0] == "v":
        return np.broadcast_to(V[t[1]], (S, A))
    a = _ev(t[1], flat, V, n, S, A)
    b = _ev(t[2], flat, V, n, S, A)
    return np.take_along_axis(flat, a * n + b, axis=1)


def evaluate(law, T: np.ndarray):
    """(holds [S] bool, antecedent_satisfiable [S] bool) for every table in T [S, n, n]; exhaustive over all n^k
    assignments of the law's variables."""
    T = np.asarray(T)
    S, n = T.shape[0], T.shape[1]
    k = max(nvars(law), 1)
    V = _assign(n, k)
    A = V.shape[1]
    flat = T.reshape(S, n * n).astype(np.int64)
    if law[0] == "EQ":
        s, t = law[1]
        eq = _ev(s, flat, V, n, S, A) == _ev(t, flat, V, n, S, A)
        return eq.all(1), np.ones(S, dtype=bool)
    (s, t), (u, v) = law[1], law[2]
    ante = _ev(s, flat, V, n, S, A) == _ev(t, flat, V, n, S, A)
    cons = _ev(u, flat, V, n, S, A) == _ev(v, flat, V, n, S, A)
    return (~ante | cons).all(1), ante.any(1)


def violation(law, T: np.ndarray):
    """first violating (structure index, assignment tuple) or None."""
    T = np.asarray(T)
    S, n = T.shape[0], T.shape[1]
    k = max(nvars(law), 1)
    V = _assign(n, k)
    A = V.shape[1]
    flat = T.reshape(S, n * n).astype(np.int64)
    if law[0] == "EQ":
        bad = _ev(law[1][0], flat, V, n, S, A) != _ev(law[1][1], flat, V, n, S, A)
    else:
        ante = _ev(law[1][0], flat, V, n, S, A) == _ev(law[1][1], flat, V, n, S, A)
        bad = ante & (_ev(law[2][0], flat, V, n, S, A) != _ev(law[2][1], flat, V, n, S, A))
    if not bad.any():
        return None
    s, a = np.unravel_index(int(np.flatnonzero(bad.ravel())[0]), bad.shape)
    return int(s), tuple(int(x) for x in V[:, a])


# ------------------------------------------------------------------ enumeration
@functools.lru_cache(maxsize=None)
def terms_with_ops(k: int, nv: int = MAX_VARS):
    if k == 0:
        return tuple(("v", i) for i in range(nv))
    out = []
    for i in range(k):
        for a in terms_with_ops(i, nv):
            for b in terms_with_ops(k - 1 - i, nv):
                out.append(("*", a, b))
    return tuple(out)


def enumerate_eq(max_ops: int = 6):
    """all canonical EQ laws with total operations <= max_ops, in (size, string) order."""
    seen = {}
    for tot in range(1, max_ops + 1):
        for i in range(0, min(tot, MAX_TERM_OPS) + 1):
            j = tot - i
            if j > MAX_TERM_OPS or j < i:
                continue
            for s in terms_with_ops(i):
                for t in terms_with_ops(j):
                    c = canonical(("EQ", (s, t)))
                    if c is not None:
                        seen.setdefault(show(c), (tot, c))
    return [c for _, (tot, c) in sorted(seen.items(), key=lambda kv: (kv[1][0], kv[0]))]


def equations_with_ops(k: int):
    out = []
    for i in range(0, min(k, MAX_TERM_OPS) + 1):
        j = k - i
        if j > MAX_TERM_OPS:
            continue
        for s in terms_with_ops(i):
            for t in terms_with_ops(j):
                out.append((s, t))
    return out


def enumerate_imp(max_ops: int = 2, min_ops: int = 1):
    """all canonical IMP laws with min_ops <= total operations <= max_ops, in (size, string) order."""
    seen = {}
    eqs = {k: equations_with_ops(k) for k in range(0, max_ops + 1)}
    for tot in range(min_ops, max_ops + 1):
        for a in range(0, tot + 1):
            for e1 in eqs[a]:
                for e2 in eqs[tot - a]:
                    c = canonical(("IMP", e1, e2))
                    if c is not None:
                        seen.setdefault(show(c), (tot, c))
    return [c for _, (tot, c) in sorted(seen.items(), key=lambda kv: (kv[1][0], kv[0]))]


def raw_counts():
    """raw (non-canonical) counts of terms, equations and implications in G3, for the coverage statement."""
    term_by_ops = [len(terms_with_ops(k)) for k in range(MAX_TERM_OPS + 1)]
    eq_by_ops = {}
    for i, a in enumerate(term_by_ops):
        for j, b in enumerate(term_by_ops):
            eq_by_ops[i + j] = eq_by_ops.get(i + j, 0) + a * b
    eq_total = sum(v for k, v in eq_by_ops.items() if k >= 1)
    imp_total = sum(eq_by_ops[a] * eq_by_ops[b] for a in eq_by_ops for b in eq_by_ops if 1 <= a + b <= MAX_LAW_OPS)
    return {"terms_by_ops": term_by_ops, "raw_eq": eq_total, "raw_imp": imp_total,
            "canonical_imp_lower_estimate": imp_total // (4 * 24)}


def random_law(rng: random.Random, kind: str, size: int):
    """uniform-shape random law of the given kind and total size (resampled until it is a G3 law)."""
    for _ in range(1000):
        if kind == "EQ":
            i = rng.randint(max(0, size - MAX_TERM_OPS), min(size, MAX_TERM_OPS))
            law = ("EQ", (rng.choice(terms_with_ops(i)), rng.choice(terms_with_ops(size - i))))
        else:
            parts = []
            rem = size
            sizes = []
            for k in range(3):
                lo = max(0, rem - MAX_TERM_OPS * (3 - k))
                hi = min(rem, MAX_TERM_OPS)
                x = rng.randint(lo, hi)
                sizes.append(x)
                rem -= x
            if rem > MAX_TERM_OPS:
                continue
            sizes.append(rem)
            parts = [rng.choice(terms_with_ops(x)) for x in sizes]
            law = ("IMP", (parts[0], parts[1]), (parts[2], parts[3]))
        c = canonical(law)
        if c is not None:
            return c
    return None
