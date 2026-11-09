"""Phase 5 finite magmas: exhaustive model search for sizes 2 and 3 (vectorised) and exact law checks."""
from __future__ import annotations

from functools import lru_cache
from itertools import product

import numpy as np

from .terms5 import is_var, variables


@lru_cache(maxsize=4)
def all_tables(n: int) -> np.ndarray:
    """Every n x n operation table, shape (n**(n*n), n, n), dtype int8 (n <= 3)."""
    if n > 3:
        raise ValueError("exhaustive tables only for n <= 3")
    N = n ** (n * n)
    idx = np.arange(N, dtype=np.int64)
    tabs = np.zeros((N, n * n), dtype=np.int8)
    for c in range(n * n):
        tabs[:, c] = (idx // (n ** c)) % n
    return tabs.reshape(N, n, n)


def _eval(t, assign, tabs, rows):
    if is_var(t):
        return np.full(rows.shape[0], assign[t], dtype=np.int8)
    a = _eval(t[0], assign, tabs, rows)
    b = _eval(t[1], assign, tabs, rows)
    return tabs[rows, a, b]


def satisfying(law, tabs: np.ndarray) -> np.ndarray:
    """Indices of the tables in tabs (shape (M, n, n)) that satisfy the law for all assignments."""
    lhs, rhs = law
    n = tabs.shape[1]
    vs = sorted(variables(lhs) | variables(rhs))
    alive = np.arange(tabs.shape[0])
    for vals in product(range(n), repeat=len(vs)):
        if alive.size == 0:
            break
        assign = dict(zip(vs, vals))
        sub = tabs[alive]
        rows = np.arange(alive.size)
        ok = _eval(lhs, assign, sub, rows) == _eval(rhs, assign, sub, rows)
        alive = alive[ok]
    return alive


def first_model(law, max_n: int = 3):
    """Smallest nontrivial model of size <= max_n (exhaustive), as a nested list table, or None."""
    for n in range(2, max_n + 1):
        idx = satisfying(law, all_tables(n))
        if idx.size:
            return all_tables(n)[idx[0]].tolist()
    return None


def all_models(law, n: int) -> np.ndarray:
    return all_tables(n)[satisfying(law, all_tables(n))]


def holds(law, table) -> bool:
    """Exact check of a law in one finite magma (table as list of lists or array)."""
    tab = np.asarray(table, dtype=np.int16)
    n = tab.shape[0]
    lhs, rhs = law
    vs = sorted(variables(lhs) | variables(rhs))

    def ev(t, a):
        if is_var(t):
            return a[t]
        return int(tab[ev(t[0], a), ev(t[1], a)])

    for vals in product(range(n), repeat=len(vs)):
        a = dict(zip(vs, vals))
        if ev(lhs, a) != ev(rhs, a):
            return False
    return True
