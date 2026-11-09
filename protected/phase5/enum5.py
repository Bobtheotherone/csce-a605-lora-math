"""Phase 5 enumeration of small magma equations (the S1 symbolic hint arm and generators)."""
from __future__ import annotations

from functools import lru_cache
from itertools import product

from .terms5 import canon, class_key, variables, is_var


@lru_cache(maxsize=None)
def shapes(n: int):
    """All binary tree shapes with n internal nodes; leaves are None."""
    if n == 0:
        return (None,)
    out = []
    for k in range(n):
        for a in shapes(k):
            for b in shapes(n - 1 - k):
                out.append((a, b))
    return tuple(out)


def _leaves(sh) -> int:
    return 1 if sh is None else _leaves(sh[0]) + _leaves(sh[1])


def _fill(sh, labels, i=0):
    if sh is None:
        return labels[i], i + 1
    a, i = _fill(sh[0], labels, i)
    b, i = _fill(sh[1], labels, i)
    return (a, b), i


def rgs(n: int, maxv: int):
    """Restricted growth strings of length n with at most maxv distinct values."""
    def rec(prefix, m):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for v in range(min(m + 1, maxv)):
            yield from rec(prefix + [v], max(m, v + 1))
    yield from rec([], 0)


def collapsing(law) -> bool:
    lhs, rhs = law
    if is_var(lhs) and lhs not in variables(rhs):
        return True
    if is_var(rhs) and rhs not in variables(lhs):
        return True
    return False


def equations(max_order: int, max_vars: int = 3, min_order: int = 1):
    """Canonical non-trivial, non-collapsing equations with min_order <= total order <= max_order, one per class
    (renaming, side swap, duality), sorted by (order, key).  Returns list of (key, law)."""
    seen = {}
    for total in range(min_order, max_order + 1):
        for a in range(total + 1):
            b = total - a
            if a > b:
                continue
            for sa in shapes(a):
                for sb in shapes(b):
                    na, nb = _leaves(sa), _leaves(sb)
                    for lab in rgs(na + nb, max_vars):
                        lhs, _ = _fill(sa, lab[:na])
                        rhs, _ = _fill(sb, lab[na:])
                        if lhs == rhs:
                            continue
                        law = canon(lhs, rhs)
                        if collapsing(law):
                            continue
                        k = class_key(law)
                        if k not in seen:
                            seen[k] = (total, law)
    return [(k, law) for k, (tot, law) in sorted(seen.items(), key=lambda kv: (kv[1][0], kv[0]))]
