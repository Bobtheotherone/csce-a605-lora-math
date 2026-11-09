"""Phase 5 terms: magma terms over one binary operation (no constants).

A variable is an int >= 0; a product is a 2-tuple (left, right).  A law is a pair (lhs, rhs) of terms.
Canonical form: variables renamed 0, 1, 2, ... in order of first occurrence (lhs, then rhs).
Duality (ETP): the dual of a law reverses every product (mirror image).
"""
from __future__ import annotations

import re
from functools import lru_cache

NAMES = "xyzwuvabcdefghijklmnopqrst"
_TOK = re.compile(r"\s*([A-Za-z][0-9]*|\*|◇|⋄|\(|\)|=|≃)")


def is_var(t) -> bool:
    return isinstance(t, int)


class ParseError(ValueError):
    pass


def _tokens(s: str):
    pos, out = 0, []
    s = s.strip()
    while pos < len(s):
        m = _TOK.match(s, pos)
        if not m:
            raise ParseError(f"bad character at {pos}: {s[pos:pos+10]!r}")
        out.append(m.group(1))
        pos = m.end()
    return out


def _parse_expr(toks, i, env):
    t, i = _parse_atom(toks, i, env)
    while i < len(toks) and toks[i] in ("*", "◇", "⋄"):
        u, i = _parse_atom(toks, i + 1, env)
        t = (t, u)
    return t, i


def _parse_atom(toks, i, env):
    if i >= len(toks):
        raise ParseError("unexpected end")
    tok = toks[i]
    if tok == "(":
        t, i = _parse_expr(toks, i + 1, env)
        if i >= len(toks) or toks[i] != ")":
            raise ParseError("missing )")
        return t, i + 1
    if tok[0].isalpha():
        if tok not in env:
            env[tok] = len(env)
        return env[tok], i + 1
    raise ParseError(f"unexpected token {tok!r}")


def parse_law(s: str):
    """Parse 'lhs = rhs' (operation *, ◇ or ⋄; '=' or '≃'); returns the canonical law."""
    toks = _tokens(s)
    if sum(1 for t in toks if t in ("=", "≃")) != 1:
        raise ParseError("need exactly one '='")
    k = next(j for j, t in enumerate(toks) if t in ("=", "≃"))
    env: dict = {}
    lhs, i = _parse_expr(toks[:k], 0, env)
    if i != k:
        raise ParseError("trailing tokens on the left")
    rhs, j = _parse_expr(toks[k + 1:], 0, env)
    if j != len(toks) - k - 1:
        raise ParseError("trailing tokens on the right")
    return canon(lhs, rhs)


def parse_term(s: str):
    toks = _tokens(s)
    env: dict = {}
    t, i = _parse_expr(toks, 0, env)
    if i != len(toks):
        raise ParseError("trailing tokens")
    return t


def show(t, top=True) -> str:
    if is_var(t):
        return NAMES[t] if t < len(NAMES) else f"v{t}"
    a, b = t
    s = f"{show(a, False)}*{show(b, False)}"
    return s if top else f"({s})"


def show_law(law) -> str:
    return f"{show(law[0])} = {show(law[1])}"


def order(t) -> int:
    return 0 if is_var(t) else 1 + order(t[0]) + order(t[1])


def size(t) -> int:
    return 1 if is_var(t) else 1 + size(t[0]) + size(t[1])


def variables(t, acc=None) -> set:
    acc = set() if acc is None else acc
    if is_var(t):
        acc.add(t)
    else:
        variables(t[0], acc)
        variables(t[1], acc)
    return acc


def var_list(t, acc=None) -> list:
    """Variables in order of first occurrence (left to right)."""
    acc = [] if acc is None else acc
    if is_var(t):
        if t not in acc:
            acc.append(t)
    else:
        var_list(t[0], acc)
        var_list(t[1], acc)
    return acc


def rename(t, m):
    return m[t] if is_var(t) else (rename(t[0], m), rename(t[1], m))


def canon(lhs, rhs):
    order_ = var_list(rhs, var_list(lhs))
    m = {v: i for i, v in enumerate(order_)}
    return rename(lhs, m), rename(rhs, m)


def canon_term(t):
    m = {v: i for i, v in enumerate(var_list(t))}
    return rename(t, m)


def mirror(t):
    return t if is_var(t) else (mirror(t[1]), mirror(t[0]))


def dual(law):
    return canon(mirror(law[0]), mirror(law[1]))


def law_key(law) -> str:
    return show_law(canon(*law))


@lru_cache(maxsize=None)
def class_key(law) -> str:
    """Key invariant under renaming, side swap and duality."""
    lhs, rhs = law
    variants = [canon(lhs, rhs), canon(rhs, lhs)]
    d = (mirror(lhs), mirror(rhs))
    variants += [canon(*d), canon(d[1], d[0])]
    return min(show_law(v) for v in variants)


def subterms(t, acc=None) -> list:
    acc = [] if acc is None else acc
    acc.append(t)
    if not is_var(t):
        subterms(t[0], acc)
        subterms(t[1], acc)
    return acc


def x_isolated(law) -> bool:
    """True iff the law has the ALPS/ETP shape x = T with T a non-variable term."""
    return is_var(law[0]) and not is_var(law[1])
