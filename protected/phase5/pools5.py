"""Phase 5 target-law generator (ALPS-style extension) and salted splits.

ALPS (arXiv 2608.15979, sec. 3): seeds are laws already proven Austin; one extension step replaces one occurrence of
a variable v in T (law x = T) by v*w or w*v, w another variable.  Here: seeds = ETP Table 20.1 (10 Austin laws) and
the ALPS-resolved pair E12857/E33436 -- never the calibration laws (Trace-Tree Table 7) and never an open-record law.
w ranges over the law's other variables and one fresh variable.  Laws equivalent (renaming, side swap, duality) to
any law listed in record5 are excluded.  Splits are by a salted hash of the class key.
"""
from __future__ import annotations

import hashlib

from . import record5
from .terms5 import parse_law, class_key, canon, is_var, variables, x_isolated

SALT_DEV = "md-lab-v5-dev|"
SPLITS_DEV = (("train", 0.50), ("search", 0.25), ("reserve", 0.25))


def seeds():
    out = {}
    for k, s in record5.KNOWN_AUSTIN_10.items():
        out[k] = parse_law(s)
    for k in record5.ALPS_RESOLVED:
        out[k] = parse_law(record5.CANDIDATE_96[k])
    return out


def excluded_keys() -> set:
    return {class_key(parse_law(s)) for s in record5.all_order5_listed().values()}


def _leaf_paths(t, path=()):
    if is_var(t):
        yield path, t
        return
    yield from _leaf_paths(t[0], path + (0,))
    yield from _leaf_paths(t[1], path + (1,))


def _replace(t, path, u):
    if not path:
        return u
    return (_replace(t[0], path[1:], u), t[1]) if path[0] == 0 else (t[0], _replace(t[1], path[1:], u))


def extensions(law):
    """All one-step ALPS extensions of x = T (canonicalised; duplicates removed)."""
    lhs, rhs = law
    vs = sorted(variables(lhs) | variables(rhs))
    fresh = max(vs) + 1
    out = {}
    for path, v in _leaf_paths(rhs):
        for w in [u for u in vs if u != v] + [fresh]:
            for new in ((v, w), (w, v)):
                lw = canon(lhs, _replace(rhs, path, new))
                out[class_key(lw)] = lw
    return out


def split_of(key: str, salt: str = SALT_DEV, splits=SPLITS_DEV) -> str:
    h = int(hashlib.sha256((salt + key).encode()).hexdigest()[:12], 16) / 16 ** 12
    acc = 0.0
    for name, frac in splits:
        acc += frac
        if h < acc:
            return name
    return splits[-1][0]


def generate(order_from_seeds: int = 1, base=None):
    """Laws obtained from the seeds by exactly order_from_seeds extension steps (as a dict key -> law), excluding
    record laws.  base: optional dict of laws to extend instead of the seeds."""
    excl = excluded_keys()
    frontier = dict(base) if base is not None else {class_key(l): l for l in seeds().values()}
    for _ in range(order_from_seeds):
        nxt = {}
        for law in frontier.values():
            for k, l in extensions(law).items():
                if k not in excl and x_isolated(l):
                    nxt[k] = l
        frontier = nxt
    return frontier
