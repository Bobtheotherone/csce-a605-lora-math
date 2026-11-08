"""PROTECTED (phase 4). Criterion (v4): usefulness as a lemma (PHASE4_PLAN §2).

explained(lam) = #{t in T_K : E(KB_K + {lam}, t) and not E(KB_K, t)}   (engine4, frozen)
LCB = one-sided exact Clopper-Pearson lower bound of explained/N at level alpha/m (Bonferroni over the m (i)-(iv)
records of the evaluation); useful iff LCB >= P_MIN and the T9.3 break-even horizon D/LCB <= HORIZON theorems,
D = (k * |W_K|) / (number of the system's (i)-(iv) records in K) + 2 verifier calls.
"""
from __future__ import annotations

import math

from ..phase3 import laws3 as L
from .engine4 import derives

P_MIN = 0.02
HORIZON = 10_000
ALPHA = 0.05


def _upper_tail(x: int, n: int, p: float) -> float:
    """P(X >= x) for X ~ Bin(n, p), log-space."""
    if p <= 0:
        return 0.0 if x > 0 else 1.0
    if p >= 1:
        return 1.0
    lp, lq = math.log(p), math.log1p(-p)
    terms = [math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * lp + (n - k) * lq
             for k in range(x, n + 1)]
    mx = max(terms)
    return math.exp(mx) * sum(math.exp(t - mx) for t in terms)


def cp_lower(x: int, n: int, alpha: float) -> float:
    """exact one-sided Clopper-Pearson lower confidence bound for a binomial proportion."""
    if x <= 0 or n <= 0:
        return 0.0
    lo, hi = 0.0, x / n
    for _ in range(80):
        mid = (lo + hi) / 2
        if _upper_tail(x, n, mid) < alpha:
            lo = mid
        else:
            hi = mid
    return lo


_BASE = {}


def baseline(kb: list, targets: list, tag: str) -> list:
    """E(KB, t) for every target (cached per (tag, pool))."""
    key = (tag, tuple(targets))
    if key not in _BASE:
        _BASE[key] = [derives(kb, L.parse_canonical(t)) for t in targets]
    return _BASE[key]


def lemma_utility(lam, kb: list, targets: list, base: list, alpha: float, cost: float) -> dict:
    expl = []
    for t, b in zip(targets, base):
        if b:
            continue
        if derives(kb + [lam], L.parse_canonical(t)):
            expl.append(t)
    n = len(targets)
    lcb = cp_lower(len(expl), n, alpha)
    horizon = (cost / lcb) if lcb > 0 else float("inf")
    return {"n_targets": n, "explained": len(expl), "rate": len(expl) / max(1, n), "lcb": lcb, "alpha": alpha,
            "cost": cost, "breakeven_horizon": horizon, "examples": expl[:5],
            "useful": bool(lcb >= P_MIN and horizon <= HORIZON)}
