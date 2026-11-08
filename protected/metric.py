"""PROTECTED. Metrics for every track (frozen before the loop; never edited inside it).

Repair track (paper T12.3): the proposer gives a score s_j to every candidate hypothesis; the kernel checks
candidates in decreasing-score order.  Effort = rank of the first certified repair, with PESSIMISTIC tie-break
(ties with the best valid candidate are checked first):   rank = 1 + #{j not in V : s_j >= max_{i in V} s_i}.
Primary metric MLR = mean ln(rank)  (lower is better; 0 = always first).  p@B = Pr[rank <= B].
Counterfactual (paper T12.4) on pairs with DISJOINT certified sets: Sens, PairAcc, BothCorrect.
FDE track: per-item error 1[argmax != label].
Uncertainty: cluster paired bootstrap of per-item differences; robust fitness q10 = 10th percentile.
"""
from __future__ import annotations

import math
from typing import Dict, Iterable, List, Sequence

import numpy as np


def first_valid_rank(scores: Sequence[float], valid: Iterable[int]) -> int:
    s = np.asarray(scores, dtype=np.float64)
    V = np.zeros(len(s), dtype=bool)
    V[list(valid)] = True
    if not V.any():
        raise ValueError("task without certified repair")
    if not np.all(np.isfinite(s)):
        return int(len(s) - V.sum() + 1)          # non-finite scores count as the worst case
    m = s[V].max()
    return int(1 + np.sum((~V) & (s >= m)))


def ln_ranks(score_list: List[Sequence[float]], valid_list: List[Iterable[int]]) -> np.ndarray:
    return np.array([math.log(first_valid_rank(s, v)) for s, v in zip(score_list, valid_list)])


def p_at(ranks: np.ndarray, B: int) -> float:
    return float(np.mean(np.asarray(ranks) <= B))


def softmax_logq(scores: Sequence[float]) -> np.ndarray:
    s = np.asarray(scores, dtype=np.float64)
    s = s - s.max()
    return s - np.log(np.exp(s).sum())


def effort_bound_check(score_list, valid_list) -> Dict[str, float]:
    """Sanity check of paper T12.3(b,c) on real proposer outputs, with q = softmax(scores) over the K candidates:
    ln rank <= -ln max_V q  (holds for every task, so the violation count must be 0)."""
    viol, gap, lv = 0, [], []
    for s, v in zip(score_list, valid_list):
        lq = softmax_logq(s)
        r = first_valid_rank(s, v)
        lmax = -max(lq[list(v)])
        lV = -np.log(np.exp(lq[list(v)]).sum())
        if math.log(r) > lmax + 1e-9:
            viol += 1
        gap.append(lmax - math.log(r))
        lv.append(lV)
    return {"violations": viol, "mean_gap_best": float(np.mean(gap)), "mean_ce_validset": float(np.mean(lv))}


def counterfactual(top1: Dict[str, tuple], valid_sets: Dict[str, set], pairs: List[tuple]) -> Dict[str, float]:
    """pairs: unordered (x, x') with disjoint certified sets; top1[x] is the predicted literal (key, sign)."""
    if not pairs:
        return {"n_pairs": 0}
    sens = pa = both = 0.0
    for a, b in pairs:
        ca, cb = top1[a] in valid_sets[a], top1[b] in valid_sets[b]
        sens += top1[a] != top1[b]
        pa += 0.5 * (ca + cb)
        both += ca and cb
    n = len(pairs)
    out = {"n_pairs": n, "Sens": sens / n, "PairAcc": pa / n, "BothCorrect": both / n}
    out["T12.4_holds"] = bool(out["PairAcc"] <= 0.5 + 0.5 * out["Sens"] + 1e-12 and out["BothCorrect"] <= out["Sens"] + 1e-12)
    return out


def cluster_paired_bootstrap(base: Sequence[float], cand: Sequence[float], clusters: Sequence[str],
                             n_boot: int = 2000, seed: int = 0) -> Dict[str, float]:
    """Per-item loss vectors (lower is better). gain = mean(base - cand) > 0 means the candidate is better.
    Clusters are resampled with replacement (the mean is over all items of the resampled clusters)."""
    d = np.asarray(base, dtype=np.float64) - np.asarray(cand, dtype=np.float64)
    _, inv = np.unique(np.asarray(clusters), return_inverse=True)
    S = np.bincount(inv, weights=d)
    N = np.bincount(inv).astype(np.float64)
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(S), size=(n_boot, len(S)))
    boots = S[idx].sum(1) / N[idx].sum(1)
    return {"gain": float(d.mean()), "frac_pos": float((boots > 0).mean()), "q10": float(np.quantile(boots, 0.10)),
            "q90": float(np.quantile(boots, 0.90)), "n_items": int(len(d)), "n_clusters": int(len(S))}


def fde_errors(prob_list: List[Sequence[float]], labels: List[int]) -> np.ndarray:
    return np.array([float(int(np.argmax(p)) != int(y)) for p, y in zip(prob_list, labels)])
