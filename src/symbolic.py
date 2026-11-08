"""Typed genetic programming with parsimony (S track: symbolic discovery).

Expressions are trees over named real features, constants and the operators
    + - * / (protected) log1p|.| min max sqrt|.|   (all total functions)
Two objectives:
  mode "bound": find f with  y <= f(x) on EVERY sample (hard constraint) minimising mean(f - y) + lam * size
                (discovering tighter valid bounds; validity is re-checked on fresh adversarial samples)
  mode "fit"  : minimise mean |f - y| + lam * size  (symbolic regression)
Deterministic given the seed.  CPU only (numpy)."""
from __future__ import annotations

import json
import math
import random
import time

import numpy as np

BIN = ["+", "-", "*", "/", "min", "max"]
UN = ["log1p", "sqrt"]


def ev(node, X: dict) -> np.ndarray:
    k = node[0]
    if k == "x":
        return X[node[1]]
    if k == "c":
        return np.full_like(next(iter(X.values())), node[1], dtype=np.float64)
    if k in UN:
        a = ev(node[1], X)
        return np.log1p(np.abs(a)) if k == "log1p" else np.sqrt(np.abs(a))
    a, b = ev(node[1], X), ev(node[2], X)
    with np.errstate(all="ignore"):
        if k == "+":
            return a + b
        if k == "-":
            return a - b
        if k == "*":
            return a * b
        if k == "/":
            return np.where(np.abs(b) > 1e-12, a / np.where(np.abs(b) > 1e-12, b, 1.0), 1e6)
        if k == "min":
            return np.minimum(a, b)
        return np.maximum(a, b)


def size(node) -> int:
    return 1 if node[0] in ("x", "c") else 1 + sum(size(c) for c in node[1:])


def show(node) -> str:
    k = node[0]
    if k == "x":
        return node[1]
    if k == "c":
        return f"{node[1]:.4g}"
    if k in UN:
        return f"{k}({show(node[1])})"
    if k in ("min", "max"):
        return f"{k}({show(node[1])}, {show(node[2])})"
    return f"({show(node[1])} {k} {show(node[2])})"


def rand_tree(rng, feats, depth):
    if depth == 0 or rng.random() < 0.3:
        if rng.random() < 0.75:
            return ("x", rng.choice(feats))
        return ("c", rng.choice([0.5, 1.0, 2.0, rng.uniform(-2, 2)]))
    if rng.random() < 0.2:
        return (rng.choice(UN), rand_tree(rng, feats, depth - 1))
    return (rng.choice(BIN), rand_tree(rng, feats, depth - 1), rand_tree(rng, feats, depth - 1))


def subtrees(node, path=()):
    yield path, node
    if node[0] not in ("x", "c"):
        for i, ch in enumerate(node[1:], 1):
            yield from subtrees(ch, path + (i,))


def replace(node, path, new):
    if not path:
        return new
    lst = list(node)
    lst[path[0]] = replace(node[path[0]], path[1:], new)
    return tuple(lst)


def mutate(rng, node, feats):
    paths = list(subtrees(node))
    p, sub = rng.choice(paths)
    r = rng.random()
    if r < 0.5:
        return replace(node, p, rand_tree(rng, feats, 2))
    if r < 0.75 and sub[0] == "c":
        return replace(node, p, ("c", sub[1] * math.exp(rng.gauss(0, 0.3)) + rng.gauss(0, 0.05)))
    if r < 0.9:
        return replace(node, p, (rng.choice(BIN), sub, rand_tree(rng, feats, 1)))
    return replace(node, p, ("x", rng.choice(feats)))


def crossover(rng, a, b):
    pa, _ = rng.choice(list(subtrees(a)))
    _, sb = rng.choice(list(subtrees(b)))
    return replace(a, pa, sb)


def fitness(node, X, y, mode, lam):
    f = ev(node, X)
    if mode == "custom":                      # y is a callable: f-values -> loss (lower is better)
        val = y(f)
        return (float(val) + lam * size(node), float(val)) if np.isfinite(val) else (float("inf"), None)
    if not np.all(np.isfinite(f)):
        return float("inf"), None
    if mode == "bound":
        viol = np.mean(y > f + 1e-9)
        if viol > 0:
            return 1e3 + 1e3 * viol, None
        return float(np.mean(f - y) + lam * size(node)), float(np.mean(f - y))
    err = float(np.mean(np.abs(f - y)))
    return err + lam * size(node), err


def gp(X: dict, y: np.ndarray, mode="bound", lam=1e-3, pop=300, gens=200, seed=0, time_cap=50.0,
       seeds: list | None = None, max_size=25):
    rng = random.Random(seed)
    feats = sorted(X)
    P = [rand_tree(rng, feats, 3) for _ in range(pop)] + list(seeds or [])
    t0 = time.time()
    scored = []
    for g in range(gens):
        scored = []
        for ind in P:
            if size(ind) > max_size:
                continue
            fit, raw = fitness(ind, X, y, mode, lam)
            scored.append((fit, raw, ind))
        scored.sort(key=lambda z: z[0])
        if time.time() - t0 > time_cap:
            break
        elite = [s[2] for s in scored[: pop // 10]]
        nxt = list(elite)
        while len(nxt) < pop:
            a = min(rng.sample(scored, 5), key=lambda z: z[0])[2]
            if rng.random() < 0.4:
                b = min(rng.sample(scored, 5), key=lambda z: z[0])[2]
                child = crossover(rng, a, b)
            else:
                child = mutate(rng, a, feats)
            nxt.append(child)
        P = nxt
    best = scored[0]
    return {"expr": show(best[2]), "tree": best[2], "fitness": best[0], "raw": best[1], "size": size(best[2]),
            "gens": g + 1, "time_s": round(time.time() - t0, 2),
            "top": [(show(s[2]), s[0], s[1], size(s[2])) for s in scored[:10]]}


# ------------------------------------------------------------------ effort features (paper T12.3)
def effort_features(score_list, valid_list):
    """features of the proposer distribution q = softmax(scores) relevant to the effort bound."""
    from protected.metric import first_valid_rank, softmax_logq
    F = {"qV": [], "qmax_V": [], "qmax_all": [], "K": [], "nV": [], "H": [], "Iinv": [], "Iex": [], "maxinv": []}
    y = []
    for s, v in zip(score_list, valid_list):
        lq = softmax_logq(s)
        q = np.exp(lq)
        inV = np.zeros(len(s), dtype=bool)
        inV[list(v)] = True
        a = int(np.argmax(s))
        F["qV"].append(q[inV].sum())
        F["qmax_V"].append(q[inV].max())
        F["qmax_all"].append(q.max())
        F["K"].append(len(s))
        F["nV"].append(len(v))
        F["H"].append(float(-(q * lq).sum()))
        F["Iinv"].append(q[~inV].sum())                                   # invalid mass, summed directly (stable)
        mi = (not inV[a]) and q[a] > q[inV].max()
        F["maxinv"].append(float(mi))
        F["Iex"].append(q[~inV].sum() - (q[a] if mi else 0.0) if not mi else np.delete(q, a)[~np.delete(inV, a)].sum())
        y.append(first_valid_rank(s, v))
    return {k: np.array(v, dtype=np.float64) for k, v in F.items()}, np.array(y, dtype=np.float64)


def adversarial_effort_samples(n, seed=0, K_range=(2, 24)):
    """random proposer distributions designed to stress bounds (peaked, flat, tied, adversarial orderings)."""
    rng = np.random.default_rng(seed)
    S, V = [], []
    for i in range(n):
        K = int(rng.integers(K_range[0], K_range[1] + 1))
        mode = i % 4
        if mode == 0:
            s = rng.normal(size=K) * rng.uniform(0.01, 8)
        elif mode == 1:
            s = np.round(rng.normal(size=K) * 2) / 2            # many ties
        elif mode == 2:
            s = np.sort(rng.exponential(size=K))[::-1] * rng.uniform(0.1, 10)
        else:
            s = np.zeros(K)
            s[rng.integers(0, K)] = rng.uniform(0, 10)
        nv = int(rng.integers(1, min(K, 6) + 1))
        if mode == 2:
            v = list(rng.choice(np.arange(K // 2, K), size=min(nv, K - K // 2), replace=False))   # valid ranked low
        else:
            v = list(rng.choice(K, size=nv, replace=False))
        S.append(s)
        V.append(v)
    return S, V


if __name__ == "__main__":
    import sys
    cfg = json.loads(open(sys.argv[1]).read())
    print(json.dumps(cfg))
