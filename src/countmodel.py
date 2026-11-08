"""Non-neural statistical proposer (S track baseline): smoothed log-odds of 'H is a certified repair' over
literal co-occurrence keys learned from a training fold, plus T6.4 hard pruning.  Public features only.

    python -m src.countmodel <id> [alpha]      -> bursts/results/<id>.json  (train fold A, eval R:B and T)
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import defaultdict
from pathlib import Path

import numpy as np

from protected import metric
from protected.data import load_repair
from . import evaluate as E

LAB = Path(__file__).resolve().parents[1]


def keys(t, H, key_set="v1"):
    f, ax = t["family"], t["axiom"] or "-"
    Q = tuple(t["Q"])
    H = tuple(H)
    ks = [("FQH", f, ax, Q, H), ("FQH0", f, Q, H), ("FH", f, ax, H)]
    for p in t["P"]:
        ks.append(("FPQH", f, ax, tuple(p), Q, H))
        ks.append(("FPQH0", f, tuple(p), Q, H))
        ks.append(("FPH", f, ax, tuple(p), H))
    if len(t["P"]) == 2:
        ks.append(("FPPQH", f, ax, tuple(map(tuple, t["P"])), Q, H))
    if key_set == "v2":
        # the checked countermodel's full property profile (public input, shared across premise clusters)
        cmb = "".join("1" if t["cm_profile"][k] else "0" for k in sorted(t["cm_profile"]))
        ks.append(("CMQH", f, ax, cmb, Q, H))
        ks.append(("CMH", f, ax, cmb, H))
    return ks


class CountModel:
    def __init__(self, alpha=0.5, weights=None, key_set="v1"):
        self.alpha = alpha
        self.n = defaultdict(lambda: [0, 0])
        self.w = weights or {}
        self.key_set = key_set

    def fit(self, tasks):
        for t in tasks:
            V = set(t["valid"])
            for j, H in enumerate(t["candidates"]):
                for k in keys(t, H, self.key_set):
                    self.n[k][1 if j in V else 0] += 1
        return self

    def score(self, t):
        s = np.zeros(len(t["candidates"]))
        for j, H in enumerate(t["candidates"]):
            for k in keys(t, H, self.key_set):
                neg, pos = self.n.get(k, (0, 0))
                s[j] += self.w.get(k[0], 1.0) * math.log((pos + self.alpha) / (neg + self.alpha))
        return s


def run(bid, alpha=0.5, key_set="v1"):
    t0 = time.time()
    A = load_repair("search", "A")
    cm = CountModel(alpha, key_set=key_set).fit(A)
    out = {"id": bid, "track": "S", "family": "S:scorer-count", "alpha": alpha, "key_set": key_set, "eval": {}}
    for name, items in (("R:B", load_repair("search", "B")), ("T", load_repair("t-search"))):
        sc = [E.combine(t, cm.score(t), {"t64_beta": 100.0}) for t in items]
        m, loss = E.repair_metrics(items, sc)
        out["eval"][name] = {k: m[k] for k in ("n", "MLR", "p@1", "p@3", "MLR_by_family", "counterfactual")}
    out["time_s"] = round(time.time() - t0, 1)
    (LAB / "bursts" / "results" / f"{bid}.json").write_text(json.dumps(out, indent=1, default=str))
    return out


if __name__ == "__main__":
    o = run(sys.argv[1], float(sys.argv[2]) if len(sys.argv) > 2 else 0.5, sys.argv[3] if len(sys.argv) > 3 else "v1")
    print(f"{o['id']} [S/count alpha={o['alpha']}] {o['time_s']}s | R:B MLR {o['eval']['R:B']['MLR']:.3f} "
          f"p@1 {o['eval']['R:B']['p@1']:.3f} | T MLR {o['eval']['T']['MLR']:.3f} | by family "
          f"{json.dumps({k: round(v, 3) for k, v in o['eval']['R:B']['MLR_by_family'].items()})}")
