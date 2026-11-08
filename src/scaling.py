"""S-track: data-scaling law of verification-conditioned proposers.

    python -m src.scaling <id>

Fit K1 (count, v1 keys) and K2 (stacked, v2 keys) on nested cluster subsets of search fold A (fractions of its
clusters, chosen by a fixed hash order), evaluate MLR on fold B, and fit MLR(n) = a + b * n^(-c) (n = number of
certified training tasks) by least squares; report the fitted law and its leave-last-point-out prediction."""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import curve_fit

from protected import metric
from protected.data import load_repair
from . import scorer_gp, stack
from .countmodel import CountModel
from . import evaluate as E

LAB = Path(__file__).resolve().parents[1]
FRACS = [0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 1.0]


def law(n, a, b, c):
    return a + b * np.power(n, -c)


def run(bid):
    t0 = time.time()
    A, B = load_repair("search", "A"), load_repair("search", "B")
    cl = sorted({t["cluster"] for t in A}, key=lambda c: hashlib.sha256(("scale|" + c).encode()).hexdigest())
    rows = []
    for f in FRACS:
        keep = set(cl[:max(1, int(round(f * len(cl))))])
        sub = [t for t in A if t["cluster"] in keep]
        cm = CountModel(0.5).fit(sub)
        s1 = [E.combine(t, cm.score(t) + 1e-6 * E._hash_noise(t, 0), {"t64_beta": 100.0}) for t in B]
        k1 = float(metric.ln_ranks(s1, [t["valid"] for t in B]).mean())
        scorer_gp.KEYSET["v"] = "v2"
        model = stack.fit_full(sub, 1e-3, 5)
        s2 = stack.scores_for(sub, model, B)
        k2 = float(metric.ln_ranks(s2, [t["valid"] for t in B]).mean())
        rows.append({"frac": f, "n_clusters": len(keep), "n_tasks": len(sub), "K1_MLR": k1, "K2_MLR": k2})
        print(rows[-1], flush=True)
    out = {"id": bid, "track": "S", "family": "S:scaling-law", "rows": rows}
    n = np.array([r["n_tasks"] for r in rows], dtype=float)
    for key in ("K1_MLR", "K2_MLR"):
        y = np.array([r[key] for r in rows])
        try:
            p, _ = curve_fit(law, n, y, p0=[0.05, 5.0, 0.5], maxfev=20000)
            p_lo, _ = curve_fit(law, n[:-1], y[:-1], p0=[0.05, 5.0, 0.5], maxfev=20000)
            out[key + "_law"] = {"a": p[0], "b": p[1], "c": p[2],
                                 "rmse": float(np.sqrt(np.mean((law(n, *p) - y) ** 2))),
                                 "pred_last_from_rest": float(law(n[-1], *p_lo)), "actual_last": float(y[-1]),
                                 "n_for_half_gap": float((2 * p[1] / max(1e-9, (law(n[-1], *p) - p[0]))) ** (1 / p[2]))
                                 if p[2] > 0 else None}
        except Exception as e:                       # noqa: BLE001
            out[key + "_law"] = {"error": str(e)}
    out["time_s"] = round(time.time() - t0, 1)
    (LAB / "bursts" / "results" / f"{bid}.json").write_text(json.dumps(out, indent=1))
    return out


if __name__ == "__main__":
    o = run(sys.argv[1])
    print(json.dumps({k: v for k, v in o.items() if k.endswith("_law")}, indent=1), f"\ntime {o['time_s']}s")
