"""Analysis probes (no protected pools touched).

    python -m src.probes depth      # FDE extrapolation: eval items of depth 5-6 generated OUTSIDE the protected stream
    python -m src.probes t64        # does the trained LLM proposer put mass on T6.4-excluded candidates (plain scoring)?
"""
from __future__ import annotations

import json
import random
import sys
from pathlib import Path

import numpy as np

from protected import fde, metric
from protected.data import load_repair
from . import evaluate as E
from . import lm

LAB = Path(__file__).resolve().parents[1]


def depth_probe():
    rng = random.Random(777_000)            # independent seed; depths 5-6 never occur in the protected stream (<= 4)
    items = []
    for d in (5, 6):
        for _ in range(600):
            r = fde.label(fde.gen_eval(rng, d, rng.randint(2, 4)))
            if r["depth"] == d:
                items.append(r)
    out = {"n": len(items)}
    for name, spec in (("Z0", {"adapter": None}), ("F1", {"adapter": "runs/F007f3/adapter"})):
        model, tok = lm.load("Qwen3-0.6B", spec["adapter"])
        p = E.fde_probs(model, tok, items, None)
        m, _ = E.fde_metrics(items, p)
        out[name] = {k: m["acc_by_slice"].get(k) for k in ("eval", "eval_d5", "eval_d6", "eval_classical_input")}
        del model
    return out


def t64_probe():
    B = load_repair("search", "B")
    out = {}
    for name, ad in (("zero-shot", None), ("C1 fold-A (B006)", "runs/B006/adapter"), ("D1 distilled (B039)", "runs/B039/adapter")):
        model, tok = lm.load("Qwen3-0.6B", ad)
        sc = E.repair_scores(model, tok, B, None, None)
        mass, top = [], []
        for t, s in zip(B, sc):
            q = np.exp(metric.softmax_logq(s))
            ex = E.t64_prior(t) == 0
            mass.append(q[ex].sum())
            top.append(bool(ex[int(np.argmax(s))]))
        m, _ = E.repair_metrics(B, sc)
        out[name] = {"mass_on_T64_excluded": float(np.mean(mass)), "top1_is_T64_excluded": float(np.mean(top)),
                     "plain_MLR": m["MLR"], "uniform_reference_mass": 0.5}
        del model
    return out


if __name__ == "__main__":
    which = sys.argv[1]
    res = depth_probe() if which == "depth" else t64_probe()
    (LAB / "bursts" / "results" / f"probe_{which}.json").write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))
