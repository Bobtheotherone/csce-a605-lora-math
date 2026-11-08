"""Out-of-fold K2 teacher distributions for distillation into the LLM proposer.

    python -m src.teacher A        -> cache/teacher_A.json   (also B, AB)

For each of 5 cluster-parts of the chosen search fold(s), K2 (stacked count-evidence proposer, key set v2) is
fitted on the other parts and scores the held-out part, so no task's own label shapes its target. Targets are
softmax probabilities over T6.4 survivors in canonical candidate order."""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

import numpy as np

from protected.data import load_repair
from . import scorer_gp, stack

LAB = Path(__file__).resolve().parents[1]


def build(folds: str, k: int = 5, source: str = "p1") -> dict:
    from .evaluate import fit_tasks
    scorer_gp.KEYSET["v"] = "v2"
    tasks = fit_tasks({"fit_folds": ["A", "B"] if folds == "AB" else [folds], "fit_source": source})
    part = {t["id"]: int(hashlib.sha256(("teach|" + t["cluster"]).encode()).hexdigest(), 16) % k for t in tasks}
    out = {}
    for p in range(k):
        rest = [t for t in tasks if part[t["id"]] != p]
        held = [t for t in tasks if part[t["id"]] == p]
        model = stack.fit_full(rest, 1e-3, 5)
        for t, s in zip(held, stack.scores_for(rest, model, held)):
            z = s - s.max()
            e = np.where(s > -1e8, np.exp(z), 0.0)
            out[t["id"]] = (e / e.sum()).round(6).tolist()
    return out


if __name__ == "__main__":
    t0 = time.time()
    f = sys.argv[1]
    src = sys.argv[2] if len(sys.argv) > 2 else "p1"
    d = build(f, source=src)
    p = LAB / "cache" / (f"teacher_{f}.json" if src == "p1" else f"teacher_{src}_{f}.json")
    p.write_text(json.dumps(d))
    print(f"teacher {f}: {len(d)} tasks -> {p.name} in {time.time() - t0:.1f}s")
