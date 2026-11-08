"""Counterfactual design analysis (FREE U-search; analysis only): if the rule language could state STRUCTURE-level
implications (forall H) => (forall Q) — certified exactly from the truth tables — how useful would single rules be?
For every R3-violator pair (H, Q) on U-search (H implies Q in K at every enumerated size): the number of tasks and
clusters in which refuting H changes the rank of the first certified repair, and the single-rule utility under the
frozen (v) machinery (T9.3 value with the minimum cost D = 2, Bonferroni over all pairs).  Writes
runs3/analysis/structure_level_usearch.json."""
from __future__ import annotations

import collections
import json
import math
import sys
from pathlib import Path

import numpy as np

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected import metric as M  # noqa: E402
from protected.phase3 import rules3 as R  # noqa: E402
from protected.phase3.tasks3 import load_held3  # noqa: E402


def main():
    U = load_held3("U-search")
    out = {}
    for c in ("AFF", "QND", "LOOP"):
        tasks = [t for t in U if t["class"] == c]
        effect = collections.defaultdict(list)            # (H, Q) -> [(task index, cluster, saving)]
        for i, t in enumerate(tasks):
            b, _, menu, imp = R._prep(t)
            r0 = M.first_valid_rank(b, t["valid"])
            for j in np.flatnonzero(imp):
                s = b.copy()
                s[j] -= 10.0
                r1 = M.first_valid_rank(s, t["valid"])
                effect[(t["menu"][j], t["Q"])].append((i, t["cluster"], r0 - r1))
        pairs = list(effect)
        m = len(pairs)
        clusters = sorted({t["cluster"] for t in tasks})
        cidx = {x: k for k, x in enumerate(clusters)}
        useful_b, useful_05, n_clusters_helped = 0, 0, []
        rng = np.random.default_rng(0)
        nb = 20000
        draws = rng.integers(0, len(clusters), size=(nb, len(clusters)))
        mult = np.stack([np.bincount(d, minlength=len(clusters)) for d in draws]).astype(float)
        Nc = np.bincount([cidx[t["cluster"]] for t in tasks], minlength=len(clusters)).astype(float)
        for p in pairs:
            Sc = np.zeros(len(clusters))
            for i, cl, sv in effect[p]:
                Sc[cidx[cl]] += sv
            n_clusters_helped.append(int((Sc > 0).sum()))
            if not Sc.any():
                continue
            v = len(tasks) * (mult @ Sc) / (mult @ Nc) - 2.0
            useful_05 += float(np.quantile(v, 0.05)) > 0
            useful_b += float(np.quantile(v, 0.05 / m)) > 0
        hist = collections.Counter(n_clusters_helped)
        out[c] = {"tasks": len(tasks), "clusters": len(clusters), "violator_pairs": m,
                  "pairs_changing_a_rank": int(sum(1 for x in n_clusters_helped if x > 0)),
                  "max_clusters_helped_by_one_pair": int(max(n_clusters_helped) if n_clusters_helped else 0),
                  "clusters_helped_histogram": {str(k): v for k, v in sorted(hist.items())},
                  "useful_alpha05_D2": int(useful_05), "useful_bonferroni_D2": int(useful_b),
                  "bootstrap": nb}
        print(c, json.dumps(out[c]), flush=True)
    p = LAB / "runs3" / "analysis" / "structure_level_usearch.json"
    p.write_text(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
