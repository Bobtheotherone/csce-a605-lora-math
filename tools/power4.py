"""Free-split power check for (v4) (descriptive): for given LOOP laws, the per-target "newly explained" indicators on
T-search with the frozen engine, then the probability that a fresh pool of size N (simulated by subsampling T-search
without replacement) gives LCB_{alpha/m} >= P_MIN.  Horizon ignored (LOOP's D is small).

    python -m tools.power4 --n 273 --m 8 "<law>" ["<law>" ...]   -> runs4/analysis/power4_<hash>.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase4.engine4 import derives  # noqa: E402
from protected.phase4.targets4 import load_targets  # noqa: E402
from protected.phase4.utility4 import ALPHA, P_MIN, cp_lower  # noqa: E402


def _row(args):
    law, kb, targets = args
    lam = L.parse_canonical(law)
    return law, [bool(derives(kb + [lam], L.parse_canonical(t))) for t in targets]


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("laws", nargs="+")
    ap.add_argument("--n", type=int, default=273)
    ap.add_argument("--m", type=int, default=8)
    ap.add_argument("--sims", type=int, default=4000)
    a = ap.parse_args(argv)
    from protected.phase3.run3 import checker
    kb = list(checker().kb("LOOP")[0])
    targets = load_targets("LOOP", "T-search")
    base = np.array([derives(kb, L.parse_canonical(t)) for t in targets])
    with ProcessPoolExecutor(max_workers=min(12, len(a.laws))) as ex:
        rows = dict(ex.map(_row, [(law, kb, targets) for law in a.laws]))
    rng = np.random.default_rng(0)
    alpha = ALPHA / a.m
    need = next(x for x in range(a.n + 1) if cp_lower(x, a.n, alpha) >= P_MIN)
    out = {"n": a.n, "m": a.m, "alpha_each": alpha, "explained_needed": need, "laws": {}}
    for law, r in rows.items():
        ind = np.array(r) & ~base
        draws = np.array([ind[rng.choice(len(ind), a.n, replace=False)].sum() for _ in range(a.sims)])
        out["laws"][law] = {"explained_T_search": int(ind.sum()), "rate": float(ind.mean()),
                            "p_useful_fresh": float((draws >= need).mean())}
        print(f"{ind.sum():4d}/600  p_useful(N={a.n}, m={a.m}) = {(draws >= need).mean():.3f}   {law}", flush=True)
    h = hashlib.sha256(json.dumps([a.laws, a.n, a.m]).encode()).hexdigest()[:8]
    d = LAB / "runs4" / "analysis"
    d.mkdir(parents=True, exist_ok=True)
    (d / f"power4_{h}.json").write_text(json.dumps(out, indent=1))
    print(f"needed explained >= {need} of {a.n} at alpha/m = {alpha:.4g}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
