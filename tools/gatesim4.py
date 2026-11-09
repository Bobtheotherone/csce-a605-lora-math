"""Gate simulator on the FREE split (descriptive; candidate selection only).  For a burst of a LOOP-focused system:
per-target "newly explained" indicators of each certified LOOP record on T-search (frozen engine), then R simulated
gate queries mimicking W-select: c LOOP clusters drawn from the 8 W-search LOOP clusters (the system's records keep only
finders in them), N_CL clusters in all (the rest give no discoveries), N_T targets drawn from T-search; m, D, the CP bound
at alpha/m and the gate's paired cluster bootstrap (incumbent Y = 0, its free-split value) recomputed exactly as
gate4/run4/utility4 do.  Output: P(PASS) for c = 2, 3, 4.

    python -m tools.gatesim4 runs4/<id>/<burst> [--n-targets 298] [--n-clusters 45] [--sims 400]
"""
from __future__ import annotations

import argparse
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3.tasks3 import load_held3  # noqa: E402
from protected.phase4.engine4 import derives  # noqa: E402
from protected.phase4.gate4 import BAR, FRAC  # noqa: E402
from protected.phase4.targets4 import load_targets  # noqa: E402
from protected.phase4.utility4 import ALPHA, HORIZON, P_MIN, cp_lower  # noqa: E402

K = 64


def _row(args):
    key, kb, targets = args
    lam = L.parse_canonical(key)
    return key, [bool(derives(kb + [lam], L.parse_canonical(t))) for t in targets]


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("burst")
    ap.add_argument("--n-targets", type=int, default=298)
    ap.add_argument("--n-clusters", type=int, default=45)
    ap.add_argument("--sims", type=int, default=400)
    a = ap.parse_args(argv)
    cert = json.loads(next(Path(a.burst).glob("certified_*.json")).read_text())
    recs = {k.split("||")[1]: r for k, r in cert.items() if k.startswith("LOOP||") and r["status"] == "certified"}
    others = sum(1 for k, r in cert.items() if not k.startswith("LOOP||") and r["status"] == "certified")
    work = [t for t in load_held3("W-search") if t["class"] == "LOOP"]
    tclu = {t["id"]: t["cluster"] for t in work}
    clusters = sorted({t["cluster"] for t in work})
    per_cluster_tasks = {c: sum(1 for t in work if t["cluster"] == c) for c in clusters}
    from protected.phase3.run3 import checker
    kb = list(checker().kb("LOOP")[0])
    targets = load_targets("LOOP", "T-search")
    base = np.array([derives(kb, L.parse_canonical(t)) for t in targets])
    with ProcessPoolExecutor(max_workers=12) as ex:
        ind = {k: np.array(v) & ~base for k, v in ex.map(_row, [(k, kb, targets) for k in recs])}
    rng = np.random.default_rng(0)
    out = {"burst": a.burst, "n_loop_records": len(recs), "other_records": others, "n_targets": a.n_targets,
           "n_clusters": a.n_clusters, "p_pass": {}, "mean_Y": {}}
    for c in (2, 3, 4):
        passes, ys = 0, []
        for _ in range(a.sims):
            chosen = set(rng.choice(clusters, c, replace=False))
            live = {k: sorted({tclu[f] for f in r["finders"] if tclu.get(f) in chosen}) for k, r in recs.items()}
            live = {k: v for k, v in live.items() if v}
            m = max(1, len(live) + others * c / len(clusters))
            n_tasks = sum(per_cluster_tasks[x] for x in chosen)
            D = K * n_tasks / max(1, len(live)) + 2.0
            tidx = rng.choice(len(targets), a.n_targets, replace=False)
            disc = []
            for k, cl in live.items():
                x = int(ind[k][tidx].sum())
                lcb = cp_lower(x, a.n_targets, ALPHA / m)
                if lcb >= P_MIN and D / lcb <= HORIZON:
                    disc.append(cl)
            ys.append(len(disc))
            cidx = {x: i for i, x in enumerate(sorted(chosen))}
            draws = rng.integers(0, a.n_clusters, size=(1000, a.n_clusters))
            present = np.zeros(1000)
            for cl in disc:
                hit = np.zeros(1000, dtype=bool)
                for x in cl:
                    hit |= (draws == cidx[x]).any(1)
                present += hit
            if present.mean() >= BAR and (present > 0).mean() >= FRAC:
                passes += 1
        out["p_pass"][c] = passes / a.sims
        out["mean_Y"][c] = float(np.mean(ys))
        print(f"c = {c} LOOP clusters: P(PASS) = {passes / a.sims:.3f}   mean Y = {np.mean(ys):.2f}", flush=True)
    d = LAB / "runs4" / "analysis"
    (d / f"gatesim_{Path(a.burst).parent.name}_{Path(a.burst).name}.json").write_text(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
