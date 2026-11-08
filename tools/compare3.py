"""Descriptive comparison of systems on the SAME search-split work tasks by the secondary metric Y_iv (number of
distinct certified (i)-(iv) records credited to finder tasks), with a paired cluster bootstrap over work clusters
(2000 resamples, seed 0).  Never an acceptance test (acceptance is gate3 -> confirm3 on Y).

    python -m tools.compare3 <name> sysA=runs3/<idA>/<dir> sysB=runs3/<idB>/<dir> [...] [--max-clusters 10]
Writes runs3/analysis/compare_<name>.json."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3.tasks3 import load_held3  # noqa: E402
from tools.run_search3 import subset  # noqa: E402


def load(d):
    recs = {}
    for f in Path(d).glob("certified_*.json"):
        recs.update(json.loads(f.read_text()))
    return recs


def main(argv):
    name = argv[0]
    mc = 10
    pairs = []
    for a in argv[1:]:
        if a.startswith("--max-clusters"):
            continue
        if "=" in a:
            k, v = a.split("=", 1)
            pairs.append((k, v))
    if "--max-clusters" in argv:
        mc = int(argv[argv.index("--max-clusters") + 1])
    work = subset(load_held3("W-search"), mc) if mc else load_held3("W-search")
    clusters = sorted({t["cluster"] for t in work})
    cidx = {c: i for i, c in enumerate(clusters)}
    tclu = {t["id"]: cidx[t["cluster"]] for t in work}
    rng = np.random.default_rng(0)
    draws = rng.integers(0, len(clusters), size=(2000, len(clusters)))
    counts = np.stack([np.bincount(d, minlength=len(clusters)) for d in draws])
    boots, info = {}, {}
    for sysname, d in pairs:
        recs = load(LAB / d)
        cert = [k for k, r in recs.items() if r.get("status") == "certified"]
        inc = np.zeros((len(cert), len(clusters)), dtype=bool)
        for i, k in enumerate(cert):
            for tid in recs[k].get("finders", []):
                if tid in tclu:
                    inc[i, tclu[tid]] = True
        boots[sysname] = ((counts[:, None, :] > 0) & inc[None]).any(2).sum(1).astype(float) if len(cert) else np.zeros(2000)
        by = {}
        for k in cert:
            by[k.split("||")[0]] = by.get(k.split("||")[0], 0) + 1
        own = sum(1 for k in cert if not recs[k].get("cross_domain"))
        info[sysname] = {"dir": d, "Y_iv": len(cert), "Y_iv_found": own, "by_class": by,
                         "in_other_corpus": sum(1 for k in cert if recs[k].get("corpus_classes")),
                         "ci95": [float(np.quantile(boots[sysname], 0.025)), float(np.quantile(boots[sysname], 0.975))]}
    names = [p[0] for p in pairs]
    comp = {}
    for i, a in enumerate(names):
        for b in names[i + 1:]:
            dlt = boots[a] - boots[b]
            comp[f"{a} - {b}"] = {"mean": float(dlt.mean()), "q025": float(np.quantile(dlt, 0.025)),
                                  "q975": float(np.quantile(dlt, 0.975)), "frac_pos": float((dlt > 0).mean())}
    out = {"n_clusters": len(clusters), "n_tasks": len(work), "systems": info, "paired": comp}
    p = LAB / "runs3" / "analysis" / f"compare_{name}.json"
    p.write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
