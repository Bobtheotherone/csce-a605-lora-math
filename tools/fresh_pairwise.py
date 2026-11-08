"""Post-hoc pairwise comparisons on a BURNED phase-2 fresh set from the per-item losses stored by protected.confirm2
(no rescoring, no new access to any pool). Usage: python tools/fresh_pairwise.py T2 0 "candidate:control:Z0H" ...
Each pair "a:b" reports gain = mean(loss_b - loss_a) > 0 when a is better, cluster bootstrap, and per-family splits."""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from protected import metric  # noqa: E402

LAB = Path(__file__).resolve().parents[1]
track, set_id = sys.argv[1], sys.argv[2]
d = json.loads((LAB / "protected" / "ledger2" / f"fresh_items_{track}_{set_id}.json").read_text())
cl = np.array(d["clusters"])
fam = np.array([c.split("|")[0] for c in d["clusters"]])
out = {}
for pair in sys.argv[3:]:
    parts = pair.split("|")
    a, b = parts[0], parts[1]
    La, Lb = np.array(d["losses"][a]), np.array(d["losses"][b])
    row = {"all": metric.cluster_paired_bootstrap(Lb, La, cl, 2000, 0)}
    for f in sorted(set(fam)):
        m = fam == f
        row[f] = metric.cluster_paired_bootstrap(Lb[m], La[m], cl[m], 2000, 0)
    out[f"{a} better than {b}"] = {k: {kk: round(v[kk], 4) for kk in ("gain", "frac_pos", "q10", "q90", "n_items", "n_clusters")}
                                   for k, v in row.items()}
print(json.dumps(out, indent=1))
(LAB / "bursts" / "results" / f"pairwise_{track}_{set_id}.json").write_text(json.dumps(out, indent=1))
