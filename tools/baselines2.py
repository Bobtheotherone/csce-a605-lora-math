"""Phase-2 baselines on FREE pools only (R2:B in-family fold B; T2 held-out families TERN5 / PART16)."""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from protected import metric                      # noqa: E402
from protected.data2 import load_repair2          # noqa: E402
from src import evaluate as E                     # noqa: E402

LAB = Path(__file__).resolve().parents[1]
sets = {"R2:B": load_repair2("search", "B"), "R2:A": load_repair2("search", "A")}
T2 = load_repair2("t-search")
sets["T2"] = T2
sets["T2:TERN5"] = [t for t in T2 if t["family"] == "TERN5"]
sets["T2:PART16"] = [t for t in T2 if t["family"] == "PART16"]
H = {"t64_beta": 100.0}
specs = {
    "random": None,
    "P0 (T6.4 + random)": {"type": "t64_random", "seed": 0},
    "Z0H zero-shot LLM + T6.4": {"type": "lm", "adapter": None, "hybrid": H},
    "C1 phase-1 LoRA + T6.4 (zero-shot on new families)": {"type": "lm", "adapter": "runs/B006f3/adapter", "hybrid": H},
    "D1 phase-1 distilled LoRA + T6.4": {"type": "lm", "adapter": "runs/B039f3/adapter", "hybrid": H},
    "K1 count, fit p2 fold A": {"type": "count", "alpha": 0.5, "fit_folds": ["A"], "fit_source": "p2", "hybrid": H},
    "K2 stack, fit p2 fold A": {"type": "stack", "key_set": "v2", "reg": 1e-3, "k": 5, "fit_folds": ["A"], "fit_source": "p2"},
    "K2 stack, fit p1+p2 fold A": {"type": "stack", "key_set": "v2", "reg": 1e-3, "k": 5, "fit_folds": ["A"], "fit_source": "p12"},
}
out = {}
for name, spec in specs.items():
    out[name] = {}
    for sname, items in sets.items():
        if sname == "R2:A" and "fit p" in name:
            continue                                  # fold A is the fit fold for these
        if spec is None:
            s = [np.random.default_rng(i).random(len(t["candidates"])) for i, t in enumerate(items)]
        else:
            s = E.score_for_gate(spec, items, "repair")
        lr = metric.ln_ranks(s, [t["valid"] for t in items])
        out[name][sname] = {"MLR": round(float(lr.mean()), 4), "p@1": round(float(np.mean(lr == 0)), 3), "n": len(items),
                            "clusters": len({t["cluster"] for t in items})}
    print(name, json.dumps({k: (v["MLR"], v["p@1"]) for k, v in out[name].items()}), flush=True)
(LAB / "bursts" / "results" / "baselines2.json").write_text(json.dumps(out, indent=1))
