"""Curves of the stored adapter runs of p8.covfam (reads runs8/objective/covfam/*.json).  Run from lab/."""
import json
from pathlib import Path

D = Path(__file__).resolve().parent
for g in sorted(D.glob("*_s*.json")):
    r = json.loads(g.read_text())
    print(f"\n{g.name}: rows {r['rows']}, steps {r['steps']}, loss {r['loss_first10']:.2f} -> {r['loss_last10']:.3f}")
    print("  held-out curve (step: mean valid mass):", {c["step"]: round(c["mean_valid_mass"], 5) for c in r["curve"]})
    if r["eq_weights"]:
        print("  eq rounds (step: effective rows of 64, mean Q on training words):",
              {w["step"]: (round(w["effective_rows"], 1), round(w["mean_Q_train"], 4)) for w in r["eq_weights"]})
    print("  held-out:", {k: round(v, 4) for k, v in r["held"].items()})
    print("  train   :", {k: round(v, 4) for k, v in r["train"].items()})
