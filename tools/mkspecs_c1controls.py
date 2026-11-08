"""Specs: T-track cross-fit evals for C1 (B007, B008) and the label-shuffled negative-control chain N1 (A+B)."""
import json
from pathlib import Path

D = Path(__file__).resolve().parents[1] / "bursts" / "specs"
H = {"t64_beta": 100.0}


def w(spec):
    (D / f"{spec['id']}.json").write_text(json.dumps(spec, indent=1))


w({"id": "B007", "track": "T", "family": "T:transfer-eval", "parent": None, "train": None,
   "adapter": "runs/B006/adapter", "hybrid": H, "eval": {"sets": ["T"]},
   "hypothesis": "T cross-fit 1/2: the C1 recipe trained on fold A transfers to WORD8 (beats P0 on t-search)."})
w({"id": "B008", "track": "T", "family": "T:transfer-eval", "parent": None, "train": None,
   "adapter": "runs/B006x3/adapter", "hybrid": H, "eval": {"sets": ["T"]},
   "hypothesis": "T cross-fit 2/2: the C1 recipe trained on fold B transfers to WORD8."})
steps = [79, 84, 100, 100]
prev = None
for k, s in enumerate(steps):
    sid = f"N1s{k}"
    w({"id": sid, "track": "R", "family": "R:negative-control", "parent": prev,
       "train": {"data": "R", "fold": "AB", "steps": s, "batch": 8, "lr": 2e-4, "r": 16, "alpha": 32,
                 "loss": "validset", "time_cap_s": 60, "label_shuffle": True},
       "hybrid": H, "eval": {"sets": []},
       "hypothesis": "Negative control N1: the C1 recipe on folds A+B with certified labels replaced by fixed random "
                     "candidate sets of the same size; must NOT beat P0 on fresh data (gains come from certified labels)."})
    prev = sid
print("ok")
