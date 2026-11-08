H = ("Paraconsistent fine-tuning continued (chain F1 segments 3-4): depth-3/4 accuracy keeps rising with training "
     "on depth <= 2 only (F002: eval d3 0.674, d4 0.652; entail d3 0.863; explosion 0.978).")
T = {"data": "F", "fold": "A", "batch": 16, "lr": 2e-4, "fde_max_depth": 2, "time_cap_s": 38}
E = {"sets": ["F:B"], "n": {"F:B": 2000}}
SPECS = [
    {"id": "F006", "track": "F", "family": "F:fde-sft", "parent": "F002", "hypothesis": H + " Segment 3.",
     "train": {**T, "steps": 80}, "eval": E},
    {"id": "F007", "track": "F", "family": "F:fde-sft", "parent": "F006", "hypothesis": H + " Segment 4.",
     "train": {**T, "steps": 80}, "eval": E},
]
