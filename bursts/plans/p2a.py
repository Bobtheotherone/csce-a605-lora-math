HK = ("R2: K2 (stacked count-evidence proposer, ell_V, countermodel-profile keys) fitted on the phase-2 in-family "
      "search data beats P0 in-family (baseline: 0.117 vs 1.228 on R2:B).")
HD = ("T2: D1 (phase-1 LoRA, ell_V + K2-teacher distillation, never trained on any phase-2 family) transfers to the "
      "held-out families TERN5/PART16 (baseline t-search 0.906 vs P0 1.232); robust to the training fold.")
SK = {"type": "stack", "key_set": "v2", "reg": 1e-3, "k": 5, "fit_source": "p2", "train": None}
H = {"t64_beta": 100.0}
SPECS = [
    {"id": "K201", "track": "R2", "family": "R2:count-statistical", **SK, "fit_folds": ["A"],
     "eval": {"sets": ["R2:B"]}, "hypothesis": HK + " Fit fold A, eval fold B."},
    {"id": "K201x", "track": "R2", "family": "R2:count-statistical", **SK, "fit_folds": ["B"],
     "eval": {"sets": ["R2:A"], "primary": "R2:A"}, "hypothesis": HK + " Mirror: fit fold B, eval fold A."},
    {"id": "T201", "track": "T2", "family": "T2:transfer-lm", "train": None, "adapter": "runs/B039/adapter", "hybrid": H,
     "eval": {"sets": ["T2", "T2:TERN5", "T2:PART16"]}, "hypothesis": HD + " Adapter trained on phase-1 fold A."},
    {"id": "T201x", "track": "T2", "family": "T2:transfer-lm", "train": None, "adapter": "runs/B039x3/adapter",
     "hybrid": H, "eval": {"sets": ["T2", "T2:TERN5", "T2:PART16"]}, "hypothesis": HD + " Adapter trained on phase-1 fold B."},
]
