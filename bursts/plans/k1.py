H = ("NEW (non-neural, verification-conditioned): smoothed log-odds of certification over literal co-occurrence "
     "keys (family, axiom, premise literal, Q, H) learned from certified labels, + T6.4 pruning, beats the LoRA "
     "proposer C1 in-family (S003: 0.165 vs 0.468 on R:B).")
SPECS = [
    {"id": "K001", "family": "R:count-statistical", "type": "count", "alpha": 0.5, "fit_folds": ["A"], "train": None,
     "hypothesis": H + " Fit fold A, eval fold B.", "eval": {"sets": ["R:B"]}},
    {"id": "K001x", "family": "R:count-statistical", "type": "count", "alpha": 0.5, "fit_folds": ["B"], "train": None,
     "hypothesis": H + " Cross-fit mirror: fit fold B, eval fold A.", "eval": {"sets": ["R:A"], "primary": "R:A"}},
]
