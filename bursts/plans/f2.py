H = ("Exact retention (paper T11.7, C4): theta_0 = base + C1 fold-A repair adapter (merged). A new LoRA learns FDE. "
     "Arm 'plain' has no constraint; arm 'null' projects every LoRA A-input onto the orthogonal complement of "
     "theta_0's activations on X_old (first n_old repair prompts of fold B). Prediction: null arm keeps repair "
     "logits on X_old unchanged up to bf16 noise (T11.9 margin certificate holds), plain arm drifts; FDE still "
     "learned in both; retention on held-out repair prompts is the open (C4) question.")
T = {"data": "F", "fold": "A", "batch": 16, "lr": 2e-4, "fde_max_depth": 2, "steps": 70, "time_cap_s": 32,
     "base_adapter": "runs/B006/adapter", "retention_probe": {"source": "repair", "n": 64}}
E = {"sets": ["F:B", "R:B"], "n": {"F:B": 2000, "R:B": 600}}
SPECS = [
    {"id": "F003", "track": "F", "family": "F:fde-nullspace", "merge": False,
     "hypothesis": H + " Arm plain.", "train": {**T}, "eval": E},
    {"id": "F004", "track": "F", "family": "F:fde-nullspace", "merge": False,
     "hypothesis": H + " Arm null, n_old = 2.",
     "train": {**T, "nullspace": {"source": "repair", "n_old": 2, "tol": 1e-4}}, "eval": E},
    {"id": "F005", "track": "F", "family": "F:fde-nullspace", "merge": False,
     "hypothesis": H + " Arm null, n_old = 8 (q/k/v/gate/up inputs nearly fully constrained: plasticity test).",
     "train": {**T, "nullspace": {"source": "repair", "n_old": 8, "tol": 1e-4}}, "eval": E},
]
