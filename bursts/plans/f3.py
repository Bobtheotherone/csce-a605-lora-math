H = ("Exactness of T11.7 is a property of exact arithmetic: in fp32 (no bf16 rounding) the null-space LoRA leaves "
     "the repair logits on X_old unchanged to ~1e-4 or better while the plain LoRA drifts by O(1); held-out repair "
     "prompts (C4) stay close too. FDE is still learned.")
T = {"data": "F", "fold": "A", "batch": 16, "lr": 2e-4, "fde_max_depth": 2, "steps": 40, "time_cap_s": 36,
     "base_adapter": "runs/B006/adapter", "retention_probe": {"source": "repair", "n": 64}, "dtype": "fp32"}
E = {"sets": ["F:B"], "n": {"F:B": 1000}}
SPECS = [
    {"id": "F008", "track": "F", "family": "F:fde-nullspace", "merge": False, "hypothesis": H + " fp32, arm plain.",
     "train": {**T}, "eval": E},
    {"id": "F009", "track": "F", "family": "F:fde-nullspace", "merge": False,
     "hypothesis": H + " fp32, arm null, n_old = 2, tol 1e-6.",
     "train": {**T, "nullspace": {"source": "repair", "n_old": 2, "tol": 1e-6}}, "eval": E},
    {"id": "F010", "track": "F", "family": "F:fde-nullspace", "merge": False,
     "hypothesis": H + " fp32, arm null, n_old = 8, tol 1e-6, adapters on o_proj/down_proj only (wider inputs keep "
                       "plasticity; batch 8 to stay in memory).",
     "train": {**T, "batch": 8, "targets": ["o_proj", "down_proj"],
               "nullspace": {"source": "repair", "n_old": 8, "tol": 1e-6}}, "eval": E},
]
