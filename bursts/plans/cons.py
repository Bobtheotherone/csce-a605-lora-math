H = ("Consolidation (paper D12.6, gates C2 retention-LCB / C3 improvement-LCB / C4 exact-retention projection): "
     "theta_1 = theta_0 (C1 fold-A repair proposer) + FDE adapter. With the null-space adapter the repair effort "
     "on held-out clusters (R:B, + T6.4) is unchanged while FDE improves; with the plain adapter repair effort "
     "degrades (forgetting).")
E = {"sets": ["R:B", "F:B"], "n": {"R:B": 600, "F:B": 1000}}
SPECS = [
    {"id": "F011", "track": "F", "family": "F:consolidation", "train": None, "base_adapter": "runs/B006/adapter",
     "adapter": "runs/F009/adapter", "merge": False, "hybrid": {"t64_beta": 100.0}, "eval": E,
     "hypothesis": H + " Null-space adapter (F009, 2 protected prompts)."},
    {"id": "F012", "track": "F", "family": "F:consolidation", "train": None, "base_adapter": "runs/B006/adapter",
     "adapter": "runs/F008/adapter", "merge": False, "hybrid": {"t64_beta": 100.0}, "eval": E,
     "hypothesis": H + " Plain adapter (F008)."},
    {"id": "F013", "track": "F", "family": "F:consolidation", "train": None, "base_adapter": "runs/B006/adapter",
     "adapter": "runs/F010/adapter", "merge": False, "hybrid": {"t64_beta": 100.0}, "eval": E,
     "hypothesis": H + " Null-space adapter (F010, 8 protected prompts, o/down only)."},
]
