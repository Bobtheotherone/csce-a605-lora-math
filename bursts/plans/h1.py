H = ("Product of experts (D12.1 with q = count expert x LLM expert): count log-odds (fit fold A) + lam * log q_LLM "
     "(C1 fold-A adapter) + T6.4. In-family the count expert dominates (K1 0.165 on R:B) and the LLM adds "
     "independent evidence; on WORD8 the count expert is silent, so transfer equals the LLM's (C1 T 1.119).")
SPECS = [
    {"id": "B027", "family": "R:hybrid-count-llm", "train": None, "adapter": "runs/B006/adapter",
     "count_mix": {"alpha": 0.5, "fit_folds": ["A"], "lam": 1.0}, "eval": {"sets": ["R:B", "T"]},
     "hypothesis": H + " lam = 1."},
    {"id": "B028", "family": "R:hybrid-count-llm", "train": None, "adapter": "runs/B006/adapter",
     "count_mix": {"alpha": 0.5, "fit_folds": ["A"], "lam": 0.3}, "eval": {"sets": ["R:B", "T"]},
     "hypothesis": H + " lam = 0.3."},
]
