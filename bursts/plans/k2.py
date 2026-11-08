H = ("K2 = stacked linear proposer (ell_V objective, out-of-fold features) over count evidence incl. the checked "
     "countermodel's property profile (key set v2); via the burst/gate scorer interface (K005 reproduction).")
S = {"type": "stack", "key_set": "v2", "reg": 1e-3, "k": 5, "train": None}
SPECS = [
    {"id": "K006", "family": "R:count-statistical", **S, "fit_folds": ["A"], "eval": {"sets": ["R:B"]},
     "hypothesis": H + " Fit fold A, eval fold B."},
    {"id": "K006x", "family": "R:count-statistical", **S, "fit_folds": ["B"], "eval": {"sets": ["R:A"], "primary": "R:A"},
     "hypothesis": H + " Mirror: fit fold B, eval fold A."},
]
