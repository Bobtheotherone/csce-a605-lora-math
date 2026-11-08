H = ("K3 = K2 + countermodel memory (paper T6.4 with the checked-countermodel memory of T5.7): every stored "
     "countermodel profile of the fit corpus that satisfies the theory, P and NOT Q refutes the candidates it "
     "satisfies (sound: 0 certified repairs ever pruned); the stack is trained on the same memory-consistent "
     "survivor sets (out-of-fold memory). Inductive: memory = fit tasks' countermodels + the task's own.")
S = {"type": "stack", "key_set": "v2", "reg": 1e-3, "k": 5, "memory": True, "train": None}
SPECS = [
    {"id": "K010", "family": "R:cm-memory", **S, "fit_folds": ["A"], "eval": {"sets": ["R:B"]},
     "hypothesis": H + " Fit fold A, eval fold B."},
    {"id": "K010x", "family": "R:cm-memory", **S, "fit_folds": ["B"], "eval": {"sets": ["R:A"], "primary": "R:A"},
     "hypothesis": H + " Mirror: fit fold B, eval fold A."},
]
