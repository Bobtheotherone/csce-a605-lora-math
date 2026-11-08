H = ("Negative control N2 for the F track: the exact F1 recipe (4 x 80 steps, depth <= 2, folds A+B) with every "
     "FDE label replaced by a fixed random option; must NOT beat zero-shot on fresh data.")
T = {"data": "F", "fold": "AB", "batch": 16, "lr": 2e-4, "fde_max_depth": 2, "steps": 80, "time_cap_s": 60,
     "label_shuffle": True}
SPECS = []
prev = None
for k in range(4):
    SPECS.append({"id": f"N2s{k}", "track": "F", "family": "F:negative-control", "parent": prev,
                  "hypothesis": H + f" Segment {k + 1}.", "train": dict(T), "eval": {"sets": []}})
    prev = f"N2s{k}"
