H = ("Paraconsistent fine-tuning on ALL depths (1-4) for 400 steps beats F1 (depth <= 2, 320 steps; F:B acc 0.889) "
     "by >= 0.02 accuracy on held-out items, mainly on depth 3-4, and raises depth-5/6 extrapolation.")
T = {"data": "F", "fold": "A", "batch": 16, "lr": 2e-4, "fde_max_depth": None, "time_cap_s": 40}
E = {"sets": ["F:B"], "n": {"F:B": 2000}}
SPECS = []
prev = None
for k, sid in enumerate(["F014", "F015", "F016", "F017"]):
    SPECS.append({"id": sid, "track": "F", "family": "F:fde-sft", "parent": prev, "hypothesis": H + f" Segment {k + 1}.",
                  "train": {**T, "steps": 100}, "eval": E})
    prev = sid
