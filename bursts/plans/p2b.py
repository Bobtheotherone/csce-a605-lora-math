H = ("C2 / family diversity at fixed compute: the D1 recipe (ell_V + out-of-fold K2-teacher distillation, 363 steps, "
     "fold A) trained on 8 families (phase-1 + phase-2 in-family search) transfers better to the held-out families "
     "TERN5/PART16 than the same recipe on the 4 phase-1 families (D1 fold-A adapter: T2 1.059).")
T = {"source": "p12", "time_cap_s": 45, "distill": {"path": "cache/teacher_p12_A.json", "weight": 1.0}}
SPECS = []
prev = None
for k, (sid, steps) in enumerate([("D201", 79), ("D202", 84), ("D203", 100), ("D204", 100)]):
    SPECS.append({"id": sid, "track": "T2", "family": "T2:family-diversity", "parent": prev,
                  "hypothesis": H + f" Segment {k + 1}.", "train": {**T, "steps": steps},
                  "hybrid": {"t64_beta": 100.0},
                  "eval": {"sets": ["T2", "R2:B"] if k == 3 else []}})
    prev = sid
