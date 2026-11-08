H = ("Transfer keeps improving with more in-family training: continuing the C1 chain (fold A, same recipe) "
     "beyond 363 steps lowers WORD8 t-search MLR below C1's 1.119 by >= 0.05 (C2: transfer is the LLM's unique value).")
SPECS = []
prev = "B006"
for k, sid in enumerate(["B030", "B031", "B032", "B033"]):
    last = k == 3
    SPECS.append({"id": sid, "track": "T", "family": "T:longer-training", "parent": prev,
                  "hypothesis": H + f" Segment {5 + k} (+100 steps).",
                  "train": {"steps": 100, "time_cap_s": 40},
                  "eval": {"sets": ["T", "R:B"] if last else ["T"]}})
    prev = sid
