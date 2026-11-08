H1 = ("T6.4-masked training: the training softmax runs over T6.4 survivors only, matching hybrid inference; "
      "capacity goes to ranking survivors, so the same compute should beat C1 at equal steps "
      "(C1 reference with hybrid: seg1 0.743, seg2 0.596, seg3 0.502, seg4 0.468).")
SPECS = [
    {"id": "B009", "family": "R:t64-hybrid", "hypothesis": H1 + " Segment 1 (79 steps).",
     "train": {"steps": 79, "time_cap_s": 45, "t64_mask": True}},
    {"id": "B010", "family": "R:t64-hybrid", "parent": "B009", "hypothesis": H1 + " Segment 2 (84 steps).",
     "train": {"steps": 84, "time_cap_s": 45, "t64_mask": True}},
]
