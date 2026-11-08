H1 = ("T6.4-masked training (C2), continued to equal compute with C1 (363 steps). C2 was ahead of C1 at "
      "equal steps (seg1 0.735 vs 0.743, seg2 0.552 vs 0.596); passes iff seg4 <= 0.418 (bar 0.05 vs C1 0.468).")
SPECS = [
    {"id": "B011", "family": "R:t64-hybrid", "parent": "B010", "hypothesis": H1 + " Segment 3 (100 steps).",
     "train": {"steps": 100, "time_cap_s": 45, "t64_mask": True}},
    {"id": "B012", "family": "R:t64-hybrid", "parent": "B011", "hypothesis": H1 + " Segment 4 (100 steps).",
     "train": {"steps": 100, "time_cap_s": 45, "t64_mask": True}},
]
