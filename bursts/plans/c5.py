H = ("Optimisation/capacity: C1's learning curve is still falling at 363 steps (0.502 -> 0.468 in the last "
     "segment); lr 4e-4 with cosine decay over the same 363 steps reaches a lower held-out MLR at equal compute "
     "(C1 hybrid: seg1 0.743, seg2 0.596, seg3 0.502, seg4 0.468).")
T = {"lr": 4e-4, "schedule": "cosine", "total_steps": 363, "time_cap_s": 45}
SPECS = [
    {"id": "B023", "family": "R:capacity", "hypothesis": H + " Segment 1.", "train": {**T, "steps": 79}},
    {"id": "B024", "family": "R:capacity", "parent": "B023", "hypothesis": H + " Segment 2.", "train": {**T, "steps": 84}},
    {"id": "B025", "family": "R:capacity", "parent": "B024", "hypothesis": H + " Segment 3.", "train": {**T, "steps": 100}},
    {"id": "B026", "family": "R:capacity", "parent": "B025", "hypothesis": H + " Segment 4.", "train": {**T, "steps": 100}},
]
