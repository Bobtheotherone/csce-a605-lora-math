H = ("Literature-derived (Qin, Liu & Li 2010, Inf. Retrieval 13:375): adding a smooth surrogate of ln(rank of the "
     "first certified repair) over T6.4 survivors (weight 1, tau 1) to the valid-set-mass loss optimises the "
     "evaluated effort directly; at equal compute it beats C1 (hybrid seg1 0.743, seg2 0.596, seg3 0.502, seg4 0.468).")
T = {"ar_weight": 1.0, "ar_tau": 1.0, "time_cap_s": 45}
SPECS = [
    {"id": "B019", "family": "R:approx-rank", "hypothesis": H + " Segment 1.", "train": {**T, "steps": 79}},
    {"id": "B020", "family": "R:approx-rank", "parent": "B019", "hypothesis": H + " Segment 2.", "train": {**T, "steps": 84}},
    {"id": "B021", "family": "R:approx-rank", "parent": "B020", "hypothesis": H + " Segment 3.", "train": {**T, "steps": 100}},
    {"id": "B022", "family": "R:approx-rank", "parent": "B021", "hypothesis": H + " Segment 4.", "train": {**T, "steps": 100}},
]
