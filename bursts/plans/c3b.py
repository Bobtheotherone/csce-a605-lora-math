H = ("Option-order augmentation (random permutation per example per step; paper T12.5 equivariance) regularises "
     "the proposer and multiplies the effective data; at equal compute it beats C1 "
     "(C1 hybrid: seg1 0.743, seg2 0.596, seg3 0.502, seg4 0.468) and makes symmetrised inference useful.")
SPECS = [
    {"id": "B014", "family": "R:prompt-aug", "hypothesis": H + " Segment 1.",
     "train": {"steps": 79, "time_cap_s": 45, "shuffle_aug": True}},
    {"id": "B015", "family": "R:prompt-aug", "parent": "B014", "hypothesis": H + " Segment 2.",
     "train": {"steps": 84, "time_cap_s": 45, "shuffle_aug": True}},
    {"id": "B016", "family": "R:prompt-aug", "parent": "B015", "hypothesis": H + " Segment 3.",
     "train": {"steps": 100, "time_cap_s": 45, "shuffle_aug": True}},
    {"id": "B017", "family": "R:prompt-aug", "parent": "B016", "hypothesis": H + " Segment 4.",
     "train": {"steps": 100, "time_cap_s": 45, "shuffle_aug": True}},
]
