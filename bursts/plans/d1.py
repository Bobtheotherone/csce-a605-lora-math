H = ("NEW: distillation from a statistical teacher. The LoRA proposer is trained with ell_V plus cross-entropy to "
     "out-of-fold K2 soft targets (fold A). The teacher's cross-task statistics speed up in-family learning beyond "
     "C1 at equal steps (C1 hybrid R:B seg1-4: 0.743, 0.596, 0.502, 0.468) while the LLM keeps its language-based "
     "transfer (C1 T 1.119 at seg 4).")
T = {"time_cap_s": 40, "distill": {"path": "cache/teacher_A.json", "weight": 1.0}}
SPECS = [
    {"id": "B036", "family": "R:distill-teacher", "hypothesis": H + " Segment 1.", "train": {**T, "steps": 79}},
    {"id": "B037", "family": "R:distill-teacher", "parent": "B036", "hypothesis": H + " Segment 2.", "train": {**T, "steps": 84}},
    {"id": "B038", "family": "R:distill-teacher", "parent": "B037", "hypothesis": H + " Segment 3.", "train": {**T, "steps": 100}},
    {"id": "B039", "family": "R:distill-teacher", "parent": "B038", "hypothesis": H + " Segment 4.", "train": {**T, "steps": 100},
     "eval": {"sets": ["R:B", "T"]}},
]
