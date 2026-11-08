H = ("Negative control N1 extended to 663 steps (same 7-segment schedule as the T candidate B032 recipe), folds A+B, "
     "certified sets replaced by fixed random sets of equal size; must not transfer to WORD8.")
T = {"data": "R", "fold": "AB", "steps": 100, "time_cap_s": 60, "label_shuffle": True}
SPECS = []
prev = "N1s3"
for k in range(4, 7):
    SPECS.append({"id": f"N1s{k}", "track": "R", "family": "R:negative-control", "parent": prev, "train": dict(T),
                  "eval": {"sets": []}, "hypothesis": H + f" Segment {k + 1}."})
    prev = f"N1s{k}"
