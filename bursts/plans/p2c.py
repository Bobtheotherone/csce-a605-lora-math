H = ("Matched pair at 2x compute (763 steps, fold A): is the 8-family deficit at fixed compute (D204 T2 1.187 vs D1 "
     "fold-A 1.059) an under-training effect? Both recipes continued by 4 x 100 steps; T2 scored at the end only.")
SPECS = []
for arm, start, src, teacher in (("D1c", "B039", "p1", "cache/teacher_A.json"), ("D2c", "D204", "p12", "cache/teacher_p12_A.json")):
    prev = start
    for k in range(4):
        sid = f"{arm}{k + 1}"
        SPECS.append({"id": sid, "track": "T2", "family": "T2:family-diversity", "parent": prev,
                      "hypothesis": H + f" Arm {arm} ({src}), segment {k + 1}/4.",
                      "train": {"source": src, "steps": 100, "time_cap_s": 45,
                                "distill": {"path": teacher, "weight": 1.0}},
                      "hybrid": {"t64_beta": 100.0}, "eval": {"sets": ["T2"] if k == 3 else []}})
        prev = sid
