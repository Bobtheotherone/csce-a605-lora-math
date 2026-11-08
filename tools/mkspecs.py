"""Generic spec writer: python tools/mkspecs.py <specfile.py>  where the file defines SPECS = [ {...}, ... ].
Fills defaults (track R, hybrid T6.4, eval R:B) and writes bursts/specs/<id>.json."""
import json
import runpy
import sys
from pathlib import Path

D = Path(__file__).resolve().parents[1] / "bursts" / "specs"
BASE_TRAIN = {"data": "R", "fold": "A", "steps": 100, "batch": 8, "lr": 2e-4, "r": 16, "alpha": 32,
              "loss": "validset", "time_cap_s": 38}
specs = runpy.run_path(sys.argv[1])["SPECS"]
for s in specs:
    s.setdefault("track", "R")
    s.setdefault("parent", None)
    if s.get("train") is not None:
        s["train"] = {**BASE_TRAIN, **s["train"]}
    if s["track"] in ("R", "T"):
        s.setdefault("hybrid", {"t64_beta": 100.0})
    s.setdefault("eval", {"sets": ["R:B"]})
    (D / f"{s['id']}.json").write_text(json.dumps(s, indent=1))
    print("wrote", s["id"])
