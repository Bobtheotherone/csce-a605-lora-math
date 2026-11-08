"""PROTECTED (phase 3), FOR THE HUMAN ONLY.  The agent never runs this file and never reads its output.

    python -m protected.phase3.make_sealed3 --out <directory outside the repo> --i-am-the-human

Materialises the phase-3 sealed pool (15% of held-out clusters of LOOP, QND, AFF) with certified repair labels and
splits it into a sealed work half (W-sealed) and a sealed utility half (U-sealed) by a second cluster hash, plus a
manifest.  A sealed discovery run is then `run3.run_system(spec, W_sealed, U_sealed, out_dir)` for each system."""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

from .algebra3 import HOLD3
from .tasks3 import _tasks_for


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--i-am-the-human", action="store_true")
    a = ap.parse_args(argv)
    if not a.i_am_the_human:
        print("refusing: the sealed test is for the human only")
        return 2
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    sealed = [t for c in HOLD3 for t in _tasks_for(c, "held", include_sealed=True) if t["pool"] == "sealed"]
    halves = {"W": [], "U": []}
    for t in sealed:
        h = int(hashlib.sha256(("sealed-half|" + t["cluster"]).encode()).hexdigest(), 16) % 2
        halves["W" if h == 0 else "U"].append(t)
    man = {}
    for k, v in halves.items():
        p = out / f"{k}_sealed3.json"
        p.write_text(json.dumps(v))
        man[p.name] = {"tasks": len(v), "clusters": len({t["cluster"] for t in v}),
                       "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
    (out / "MANIFEST.json").write_text(json.dumps(man, indent=1))
    print(json.dumps(man, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
