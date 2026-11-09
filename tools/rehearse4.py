"""Gate rehearsal on the FREE split (descriptive): paired cluster bootstrap of discovery counts of a candidate burst vs
the incumbent burst over the union of their W-search work tasks, exactly as gate4/confirm4 compute it
(run4.yield_bootstrap4; PASS-like iff mean >= 1 and Pr[> 0] >= 0.90).  The real gate uses W-select/T-select.

    python -m tools.rehearse4 runs4/<cand>/<burst> runs4/C-base-4B/<burst>
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3.tasks3 import load_held3  # noqa: E402
from protected.phase4.gate4 import BAR, FRAC  # noqa: E402
from protected.phase4.run4 import yield_bootstrap4  # noqa: E402


def _cert(d):
    f = next(Path(d).glob("certified_*.json"))
    return {tuple(k.split("||")): r for k, r in json.loads(f.read_text()).items()}


def main(argv):
    cand, inc = argv[0], argv[1]
    work = load_held3("W-search")
    boots = yield_bootstrap4({"cand": _cert(cand), "inc": _cert(inc)}, work)
    d = boots["cand"] - boots["inc"]
    out = {"cand": cand, "inc": inc, "Y_cand_mean": float(boots["cand"].mean()), "Y_inc_mean": float(boots["inc"].mean()),
           "diff_mean": float(d.mean()), "pr_pos": float((d > 0).mean()),
           "pass_like": bool(d.mean() >= BAR and (d > 0).mean() >= FRAC)}
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
