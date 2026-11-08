"""PROTECTED (phase 3). Gated select query for discovery systems; prints only PASS/FAIL and the remaining budget.

    python -m protected.phase3.gate3 --candidate runs3/<id>/spec.json --reason "<one line>"

Runs the incumbent system and the candidate on W-select (k slots per task), evaluates both with the protected
pipeline (utility on U-select), and bootstraps the yield difference over W-select clusters (paired).
PASS iff mean(Y_cand - Y_inc) >= BAR and Pr[> 0] >= 0.90.  PASS records a PENDING candidate (no promotion: the fixed
ladder promotes only on a CONFIRMED fresh confirmation, protected.phase3.confirm3).  No numbers are printed or stored.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import tempfile
import time
from pathlib import Path

import numpy as np

from ..ladder2 import incumbent, set_pending, spec_sha
from .algebra3 import LAB
from .pipeline3 import yield_bootstrap
from .run3 import run_system
from .tasks3 import _TOKEN3, _gated3

LEDGER3 = LAB / "protected" / "phase3" / "ledger3"
BUDGET, BAR, FRAC = 8, 1.0, 0.90
TRACK = "D3"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--reason", required=True)
    a = ap.parse_args(argv)
    LEDGER3.mkdir(parents=True, exist_ok=True)
    q = LEDGER3 / "select_queries.jsonl"
    used = len(q.read_text().splitlines()) if q.exists() else 0
    if used >= BUDGET:
        print("REFUSED: phase-3 select budget exhausted")
        return 2
    inc = incumbent(LEDGER3, TRACK)
    cand = json.loads(Path(a.candidate).read_text(encoding="utf-8-sig"))
    work, util = _gated3("W-select", _TOKEN3), _gated3("U-select", _TOKEN3)
    with tempfile.TemporaryDirectory() as td:
        r_inc = run_system(inc, work, util, Path(td))
        r_can = run_system(cand, work, util, Path(td))
    boots = yield_bootstrap({"inc": r_inc["certified"], "cand": r_can["certified"]}, work,
                            fixed={k: v["summary"]["yield"] for k, v in (("inc", r_inc), ("cand", r_can))
                                   if v["summary"]["system"] and (inc if k == "inc" else cand).get("type") == "brute"})
    d = boots["cand"] - boots["inc"]
    passed = bool(d.mean() >= BAR and (d > 0).mean() >= FRAC)
    when = time.strftime("%Y-%m-%d %H:%M:%S")
    with q.open("a") as f:
        f.write(json.dumps({"time": when, "candidate": cand.get("id"), "candidate_sha": spec_sha(cand),
                            "incumbent": inc.get("id"), "result": "PASS" if passed else "FAIL", "reason": a.reason}) + "\n")
    if passed:
        set_pending(LEDGER3, TRACK, cand, when)
    print("PASS (pending fresh confirmation)" if passed else "FAIL")
    print(f"phase-3 select budget remaining: {BUDGET - used - 1}/{BUDGET}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
