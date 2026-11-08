"""PROTECTED (phase 4). Gated select query (W-select work tasks, T-select targets); prints only PASS/FAIL and the
remaining budget.  PASS iff mean(Y_cand - Y_inc) >= 1 and Pr[> 0] >= 0.90 (paired cluster bootstrap); PASS records a
PENDING candidate (fixed ladder: promotion only after a CONFIRMED fresh confirmation, protected.phase4.confirm4).

    python -m protected.phase4.gate4 --candidate <spec.json> --reason "<one line>"
"""
from __future__ import annotations

import argparse
import json
import sys
import tempfile
import time
from pathlib import Path

from ..ladder2 import incumbent, set_pending, spec_sha
from ..phase3.algebra3 import LAB
from ..phase3.tasks3 import _TOKEN3, _gated3
from .run4 import run_system4, yield_bootstrap4
from .targets4 import CLASSES4, _TOKEN4, _gated4

LEDGER4 = LAB / "protected" / "phase4" / "ledger4"
BUDGET, BAR, FRAC = 8, 1.0, 0.90
TRACK = "D4"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--reason", required=True)
    a = ap.parse_args(argv)
    LEDGER4.mkdir(parents=True, exist_ok=True)
    q = LEDGER4 / "select_queries.jsonl"
    used = len(q.read_text().splitlines()) if q.exists() else 0
    if used >= BUDGET:
        print("REFUSED: phase-4 select budget exhausted")
        return 2
    inc = incumbent(LEDGER4, TRACK)
    cand = json.loads(Path(a.candidate).read_text(encoding="utf-8-sig"))
    work = _gated3("W-select", _TOKEN3)
    targets = {c: _gated4(c, "T-select", _TOKEN4) for c in CLASSES4}
    with tempfile.TemporaryDirectory() as td:
        r_inc = run_system4(inc, work, targets, Path(td), "T-select")
        r_can = run_system4(cand, work, targets, Path(td), "T-select")
    fixed = {k: v["summary"]["yield"] for k, v, s in (("inc", r_inc, inc), ("cand", r_can, cand)) if s.get("type") == "brute"}
    boots = yield_bootstrap4({"inc": r_inc["certified"], "cand": r_can["certified"]}, work, fixed=fixed)
    d = boots["cand"] - boots["inc"]
    passed = bool(d.mean() >= BAR and (d > 0).mean() >= FRAC)
    when = time.strftime("%Y-%m-%d %H:%M:%S")
    with q.open("a") as f:
        f.write(json.dumps({"time": when, "candidate": cand.get("id"), "candidate_sha": spec_sha(cand),
                            "incumbent": inc.get("id"), "result": "PASS" if passed else "FAIL", "reason": a.reason}) + "\n")
    if passed:
        set_pending(LEDGER4, TRACK, cand, when)
    print("PASS (pending fresh confirmation)" if passed else "FAIL")
    print(f"phase-4 select budget remaining: {BUDGET - used - 1}/{BUDGET}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
