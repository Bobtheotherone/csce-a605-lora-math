"""PROTECTED (phase 2). Gated select query; prints only PASS/FAIL and the remaining budget.

    python -m protected.gate2 --track R2 --candidate runs/<id>/spec.json --reason "<one line>"

Scores the CURRENT incumbent and the candidate on the phase-2 select pool of the track (labels stripped before the
candidate-side scorer src.evaluate.score_for_gate sees anything), per-item ln(rank) losses, cluster paired bootstrap.
PASS iff gain >= bar and Pr[gain > 0] >= frac_pos.  On PASS the candidate becomes PENDING (protected.ladder2); the
incumbent is NOT changed here — only a CONFIRMED fresh confirmation (protected.confirm2) promotes it.
Every query is appended to ledger2/select_queries.jsonl (no numbers are stored)."""
from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import subprocess
import sys
import time
from pathlib import Path

from . import metric
from .data import public_view
from .data2 import LAB, LEDGER2, _GATE2_TOKEN, _gated_load2
from .ladder2 import incumbent, set_pending, spec_sha

CONFIG = json.loads((Path(__file__).parent / "gate2_config.json").read_text())


def losses(scores, tasks):
    return metric.ln_ranks(scores, [t["valid"] for t in tasks])


def _git_head():
    try:
        return subprocess.run(["git", "rev-parse", "HEAD"], cwd=LAB, capture_output=True, text=True).stdout.strip()
    except Exception:
        return "unknown"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--track", required=True, choices=sorted(CONFIG["tracks"]))
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--reason", required=True)
    a = ap.parse_args(argv)
    LEDGER2.mkdir(parents=True, exist_ok=True)
    qlog = LEDGER2 / "select_queries.jsonl"
    used = len(qlog.read_text().splitlines()) if qlog.exists() else 0
    if used >= CONFIG["budget_total"]:
        print("REFUSED: phase-2 select budget exhausted")
        return 2
    tr = CONFIG["tracks"][a.track]
    inc = incumbent(LEDGER2, a.track)
    cand_path = Path(a.candidate)
    cand = json.loads(cand_path.read_text(encoding="utf-8-sig"))
    tasks = _gated_load2(tr["pool"], _GATE2_TOKEN)
    pub = [public_view(t) for t in tasks]
    scorer = importlib.import_module("src.evaluate").score_for_gate
    l_inc = losses(scorer(inc, pub, "repair"), tasks)
    l_cand = losses(scorer(cand, pub, "repair"), tasks)
    bs = metric.cluster_paired_bootstrap(l_inc, l_cand, [t["cluster"] for t in tasks], CONFIG["n_boot"], CONFIG["seed"])
    passed = bs["gain"] >= tr["bar"] and bs["frac_pos"] >= CONFIG["frac_pos"]
    when = time.strftime("%Y-%m-%d %H:%M:%S")
    with qlog.open("a") as f:
        f.write(json.dumps({"time": when, "track": a.track, "candidate": cand.get("id"), "candidate_sha": spec_sha(cand),
                            "incumbent": inc.get("id"), "result": "PASS" if passed else "FAIL", "reason": a.reason,
                            "commit": _git_head()}) + "\n")
    if passed:
        set_pending(LEDGER2, a.track, cand, when)
    print("PASS (pending fresh confirmation)" if passed else "FAIL")
    print(f"phase-2 select budget remaining: {CONFIG['budget_total'] - used - 1}/{CONFIG['budget_total']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
