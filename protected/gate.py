"""PROTECTED. The gated select query (the ONLY reader of the select pools).

    python -m protected.gate --track R --candidate runs/<id>/spec.json --reason "<one line>"

Scores the current incumbent and the candidate on the select pool of the track with the candidate-side scorer
src.evaluate.score_for_gate(spec, public_tasks, kind) (labels are stripped before the scorer sees anything),
computes per-item losses with protected.metric, a cluster paired bootstrap, and prints ONLY
    PASS | FAIL   and the remaining select budget.
PASS iff gain >= bar(track) and bootstrap Pr[gain > 0] >= frac_pos.  On PASS the candidate becomes the select
incumbent of that track.  Every query is appended to ledger/select_queries.jsonl (no numbers are stored).
"""
from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import subprocess
import sys
import time
from pathlib import Path

from . import fde, metric
from .data import LAB, LEDGER, _GATE_TOKEN, _gated_load, public_view

CONFIG = json.loads((Path(__file__).parent / "gate_config.json").read_text())


def _labels(kind, tasks):
    if kind == "repair":
        return [t["valid"] for t in tasks]
    return [(fde.EVAL_LABELS if t["kind"] == "eval" else fde.ENTAIL_LABELS).index(t["label"]) for t in tasks]


def losses(kind, scores, tasks):
    if kind == "repair":
        return metric.ln_ranks(scores, _labels(kind, tasks))
    return metric.fde_errors(scores, _labels(kind, tasks))


def subsample(kind, tasks):
    cap = CONFIG["max_items"].get(kind)
    if cap and len(tasks) > cap:
        tasks = sorted(tasks, key=lambda t: hashlib.sha256(("md-lab-gate|" + t["id"]).encode()).hexdigest())[:cap]
    return tasks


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
    LEDGER.mkdir(parents=True, exist_ok=True)
    qlog = LEDGER / "select_queries.jsonl"
    used = len(qlog.read_text().splitlines()) if qlog.exists() else 0
    if used >= CONFIG["budget_total"]:
        print("REFUSED: select budget exhausted")
        return 2
    tr = CONFIG["tracks"][a.track]
    inc_path = LEDGER / f"incumbent_{a.track}.json"
    inc = json.loads(inc_path.read_text())
    cand_path = Path(a.candidate)
    cand = json.loads(cand_path.read_text())
    tasks = subsample(tr["kind"], _gated_load(tr["kind"], tr["pool"], _GATE_TOKEN))
    pub = [public_view(t) for t in tasks]
    scorer = importlib.import_module("src.evaluate").score_for_gate
    l_inc = losses(tr["kind"], scorer(inc, pub, tr["kind"]), tasks)
    l_cand = losses(tr["kind"], scorer(cand, pub, tr["kind"]), tasks)
    clusters = [t.get("cluster", t["id"]) for t in tasks]
    bs = metric.cluster_paired_bootstrap(l_inc, l_cand, clusters, CONFIG["n_boot"], CONFIG["seed"])
    passed = bs["gain"] >= tr["bar"] and bs["frac_pos"] >= CONFIG["frac_pos"]
    rec = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "track": a.track, "candidate": cand.get("id"),
           "candidate_sha": hashlib.sha256(cand_path.read_bytes()).hexdigest()[:16], "incumbent": inc.get("id"),
           "result": "PASS" if passed else "FAIL", "reason": a.reason, "commit": _git_head()}
    with qlog.open("a") as f:
        f.write(json.dumps(rec) + "\n")
    if passed:
        inc_path.write_text(json.dumps(cand, indent=1))
    print("PASS" if passed else "FAIL")
    print(f"select budget remaining: {CONFIG['budget_total'] - used - 1}/{CONFIG['budget_total']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
