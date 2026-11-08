"""PROTECTED. Fresh-data confirmation, the last rung of the acceptance ladder.

    python -m protected.confirm --track R --set 0 --candidate runs/<id>/spec.json \
        --control runs/<ctrl>/spec.json [--control ...] --purpose "<one line>"

Burns fresh set <set> of the track's fresh pool (a set is never reused; every use is ledgered), scores the select
incumbent, the candidate and the negative controls, and prints per-arm metrics and paired cluster-bootstrap gains
against the incumbent.  CONFIRMED iff the candidate passes the track bar (gain >= bar and Pr[gain>0] >= frac_pos)
AND no negative control passes.  Results are appended to ledger/fresh_results.jsonl.
"""
from __future__ import annotations

import argparse
import importlib
import json
import math
import sys
import time
from pathlib import Path

import numpy as np

from . import metric
from .data import LEDGER, _GATE_TOKEN, fresh_use, public_view
from .gate import CONFIG, losses

FRESH_POOL = {"R": ("repair", "fresh"), "T": ("repair", "t-fresh"), "F": ("fde", "fresh")}


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--track", required=True, choices=sorted(FRESH_POOL))
    ap.add_argument("--set", type=int, required=True)
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--control", action="append", default=[])
    ap.add_argument("--purpose", required=True)
    a = ap.parse_args(argv)
    kind, pool = FRESH_POOL[a.track]
    bar = CONFIG["tracks"][a.track]["bar"]
    inc = json.loads((LEDGER / f"incumbent_{a.track}.json").read_text())
    cand = json.loads(Path(a.candidate).read_text())
    ctrls = [json.loads(Path(c).read_text()) for c in a.control]
    tasks = fresh_use(kind, pool, a.set, a.purpose, cand.get("id"), _GATE_TOKEN)
    pub = [public_view(t) for t in tasks]
    clusters = [t.get("cluster", t["id"]) for t in tasks]
    scorer = importlib.import_module("src.evaluate").score_for_gate
    arms = [("incumbent", inc), ("candidate", cand)] + [(f"control:{c.get('id')}", c) for c in ctrls]
    L, S = {}, {}
    for name, spec in arms:
        S[name] = scorer(spec, pub, kind)
        L[name] = losses(kind, S[name], tasks)
    out = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "track": a.track, "set": a.set, "n_items": len(tasks),
           "n_clusters": len(set(clusters)), "purpose": a.purpose, "arms": {}}
    for name, _ in arms:
        row = {"mean_loss": float(np.mean(L[name]))}
        if kind == "repair":
            ranks = np.exp(L[name]).round().astype(int)
            row["p@1"] = metric.p_at(ranks, 1)
            row["p@3"] = metric.p_at(ranks, 3)
        if name != "incumbent":
            bs = metric.cluster_paired_bootstrap(L["incumbent"], L[name], clusters, CONFIG["n_boot"], CONFIG["seed"])
            row.update({f"vs_inc_{k}": v for k, v in bs.items()})
            row["passes_bar"] = bool(bs["gain"] >= bar and bs["frac_pos"] >= CONFIG["frac_pos"])
        if kind == "repair":
            ids = {t["id"]: i for i, t in enumerate(tasks)}
            top1, vs, pairs = {}, {}, set()
            for i, t in enumerate(tasks):
                top1[t["id"]] = tuple(t["candidates"][int(np.argmax(S[name][i]))])
                vs[t["id"]] = {tuple(t["candidates"][j]) for j in t["valid"]}
                for b in t.get("cf_disjoint", []):
                    if b in ids:
                        pairs.add(tuple(sorted((t["id"], b))))
            row["counterfactual"] = metric.counterfactual(top1, vs, sorted(pairs))
        out["arms"][name] = row
    ok = out["arms"]["candidate"]["passes_bar"] and not any(
        out["arms"][n]["passes_bar"] for n, _ in arms[2:])
    out["verdict"] = "CONFIRMED" if ok else "NOT CONFIRMED"
    LEDGER.mkdir(parents=True, exist_ok=True)
    with (LEDGER / "fresh_results.jsonl").open("a") as f:
        f.write(json.dumps(out) + "\n")
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
