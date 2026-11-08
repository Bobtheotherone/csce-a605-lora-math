"""PROTECTED (phase 2). Fresh-data confirmation (last rung of the ladder) and independent replication.

confirm   : python -m protected.confirm2 --track R2 --set 0 --candidate runs/<id>/spec.json
                [--control <spec>]... [--negative <spec>]... --purpose "<one line>"
            Requires a PENDING select PASS for exactly this candidate (protected.gate2).  CONFIRMED iff the candidate
            beats the unchanged incumbent (gain >= bar, Pr[gain > 0] >= frac_pos) AND no negative control beats the
            incumbent by the same criterion.  On CONFIRMED the candidate is promoted to incumbent.
replicate : ... --replicate --baseline <spec>   (candidate must equal the incumbent; no promotion)
            REPLICATED iff the incumbent beats the baseline and no negative control beats the baseline.
Burns one fresh set (single use, ledgered); stores per-arm per-item losses in ledger2/fresh_items_<track>_<set>.json
(so later pooled analyses are possible); prints a JSON summary (numbers are fine: the set is burned)."""
from __future__ import annotations

import argparse
import importlib
import json
import sys
import time
from pathlib import Path

import numpy as np

from . import metric
from .data import public_view
from .data2 import LEDGER2, _GATE2_TOKEN, fresh_use2
from .gate2 import CONFIG, losses
from .ladder2 import incumbent, pending_matches, promote, spec_sha


def _load(p):
    return json.loads(Path(p).read_text(encoding="utf-8-sig"))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--track", required=True, choices=sorted(CONFIG["tracks"]))
    ap.add_argument("--set", type=int, required=True)
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--control", action="append", default=[])
    ap.add_argument("--negative", action="append", default=[])
    ap.add_argument("--baseline")
    ap.add_argument("--replicate", action="store_true")
    ap.add_argument("--purpose", required=True)
    a = ap.parse_args(argv)
    tr = CONFIG["tracks"][a.track]
    bar, fp = tr["bar"], CONFIG["frac_pos"]
    inc = incumbent(LEDGER2, a.track)
    cand = _load(a.candidate)
    if a.replicate:
        if spec_sha(cand) != spec_sha(inc) or not a.baseline:
            print("REFUSED: replication needs the incumbent as candidate and a --baseline")
            return 2
    elif not pending_matches(LEDGER2, a.track, cand):
        print("REFUSED: no pending select PASS for this candidate (ladder: gate2 PASS -> confirm2)")
        return 2
    tasks = fresh_use2(tr["fresh_pool"], a.set, a.purpose, cand.get("id"), _GATE2_TOKEN)
    pub = [public_view(t) for t in tasks]
    clusters = [t["cluster"] for t in tasks]
    scorer = importlib.import_module("src.evaluate").score_for_gate
    arms = [("incumbent", inc)]
    if a.replicate:
        arms.append(("baseline", _load(a.baseline)))
    else:
        arms.append(("candidate", cand))
    arms += [(f"control:{_load(c).get('id')}", _load(c)) for c in a.control]
    arms += [(f"negative:{_load(n).get('id')}", _load(n)) for n in a.negative]
    L = {name: losses(scorer(spec, pub, "repair"), tasks) for name, spec in arms}

    def boot(ref, other):
        return metric.cluster_paired_bootstrap(L[ref], L[other], clusters, CONFIG["n_boot"], CONFIG["seed"])

    def passes(bs):
        return bool(bs["gain"] >= bar and bs["frac_pos"] >= fp)

    out = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "track": a.track, "set": a.set, "mode":
           "replicate" if a.replicate else "confirm", "n_items": len(tasks), "n_clusters": len(set(clusters)),
           "purpose": a.purpose, "arms": {}}
    for name, _ in arms:
        lr = L[name]
        row = {"MLR": float(np.mean(lr)), "p@1": float(np.mean(lr == 0))}
        if name != "incumbent":
            row["vs_incumbent"] = boot("incumbent", name)        # gain > 0: this arm better than the incumbent
        out["arms"][name] = row
    ref = "baseline" if a.replicate else "incumbent"
    primary = boot("baseline", "incumbent") if a.replicate else boot("incumbent", "candidate")
    neg = {n: boot(ref, n) for n, _ in arms if n.startswith("negative:")}
    out["primary"] = {"comparison": "incumbent vs baseline" if a.replicate else "candidate vs incumbent", **primary,
                      "passes": passes(primary)}
    out["negatives_vs_" + ref] = {n: {**v, "passes": passes(v)} for n, v in neg.items()}
    ok = passes(primary) and not any(passes(v) for v in neg.values())
    out["verdict"] = ("REPLICATED" if ok else "NOT REPLICATED") if a.replicate else ("CONFIRMED" if ok else "NOT CONFIRMED")
    LEDGER2.mkdir(parents=True, exist_ok=True)
    (LEDGER2 / f"fresh_items_{a.track}_{a.set}.json").write_text(json.dumps(
        {"ids": [t["id"] for t in tasks], "clusters": clusters, "losses": {k: v.tolist() for k, v in L.items()}}))
    if not a.replicate and ok:
        promote(LEDGER2, a.track, cand)
        out["promoted"] = cand.get("id")
    with (LEDGER2 / "fresh_results.jsonl").open("a") as f:
        f.write(json.dumps(out) + "\n")
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
