"""PROTECTED (phase 3). Fresh-data confirmation / replication of discovery systems with all controls.

    python -m protected.phase3.confirm3 --set 1 --candidate <spec> --control <spec> [...] --purpose "<one line>"
        [--replicate]   (candidate must be the incumbent; no promotion; used for W2/U2)

Burns fresh pair (W<set>, U<set>) once (ledgered).  Runs incumbent, candidate and every control with k slots per
work task, evaluates them with the protected pipeline, stores every certified record and per-cluster finder data in
ledger3/fresh_<set>/, and prints yields with paired-bootstrap comparisons.  Decision rules are in decide3.
Confirm mode: CONFIRMED iff Y_cand - Y_inc >= 1 with Pr[> 0] >= 0.90; then the candidate is promoted.
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np

from ..ladder2 import incumbent, pending_matches, promote, spec_sha
from .gate3 import BAR, FRAC, LEDGER3, TRACK
from .pipeline3 import yield_bootstrap
from .run3 import run_system
from .tasks3 import _TOKEN3, _gated3


def _load(p):
    return json.loads(Path(p).read_text(encoding="utf-8-sig"))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--set", type=int, required=True, choices=[1, 2])
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--control", action="append", default=[])
    ap.add_argument("--replicate", action="store_true")
    ap.add_argument("--purpose", required=True)
    a = ap.parse_args(argv)
    LEDGER3.mkdir(parents=True, exist_ok=True)
    uses = LEDGER3 / "fresh_uses.jsonl"
    used = [json.loads(l) for l in uses.read_text().splitlines()] if uses.exists() else []
    if any(u["set"] == a.set for u in used):
        print(f"REFUSED: fresh pair {a.set} already used")
        return 2
    inc = incumbent(LEDGER3, TRACK)
    cand = _load(a.candidate)
    if a.replicate and spec_sha(cand) != spec_sha(inc):
        print("REFUSED: replication needs the incumbent as candidate")
        return 2
    if not a.replicate and not pending_matches(LEDGER3, TRACK, cand):
        print("REFUSED: no pending select PASS for this candidate")
        return 2
    with uses.open("a") as f:
        f.write(json.dumps({"time": time.strftime("%Y-%m-%d %H:%M:%S"), "set": a.set, "candidate": cand.get("id"),
                            "purpose": a.purpose, "mode": "replicate" if a.replicate else "confirm"}) + "\n")
    work, util = _gated3(f"W{a.set}", _TOKEN3), _gated3(f"U{a.set}", _TOKEN3)
    out_dir = LEDGER3 / f"fresh_{a.set}"
    out_dir.mkdir(parents=True, exist_ok=True)
    systems = [("incumbent", inc)] + ([] if a.replicate else [("candidate", cand)]) + \
              [(f"control:{_load(c).get('control') or _load(c)['id']}", _load(c)) for c in a.control]
    if len({n for n, _ in systems}) != len(systems):
        print("REFUSED: duplicate system/control names")
        return 2
    res = {name: run_system(spec, work, util, out_dir) for name, spec in systems}
    fixed = {name: r["summary"]["yield"] for (name, spec), r in zip(systems, res.values()) if spec.get("type") == "brute"}
    boots = yield_bootstrap({n: r["certified"] for n, r in res.items() if n not in fixed}, work, fixed=fixed)
    np.savez_compressed(out_dir / "boots.npz", **{n.replace(":", "_"): v for n, v in boots.items()})
    ref = "incumbent" if a.replicate else "candidate"
    out = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "set": a.set, "mode": "replicate" if a.replicate else "confirm",
           "purpose": a.purpose, "n_work_tasks": len(work), "n_work_clusters": len({t["cluster"] for t in work}),
           "n_utility_tasks": len(util), "systems": {n: r["summary"] for n, r in res.items()},
           "specs": {n: s for n, s in systems}, "vs": {}}
    for n in boots:
        if n != ref:
            d = boots[ref] - boots[n]
            out["vs"][n] = {"mean": float(d.mean()), "frac_pos": float((d > 0).mean()),
                            "q": {str(q): float(np.quantile(d, q)) for q in (0.0071, 0.025, 0.05, 0.5, 0.95, 0.9929)}}
    if not a.replicate:
        d = boots["candidate"] - boots["incumbent"]
        ok = bool(d.mean() >= BAR and (d > 0).mean() >= FRAC)
        out["verdict"] = "CONFIRMED" if ok else "NOT CONFIRMED"
        if ok:
            promote(LEDGER3, TRACK, cand)
            out["promoted"] = cand.get("id")
    (out_dir / "result.json").write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
