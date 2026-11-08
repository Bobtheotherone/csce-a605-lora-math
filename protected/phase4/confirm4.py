"""PROTECTED (phase 4). Fresh confirmation / replication with all controls (single use per fresh pair).

    python -m protected.phase4.confirm4 --set 1 --candidate <spec> --control <spec> [...] --purpose "<one line>"
        [--replicate]   (pair 2; the candidate must be the incumbent; no promotion)

Fresh pair s = (phase-3 work pool W<s>, never opened in phase 3) + (phase-4 target pools T<s>).  Runs incumbent,
candidate (confirm mode) and every control with k = 64 slots per work task; stores certified records, summaries,
provenance and bootstrap arrays in ledger4/fresh_<s>/.  Confirm: CONFIRMED iff Y_cand - Y_inc >= 1 with
Pr[> 0] >= 0.90, then promotion.  Decision rules D4 / Y4 are in decide4."""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np

from ..ladder2 import incumbent, pending_matches, promote, spec_sha
from ..phase3.tasks3 import _TOKEN3, _gated3
from .gate4 import BAR, FRAC, LEDGER4, TRACK
from .run4 import run_system4, yield_bootstrap4
from .targets4 import CLASSES4, _TOKEN4, _gated4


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
    LEDGER4.mkdir(parents=True, exist_ok=True)
    uses = LEDGER4 / "fresh_uses.jsonl"
    used = [json.loads(l) for l in uses.read_text().splitlines()] if uses.exists() else []
    if any(u["set"] == a.set for u in used):
        print(f"REFUSED: fresh pair {a.set} already used")
        return 2
    inc = incumbent(LEDGER4, TRACK)
    cand = _load(a.candidate)
    if a.replicate and spec_sha(cand) != spec_sha(inc):
        print("REFUSED: replication needs the incumbent as candidate")
        return 2
    if not a.replicate and not pending_matches(LEDGER4, TRACK, cand):
        print("REFUSED: no pending select PASS for this candidate")
        return 2
    with uses.open("a") as f:
        f.write(json.dumps({"time": time.strftime("%Y-%m-%d %H:%M:%S"), "set": a.set, "candidate": cand.get("id"),
                            "purpose": a.purpose, "mode": "replicate" if a.replicate else "confirm"}) + "\n")
    work = _gated3(f"W{a.set}", _TOKEN3)
    targets = {c: _gated4(c, f"T{a.set}", _TOKEN4) for c in CLASSES4}
    out_dir = LEDGER4 / f"fresh_{a.set}"
    out_dir.mkdir(parents=True, exist_ok=True)
    systems = [("incumbent", inc)] + ([] if a.replicate else [("candidate", cand)]) + \
              [(f"control:{_load(c).get('control') or _load(c)['id']}", _load(c)) for c in a.control]
    if len({n for n, _ in systems}) != len(systems):
        print("REFUSED: duplicate system/control names")
        return 2
    res = {name: run_system4(spec, work, targets, out_dir, f"T{a.set}") for name, spec in systems}
    fixed = {name: res[name]["summary"]["yield"] for name, spec in systems if spec.get("type") == "brute"}
    boots = yield_bootstrap4({n: r["certified"] for n, r in res.items() if n not in fixed}, work, fixed=fixed)
    np.savez_compressed(out_dir / "boots.npz", **{n.replace(":", "_"): v for n, v in boots.items()})
    ref = "incumbent" if a.replicate else "candidate"
    out = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "set": a.set, "mode": "replicate" if a.replicate else "confirm",
           "purpose": a.purpose, "n_work_tasks": len(work), "n_work_clusters": len({t["cluster"] for t in work}),
           "n_targets": {c: len(v) for c, v in targets.items()},
           "systems": {n: r["summary"] for n, r in res.items()}, "specs": {n: s for n, s in systems}, "vs": {}}
    for n in boots:
        if n != ref:
            d = boots[ref] - boots[n]
            out["vs"][n] = {"mean": float(d.mean()), "frac_pos": float((d > 0).mean()),
                            "q": {str(q): float(np.quantile(d, q)) for q in (0.0125, 0.025, 0.5, 0.975, 0.9875)}}
    if not a.replicate:
        d = boots["candidate"] - boots["incumbent"]
        ok = bool(d.mean() >= BAR and (d > 0).mean() >= FRAC)
        out["verdict"] = "CONFIRMED" if ok else "NOT CONFIRMED"
        if ok:
            promote(LEDGER4, TRACK, cand)
            out["promoted"] = cand.get("id")
    (out_dir / "result.json").write_text(json.dumps(out, indent=1, default=str))
    print(json.dumps({k: v for k, v in out.items() if k not in ("specs",)}, indent=1, default=str))
    return 0


if __name__ == "__main__":
    sys.exit(main())
