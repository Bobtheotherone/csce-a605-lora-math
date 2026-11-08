"""PROTECTED (phase 3). Tier-A lifting of the full system's fresh discoveries in Lean 4 + Mathlib.

    python -m protected.phase3.lift3 [--all-iv]

Collects every discovery (i)-(v) of the full system's fresh runs (decide3._full_runs; with --all-iv also every
(i)-(iv) law, reported separately and never counted for P2), writes ONE Lean file with the pre-registered statement
and tactic portfolio per class (lean3), compiles it once, and stores {"<class>||<law>": {name, lifted, axioms}} in
ledger3/lean_lift.json (discoveries) or ledger3/lean_lift_iv.json (--all-iv).  Not lifted = Tier B, never "false".
"""
from __future__ import annotations

import hashlib
import json
import sys

from . import laws3 as L
from .decide3 import _full_runs
from .gate3 import LEDGER3
from .lean3 import lift


def collect(all_iv: bool) -> dict:
    out = {}
    for s, sid in _full_runs():
        cert = json.loads((LEDGER3 / f"fresh_{s}" / f"certified_{sid}.json").read_text())
        for ck, rec in cert.items():
            if rec.get("status") != "certified":
                continue
            if all_iv or rec.get("useful", {}).get("useful"):
                out[ck] = rec
    return out


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    all_iv = "--all-iv" in argv
    recs = collect(all_iv)
    items, names = [], {}
    for ck in sorted(recs):
        cls, key = ck.split("||")
        name = "d_" + hashlib.sha256(ck.encode()).hexdigest()[:12]
        names[ck] = name
        items.append((name, L.parse_canonical(key), cls))
    if not items:
        res = {"_meta": {"items": 0}}
    else:
        raw = lift(items, LEDGER3 / ("lean_iv" if all_iv else "lean"))
        res = {ck: {"name": names[ck], **raw[names[ck]]} for ck in names}
        res["_meta"] = raw["_meta"]
    (LEDGER3 / ("lean_lift_iv.json" if all_iv else "lean_lift.json")).write_text(json.dumps(res, indent=1))
    print(json.dumps({k: v.get("lifted") for k, v in res.items() if k != "_meta"}, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
