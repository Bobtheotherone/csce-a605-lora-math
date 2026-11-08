"""PROTECTED (phase 4). Pre-registered decisions D4 (primary) and Y4 (secondary) — PHASE4_PLAN §5.

Full system = the candidate of the pair-1 confirm run (or the incumbent if pair 1 was a replicate run).
D4  SUPPORT iff the full system has >= 1 discovery (i)-(iv)+(v4) on pair 1 AND >= 1 on pair 2 (a --replicate run of
    the same system); FALSIFY iff pair 1 was run and the full system has 0 discoveries there; else INCONCLUSIVE.
Y4  for every control role c in {base, stat, rand, brute}: LCB at alpha/4 (one-sided 0.0125 quantile) of
    Y_full - Y_c > 0 on pair 1 and on pair 2 -> SUPPORT; some UCB (0.9875 quantile) <= 0 on pair 1 -> FALSIFY;
    else INCONCLUSIVE.
"""
from __future__ import annotations

import json

from .gate4 import LEDGER4

ROLES4 = ("base", "stat", "rand", "brute")


def _res(s):
    p = LEDGER4 / f"fresh_{s}" / "result.json"
    return json.loads(p.read_text()) if p.exists() else None


def _full(r):
    return "candidate" if r.get("mode") == "confirm" else "incumbent"


def _pair2(r1, r2):
    if r1 is None or r2 is None or r2.get("mode") != "replicate":
        return None
    return r2 if r2["systems"]["incumbent"]["system"] == r1["systems"][_full(r1)]["system"] else None


def decide_d4() -> dict:
    r1 = _res(1)
    if r1 is None:
        return {"verdict": "INCONCLUSIVE", "reason": "fresh pair 1 not run"}
    f1 = r1["systems"][_full(r1)]
    out = {"full": f1["system"], "pair1_discoveries": f1["discoveries"], "pair1_yield": f1["yield"]}
    if f1["yield"] == 0:
        out["verdict"] = "FALSIFY"
        return out
    r2 = _pair2(r1, _res(2))
    if r2 is None:
        out["verdict"] = "INCONCLUSIVE"
        out["reason"] = "no replication run on pair 2"
        return out
    f2 = r2["systems"]["incumbent"]
    out.update(pair2_discoveries=f2["discoveries"], pair2_yield=f2["yield"])
    out["verdict"] = "SUPPORT" if f2["yield"] >= 1 else "INCONCLUSIVE"
    return out


def decide_y4() -> dict:
    r1 = _res(1)
    if r1 is None:
        return {"verdict": "INCONCLUSIVE", "reason": "fresh pair 1 not run"}
    missing = [x for x in ROLES4 if f"control:{x}" not in r1["vs"]]
    if missing:
        return {"verdict": "INCONCLUSIVE", "reason": f"controls missing: {missing}"}
    lcb1 = {x: r1["vs"][f"control:{x}"]["q"]["0.0125"] for x in ROLES4}
    ucb1 = {x: r1["vs"][f"control:{x}"]["q"]["0.9875"] for x in ROLES4}
    out = {"lcb_pair1": lcb1, "ucb_pair1": ucb1}
    if any(u <= 0 for u in ucb1.values()):
        out["verdict"] = "FALSIFY"
        return out
    r2 = _pair2(r1, _res(2))
    if r2 is not None and all(f"control:{x}" in r2["vs"] for x in ROLES4):
        lcb2 = {x: r2["vs"][f"control:{x}"]["q"]["0.0125"] for x in ROLES4}
        out["lcb_pair2"] = lcb2
        if all(v > 0 for v in lcb1.values()) and all(v > 0 for v in lcb2.values()):
            out["verdict"] = "SUPPORT"
            return out
    out["verdict"] = "INCONCLUSIVE"
    return out


if __name__ == "__main__":
    print(json.dumps({"D4": decide_d4(), "Y4": decide_y4()}, indent=1))
