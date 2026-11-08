"""PROTECTED (phase 3). Pre-registered decision rules for P1-P3 (lab/PHASE3_PLAN.md §6), computed only from the stored
fresh results (ledger3/fresh_1, fresh_2) and the Lean lifting record (ledger3/lean_lift.json).
Three-valued: SUPPORT / FALSIFY / INCONCLUSIVE.

The FULL system is the candidate of the fresh-pair-1 confirmation (whether or not it was CONFIRMED); fresh pair 2
counts only if it is a --replicate run of that same system (it is the incumbent iff pair 1 CONFIRMED it).
Controls are identified by their spec role `control` in {rand, base, stat, shuf, tot, act, brute}; the LLM controls
(base, shuf, tot, act) must use the full system's base model (T11.3 / same-prompt matching), else INCONCLUSIVE.

P1  For every control c: LCB_{alpha/7}(Y_full - Y_c) > 0 on pair 1 AND on pair 2 (replication) -> SUPPORT;
    some control with UCB_{alpha/7}(Y_full - Y_c) <= 0 on pair 1                                -> FALSIFY;
    otherwise INCONCLUSIVE.  alpha = 0.05; paired cluster bootstrap quantiles 0.0071 / 0.9929.
P2  Over the full system's fresh runs: >= 10 distinct discoveries meeting (i)-(v), >= 3 of them Tier A (lifted in
    Lean), >= 1 cross-domain (found in class X, meeting (i)-(v) in class Y != X) -> SUPPORT; not met with the
    pre-registered budget spent -> FALSIFY; stopped early -> INCONCLUSIVE.
P3  Rule set R = the full system's (i)-(iv) laws on pair s; gain = MLR(P0) - MLR(P0 + R) on U_s (nats).
    gain >= 0.05 and LCB_0.95 > 0 on pair 1 AND on pair 2 -> SUPPORT; UCB_0.95 < 0.05 on pair 1 -> FALSIFY;
    otherwise INCONCLUSIVE.
"""
from __future__ import annotations

import json

from .gate3 import LEDGER3

ROLES = ("rand", "base", "stat", "shuf", "tot", "act", "brute")
LLM_ROLES = ("base", "shuf", "tot", "act")


def _res(s):
    p = LEDGER3 / f"fresh_{s}" / "result.json"
    return json.loads(p.read_text()) if p.exists() else None


def _full(r1):
    return "candidate" if r1.get("mode") == "confirm" else "incumbent"


def _pair2(r1, r2):
    """pair-2 result if it is a replication of the full system of pair 1, else None."""
    if r1 is None or r2 is None or r2.get("mode") != "replicate":
        return None
    fid = r1["systems"][_full(r1)]["system"]
    return r2 if r2["systems"]["incumbent"]["system"] == fid else None


def _matched(r, full_name):
    model = r["systems"][full_name].get("model")
    bad = [x for x in LLM_ROLES if r["systems"].get(f"control:{x}", {}).get("model") != model]
    return bad


def decide_p1() -> dict:
    r1 = _res(1)
    if r1 is None:
        return {"verdict": "INCONCLUSIVE", "reason": "fresh pair 1 not run"}
    full = _full(r1)
    missing = [x for x in ROLES if f"control:{x}" not in r1["vs"]]
    if missing:
        return {"verdict": "INCONCLUSIVE", "reason": f"controls missing on pair 1: {missing}"}
    bad = _matched(r1, full)
    if bad:
        return {"verdict": "INCONCLUSIVE", "reason": f"LLM controls not on the full system's model: {bad}"}
    lcb1 = {x: r1["vs"][f"control:{x}"]["q"]["0.0071"] for x in ROLES}
    ucb1 = {x: r1["vs"][f"control:{x}"]["q"]["0.9929"] for x in ROLES}
    mean1 = {x: r1["vs"][f"control:{x}"]["mean"] for x in ROLES}
    out = {"full": r1["systems"][full]["system"], "yield_full_pair1": r1["systems"][full]["yield"],
           "mean_diff_pair1": mean1, "lcb_pair1": lcb1, "ucb_pair1": ucb1}
    if any(u <= 0 for u in ucb1.values()):
        out["verdict"] = "FALSIFY"
        return out
    r2 = _pair2(r1, _res(2))
    if r2 is not None and all(f"control:{x}" in r2["vs"] for x in ROLES) and not _matched(r2, "incumbent"):
        lcb2 = {x: r2["vs"][f"control:{x}"]["q"]["0.0071"] for x in ROLES}
        out["lcb_pair2"] = lcb2
        if all(v > 0 for v in lcb1.values()) and all(v > 0 for v in lcb2.values()):
            out["verdict"] = "SUPPORT"
            return out
    out["verdict"] = "INCONCLUSIVE"
    return out


def _full_runs():
    r1 = _res(1)
    if r1 is None:
        return []
    runs = [(1, r1["systems"][_full(r1)]["system"])]
    r2 = _pair2(r1, _res(2))
    if r2 is not None:
        runs.append((2, r2["systems"]["incumbent"]["system"]))
    return runs


def decide_p2(budget_spent: bool) -> dict:
    lp = LEDGER3 / "lean_lift.json"
    lean = json.loads(lp.read_text()) if lp.exists() else {}
    found, cross = {}, set()
    for s, sid in _full_runs():
        cert = json.loads((LEDGER3 / f"fresh_{s}" / f"certified_{sid}.json").read_text())
        for ck, rec in cert.items():
            if rec.get("status") == "certified" and rec.get("useful", {}).get("useful"):
                found[ck] = rec
                if rec.get("found_in") and rec["found_in"] != ck.split("||")[0]:
                    cross.add(ck)
    tier_a = sorted(ck for ck in found if lean.get(ck, {}).get("lifted"))
    out = {"n_discoveries": len(found), "n_tier_a": len(tier_a), "n_cross_domain": len(cross),
           "discoveries": sorted(found), "tier_a": tier_a, "cross_domain": sorted(cross),
           "lean_record": lp.exists()}
    ok = len(found) >= 10 and len(tier_a) >= 3 and len(cross) >= 1
    out["verdict"] = "SUPPORT" if ok else ("FALSIFY" if budget_spent else "INCONCLUSIVE")
    return out


def decide_p3() -> dict:
    out = {}
    r1 = _res(1)
    if r1 is None:
        return {"verdict": "INCONCLUSIVE", "reason": "fresh pair 1 not run"}
    out["pair1"] = r1["systems"][_full(r1)].get("ruleset_utility")
    r2 = _pair2(r1, _res(2))
    out["pair2"] = None if r2 is None else r2["systems"]["incumbent"].get("ruleset_utility")
    u1, u2 = out["pair1"], out["pair2"]
    if not u1:
        out["verdict"] = "INCONCLUSIVE"
        return out
    if u1["ucb"] < 0.05:
        out["verdict"] = "FALSIFY"
        return out
    ok1 = u1["gain"] >= 0.05 and u1["lcb"] > 0
    ok2 = bool(u2) and u2["gain"] >= 0.05 and u2["lcb"] > 0
    out["verdict"] = "SUPPORT" if ok1 and ok2 else "INCONCLUSIVE"
    return out


if __name__ == "__main__":
    import sys
    spent = "--budget-spent" in sys.argv
    print(json.dumps({"P1": decide_p1(), "P2": decide_p2(spent), "P3": decide_p3()}, indent=1))
