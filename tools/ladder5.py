"""Phase 5 K1 calibration ladder (PHASE5_PLAN §3).  Runs every arm on the 32 calibration laws (Trace-Tree Table 7)
at k = 64 through tools.burst5 (one subprocess per arm), adds the shared base step, and applies the K1 rule.

python -m tools.ladder5 --arms specs5/S0.json,specs5/S1.json,specs5/L0.json,specs5/L1.json,specs5/L2.json
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from math import comb
from pathlib import Path

from protected.phase5 import record5
from protected.phase5.terms5 import parse_law, show_law, class_key, order
from protected.phase5.accept5 import run_proposal
from protected.phase5.observe5 import append_sealed

POOL = Path("runs5/pools/calib32.json")


def make_pool():
    rows = []
    for k in record5.CALIBRATION_32:
        law = parse_law(record5.CANDIDATE_96[k])
        rows.append({"key": class_key(law), "law": show_law(law), "etp": k, "order": 5, "split": "calib",
                     "status": "CALIB"})
    POOL.parent.mkdir(parents=True, exist_ok=True)
    POOL.write_text(json.dumps({"laws": rows}, indent=1))
    return rows


def sign_p(wins: int, losses: int) -> float:
    """One-sided exact sign test P(X >= wins | n = wins + losses, p = 1/2)."""
    n = wins + losses
    if n == 0:
        return 1.0
    return sum(comb(n, i) for i in range(wins, n + 1)) / 2 ** n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--arms", required=True)
    ap.add_argument("--k", type=int, default=64)
    ap.add_argument("--out", default="runs5/ladder/k1.json")
    a = ap.parse_args()
    rows = make_pool()
    base = {}
    for r in rows:
        st, rec = run_proposal(parse_law(r["law"]), [], {"arm": "base", "law": r["key"]})
        append_sealed([rec.get("sealed")])
        base[r["key"]] = st in ("MODEL", "TRIVIAL")
    settled = {}
    meta = {}
    for spec_path in a.arms.split(","):
        spec = json.loads(Path(spec_path).read_text())
        out = Path(f"runs5/ladder/{spec['id']}_calib32_k{a.k}.json")
        cmd = [sys.executable, "-m", "tools.burst5", "--spec", spec_path, "--pool", str(POOL), "--split", "calib",
               "--status", "CALIB", "--k", str(a.k), "--out", str(out)]
        subprocess.run(cmd, check=True)
        res = json.loads(out.read_text())
        settled[spec["id"]] = {r["key"]: (r["first"] is not None) or base[r["key"]] for r in res["laws"]}
        meta[spec["id"]] = {"solved_by_hints": res["solved"], "calls": res["calls"], "parse_rate": res["parse_rate"],
                            "secs": res["secs_total"], "mean_hints": res["mean_hints"]}
    counts = {arm: sum(v.values()) for arm, v in settled.items()}
    s_arms = [x for x in ("S0", "S1") if x in settled]
    s_star = max(s_arms, key=lambda x: (counts[x], x == "S1")) if s_arms else None
    k1 = None
    if "L2" in settled and s_star:
        D = sum(1 for k in settled["L2"] if settled["L2"][k] and not settled[s_star][k])
        Dp = sum(1 for k in settled["L2"] if settled[s_star][k] and not settled["L2"][k])
        p = sign_p(D, Dp)
        k1 = {"S_star": s_star, "D": D, "D_prime": Dp, "p": p, "passes": bool(D > Dp and p <= 0.05)}
    out = {"k": a.k, "base_settled": sum(base.values()), "counts": counts, "meta": meta, "K1": k1,
           "per_law": {r["key"]: {"etp": r["etp"], **{arm: settled[arm][r["key"]] for arm in settled}} for r in rows}}
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    Path(a.out).write_text(json.dumps(out, indent=1))
    print(json.dumps({k: v for k, v in out.items() if k != "per_law"}, indent=1))


if __name__ == "__main__":
    main()
