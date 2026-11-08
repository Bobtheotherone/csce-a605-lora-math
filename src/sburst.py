"""S-track burst (CPU):   python -m src.sburst bursts/specs/S001.json

Typed GP (src.symbolic) searches for a valid upper bound on the search effort (rank of the first certified
repair, pessimistic ties) as a function of statistics of the proposer distribution q, starting from the paper's
T12.3(b) bound as a seed.  Validity is a hard constraint on the training samples and is re-checked on FRESH
adversarial samples (new seed) and on real proposer outputs (score dumps of LoRA bursts, if listed).
Output: bursts/results/<id>.json with the best expressions, tightness vs the paper bound, violation counts."""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import numpy as np

from . import symbolic as S

LAB = Path(__file__).resolve().parents[1]

PAPER = ("/", ("c", 1.0), ("x", "qmax_V"))                       # T12.3(b): rank <= 1/max_V q


def load_real(ids):
    Ss, Vs = [], []
    for bid in ids:
        p = LAB / "runs" / bid / "scores_RB.json"
        if p.exists():
            d = json.loads(p.read_text())
            Ss += [np.array(x) for x in d["scores"]]
            Vs += d["valid"]
    return Ss, Vs


def references(Xa, log):
    """paper bound and the two analytic sharpenings (derived in NOTEBOOK, S-track)."""
    m, qV, K, nV = Xa["qmax_V"], Xa["qV"], Xa["K"], Xa["nV"]
    # sharp_full = 1 + min(K-|V|, floor((1 - q(V) - q_max + max_V q) / max_V q)), evaluated stably as
    #   [argmax invalid] + floor(invalid mass excluding the argmax / max_V q)
    refs = {"paper_1/max_V_q": 1.0 / m,
            "sharp_full": 1 + np.minimum(K - nV, Xa["maxinv"] + np.floor(Xa["Iex"] / m + 1e-9)),
            "sharp_loss": 1 + np.minimum(K - nV, nV * Xa["Iinv"] / qV)}
    return {k: (np.log(v) if log else v) for k, v in refs.items()}


def run(spec_path):
    t0 = time.time()
    sp = json.loads(Path(spec_path).read_text(encoding="utf-8-sig"))
    log = sp.get("target", "rank") == "lnrank"
    Sa, Va = S.adversarial_effort_samples(sp.get("n_adv", 20000), seed=sp.get("seed", 0))
    Sr, Vr = load_real(sp.get("real", []))
    Xa, y = S.effort_features(Sa + Sr, Va + Vr)
    feats = sp.get("features", sorted(Xa))
    X = {k: Xa[k] for k in feats}
    if log:
        y = np.log(y)
    seeds = [PAPER] if sp.get("seed_paper", True) else []
    g = sp.get("gp", {})
    res = S.gp(X, y, mode="bound", lam=g.get("lam", 1e-3), pop=g.get("pop", 400), gens=g.get("gens", 400),
               seed=sp.get("seed", 0), time_cap=g.get("time_cap", 50), seeds=seeds, max_size=g.get("max_size", 21))
    # fresh validation
    Sf, Vf = S.adversarial_effort_samples(sp.get("n_fresh", 50000), seed=10_000 + sp.get("seed", 0))
    Xfa, yf = S.effort_features(Sf, Vf)
    Xf = {k: Xfa[k] for k in feats}
    if log:
        yf = np.log(yf)
    out = {"id": sp["id"], "track": "S", "family": sp["family"], "hypothesis": sp.get("hypothesis"),
           "n_train": int(len(y)), "n_real": len(Sr), "best": res["expr"], "size": res["size"], "gens": res["gens"],
           "top": res["top"]}
    ref_tr, ref_f = references(Xa, log), references(Xfa, log)
    out["paper_gap_train"] = float(np.mean(ref_tr["paper_1/max_V_q"] - y))
    out["best_gap_train"] = res["raw"]
    fb = S.ev(res["tree"], Xf)
    out["fresh_violations"] = int(np.sum(yf > fb + 1e-9))
    out["fresh_best_gap"] = float(np.mean(fb - yf))
    out["fresh_paper_gap"] = float(np.mean(ref_f["paper_1/max_V_q"] - yf))
    out["references_fresh"] = {k: {"violations": int(np.sum(yf > v + 1e-9)), "mean_gap": float(np.mean(v - yf)),
                                   "median_gap": float(np.median(v - yf))} for k, v in ref_f.items()}
    out["time_s"] = round(time.time() - t0, 1)
    rp = LAB / "bursts" / "results" / f"{sp['id']}.json"
    rp.write_text(json.dumps(out, indent=1, default=str))
    return out


if __name__ == "__main__":
    o = run(sys.argv[1])
    print(f"{o['id']} [S/{o['family']}] {o['time_s']}s | best: {o['best']} (size {o['size']}) | gap train "
          f"{o['best_gap_train']:.3f} vs paper {o['paper_gap_train']:.3f} | fresh violations {o['fresh_violations']} "
          f"gap {o['fresh_best_gap']:.3f} vs paper {o['fresh_paper_gap']:.3f}")
