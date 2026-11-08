"""S-track: symbolic discovery of the repair-scoring equation (GP over count-model evidence features).

    python -m src.scorer_gp <id> [time_cap] [seed]

Features per (task, candidate), computed from certified labels of the FIT fold only (public task fields):
  L_g = sum of smoothed log-odds of key group g; N_g = log1p(support) of group g  (g in the 7 key groups).
Score = f(features) evolved by typed GP (seeded with K1: sum of all L_g); T6.4 survivors only (hard prune).
Fitness = MLR on the eval fold (pessimistic ties) + parsimony.  The winner is re-scored on the mirror
(fit B -> eval A) as the cross-fit check.  Writes bursts/results/<id>.json."""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np

from protected.data import load_repair
from . import symbolic as S
from .countmodel import CountModel, keys
from .evaluate import t64_prior

LAB = Path(__file__).resolve().parents[1]
GROUPS = ["FQH", "FQH0", "FH", "FPQH", "FPQH0", "FPH", "FPPQH"]
GROUPS_V2 = GROUPS + ["CMQH", "CMH"]
KMAX = 22
KEYSET = {"v": "v1"}
MEMORY = {"on": False}          # countermodel memory (src/cmmemory.py): survivors exclude memory-refuted literals


def features(fit_tasks, eval_tasks, alpha=0.5):
    ks = KEYSET["v"]
    groups = GROUPS_V2 if ks == "v2" else GROUPS
    cm = CountModel(alpha, key_set=ks).fit(fit_tasks)
    mem = None
    if MEMORY["on"]:
        from .cmmemory import Memory
        mem = Memory().add(fit_tasks)
    N = len(eval_tasks)
    X = {f"L_{g}": np.zeros((N, KMAX)) for g in groups}
    X.update({f"N_{g}": np.zeros((N, KMAX)) for g in groups})
    V = np.zeros((N, KMAX), bool)
    P = np.zeros((N, KMAX), bool)
    Sv = np.zeros((N, KMAX), bool)
    for i, t in enumerate(eval_tasks):
        pr = t64_prior(t)
        ref = mem.refuted(t) if mem is not None else None
        for j, H in enumerate(t["candidates"]):
            P[i, j] = True
            Sv[i, j] = pr[j] == 1 and (ref is None or not ref[j])
            for k in keys(t, H, ks):
                neg, pos = cm.n.get(k, (0, 0))
                X["L_" + k[0]][i, j] += math.log((pos + alpha) / (neg + alpha))
                X["N_" + k[0]][i, j] += math.log1p(pos + neg)
        V[i, t.get("valid", [])] = True          # labels absent for public (gate) tasks: V unused there
    return X, V, P, Sv


def mlr_fn(V, P, Sv):
    live = P & Sv

    def f(s):
        s = np.where(live, s, -np.inf)
        if not np.all(np.isfinite(s[live])):
            return np.inf
        m = np.max(np.where(V, s, -np.inf), axis=1)
        rank = 1 + np.sum(live & ~V & (s >= m[:, None]), axis=1)
        return float(np.mean(np.log(rank)))
    return f


K1_SEED = None
for g in GROUPS:
    K1_SEED = ("x", f"L_{g}") if K1_SEED is None else ("+", K1_SEED, ("x", f"L_{g}"))


def per_task_lnrank(s, V, P, Sv):
    live = P & Sv
    s = np.where(live, s, -np.inf)
    m = np.max(np.where(V, s, -np.inf), axis=1)
    return np.log(1 + np.sum(live & ~V & (s >= m[:, None]), axis=1))


def to_tuple(x):
    return tuple(to_tuple(e) for e in x) if isinstance(x, (list, tuple)) else x


def held_out_check(tree, fit, ev_tasks):
    """score a FIXED expression on a fold it was not selected on; paired cluster bootstrap vs K1."""
    from protected import metric
    X, V, P, Sv = features(fit, ev_tasks)
    a = per_task_lnrank(S.ev(K1_SEED, X), V, P, Sv)
    b = per_task_lnrank(S.ev(tree, X), V, P, Sv)
    bs = metric.cluster_paired_bootstrap(a, b, [t["cluster"] for t in ev_tasks], 2000, 0)
    return {"MLR": float(b.mean()), "K1_MLR": float(a.mean()), **{k: bs[k] for k in ("gain", "frac_pos", "q10")}}


def run(bid, time_cap=50.0, seed=0, select_fold="B"):
    """evolve on select_fold (counts fit on the other fold); check on the other fold (counts fit on select_fold)."""
    t0 = time.time()
    A, B = load_repair("search", "A"), load_repair("search", "B")
    sel, oth = (B, A) if select_fold == "B" else (A, B)
    Xs, Vs, Ps, Ss = features(oth, sel)
    fs = mlr_fn(Vs, Ps, Ss)
    res = S.gp(Xs, fs, mode="custom", lam=2e-4, pop=300, gens=10_000, seed=seed, time_cap=time_cap,
               seeds=[K1_SEED], max_size=31)
    out = {"id": bid, "track": "S", "family": "S:scorer-gp", "select_fold": select_fold, "best": res["expr"],
           "size": res["size"], "gens": res["gens"], "MLR_select": res["raw"], "K1_MLR_select": fs(S.ev(K1_SEED, Xs)),
           "held_out": held_out_check(res["tree"], sel, oth),
           "top": res["top"][:5], "time_s": round(time.time() - t0, 1), "tree": res["tree"]}
    (LAB / "bursts" / "results" / f"{bid}.json").write_text(json.dumps(out, indent=1, default=str))
    return out


if __name__ == "__main__":
    o = run(sys.argv[1], float(sys.argv[2]) if len(sys.argv) > 2 else 50.0, int(sys.argv[3]) if len(sys.argv) > 3 else 0,
            sys.argv[4] if len(sys.argv) > 4 else "B")
    h = o["held_out"]
    print(f"{o['id']} [S/scorer-gp sel={o['select_fold']}] {o['time_s']}s gens {o['gens']} | best (size {o['size']}): "
          f"{o['best']}\n  selection fold: {o['MLR_select']:.4f} vs K1 {o['K1_MLR_select']:.4f} | held-out fold: "
          f"{h['MLR']:.4f} vs K1 {h['K1_MLR']:.4f} gain {h['gain']:+.4f} P>0 {h['frac_pos']:.2f} q10 {h['q10']:+.4f}")
