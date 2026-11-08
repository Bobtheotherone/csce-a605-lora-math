"""Stacked linear proposer over count-evidence features, trained with the paper's valid-set-mass objective.

    q_w(H | t) = softmax over T6.4 survivors of  w . x(t, H),   x = [L_g, N_g, L_g * N_g] for the 7 key groups
    minimise  mean_t  -ln sum_{H in V(t)} q_w(H | t)  +  reg |w|^2        (ell_V of D12.8; controls effort by
                                                                          Corollary S2 / MDLab.Effort.card_J_le_loss)
Training features are OUT-OF-FOLD (k cluster-folds inside the fit set: counts from the other k-1 parts), so no
task's own label leaks into its features; test features use counts from the whole fit set.

    python -m src.stack <id> [reg] [k]     -> fit A -> eval B and fit B -> eval A (cross-fit) in one run
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

from protected import metric
from protected.data import load_repair
from .scorer_gp import GROUPS, KMAX, K1_SEED, features, per_task_lnrank
from . import symbolic as S

LAB = Path(__file__).resolve().parents[1]


FAMS = ["ENDO24", "FUN4", "GRAPH5", "REL3"]
PER_FAMILY = {"on": False}


def design(X, tasks=None):
    gs = [k[2:] for k in X if k.startswith("L_")]
    cols = [X[f"L_{g}"] for g in gs] + [X[f"N_{g}"] for g in gs] + [X[f"L_{g}"] * X[f"N_{g}"] for g in gs]
    Z = np.stack(cols, axis=-1)                          # [N, KMAX, D]
    if PER_FAMILY["on"] and tasks is not None:           # family-specific copies of every feature
        fam = np.array([FAMS.index(t["family"]) if t["family"] in FAMS else -1 for t in tasks])
        Zf = np.zeros(Z.shape[:2] + (Z.shape[2] * (1 + len(FAMS)),))
        Zf[..., :Z.shape[2]] = Z
        for i, f in enumerate(fam):
            if f >= 0:
                Zf[i, :, Z.shape[2] * (1 + f):Z.shape[2] * (2 + f)] = Z[i]
        Z = Zf
    return Z


def oof_features(tasks, k=5, alpha=0.5):
    part = [int(hashlib.sha256(("oof|" + t["cluster"]).encode()).hexdigest(), 16) % k for t in tasks]
    N = len(tasks)
    D = None
    Z = V = P = Sv = None
    for p in range(k):
        idx = [i for i in range(N) if part[i] == p]
        rest = [tasks[i] for i in range(N) if part[i] != p]
        X, v, pm, s = features(rest, [tasks[i] for i in idx], alpha)
        z = design(X, [tasks[i] for i in idx])
        if Z is None:
            D = z.shape[-1]
            Z = np.zeros((N, KMAX, D)); V = np.zeros((N, KMAX), bool); P = np.zeros((N, KMAX), bool)
            Sv = np.zeros((N, KMAX), bool)
        Z[idx], V[idx], P[idx], Sv[idx] = z, v, pm, s
    return Z, V, P, Sv


def fit_w(Z, V, P, Sv, reg=1e-3):
    live = P & Sv
    mu = Z[live].mean(0)
    sd = Z[live].std(0) + 1e-6
    Zs = (Z - mu) / sd
    Zs[~live] = 0.0

    def obj(w):
        s = Zs @ w
        s = np.where(live, s, -np.inf)
        mx = s.max(1, keepdims=True)
        e = np.where(live, np.exp(s - mx), 0.0)
        Zall = e.sum(1)
        eV = np.where(V, e, 0.0)
        ZV = eV.sum(1)
        loss = np.mean(np.log(Zall) - np.log(ZV)) + reg * w @ w
        pa = e / Zall[:, None]
        pv = eV / ZV[:, None]
        g = np.einsum("nk,nkd->d", pa - pv, Zs) / len(Zs) + 2 * reg * w
        return loss, g
    r = minimize(obj, np.zeros(Z.shape[-1]), jac=True, method="L-BFGS-B", options={"maxiter": 500})
    return r.x, mu, sd, float(r.fun)


def score(Z, w, mu, sd):
    return ((Z - mu) / sd) @ w


def fit_full(fit_tasks, reg=1e-3, k=5):
    """weights trained on out-of-fold features of fit_tasks (all of them)."""
    Z, V, P, Sv = oof_features(fit_tasks, k)
    w, mu, sd, _ = fit_w(Z, V, P, Sv, reg)
    return w, mu, sd


def scores_for(fit_tasks, model, tasks):
    """per-task score vectors (canonical candidate order) for arbitrary public tasks; T6.4 non-survivors -> -1e9."""
    w, mu, sd = model
    X, _, P, Sv = features(fit_tasks, tasks)
    s = score(design(X, tasks), w, mu, sd)
    out = []
    for i, t in enumerate(tasks):
        K = len(t["candidates"])
        out.append(np.where(Sv[i, :K], s[i, :K], -1e9))
    return out


def direction(fit, ev, reg, k):
    Ztr, Vtr, Ptr, Str = oof_features(fit, k)
    w, mu, sd, f = fit_w(Ztr, Vtr, Ptr, Str, reg)
    X, V, P, Sv = features(fit, ev)
    s = score(design(X, ev), w, mu, sd)
    b = per_task_lnrank(s, V, P, Sv)
    a = per_task_lnrank(S.ev(K1_SEED, X), V, P, Sv)
    bs = metric.cluster_paired_bootstrap(a, b, [t["cluster"] for t in ev], 2000, 0)
    return {"MLR": float(b.mean()), "K1_MLR": float(a.mean()), "p@1": float(np.mean(b == 0)),
            **{kk: bs[kk] for kk in ("gain", "frac_pos", "q10")}, "train_obj": f, "w": w.tolist(),
            "mu": mu.tolist(), "sd": sd.tolist()}


def run(bid, reg=1e-3, k=5):
    t0 = time.time()
    A, B = load_repair("search", "A"), load_repair("search", "B")
    out = {"id": bid, "track": "R", "family": "R:count-statistical", "reg": reg, "k": k,
           "fitA_evalB": direction(A, B, reg, k), "fitB_evalA": direction(B, A, reg, k)}
    out["time_s"] = round(time.time() - t0, 1)
    (LAB / "bursts" / "results" / f"{bid}.json").write_text(json.dumps(out, indent=1))
    return out


if __name__ == "__main__":
    from .scorer_gp import KEYSET, MEMORY
    PER_FAMILY["on"] = len(sys.argv) > 4 and "fam" in sys.argv[4].split(",")
    KEYSET["v"] = "v2" if len(sys.argv) > 4 and "v2" in sys.argv[4].split(",") else "v1"
    MEMORY["on"] = len(sys.argv) > 4 and "mem" in sys.argv[4].split(",")
    o = run(sys.argv[1], float(sys.argv[2]) if len(sys.argv) > 2 else 1e-3, int(sys.argv[3]) if len(sys.argv) > 3 else 5)
    for d in ("fitA_evalB", "fitB_evalA"):
        r = o[d]
        print(f"{o['id']} {d}: MLR {r['MLR']:.4f} (K1 {r['K1_MLR']:.4f}) p@1 {r['p@1']:.3f} gain {r['gain']:+.4f} "
              f"P>0 {r['frac_pos']:.2f} q10 {r['q10']:+.4f}")
    print(f"time {o['time_s']}s")
