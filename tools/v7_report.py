"""Phase 7 validation: statistics of V1-V5 from the stored arrays (rules: research/prereg/PHASE7_VALIDATION_PREREG.md).
This module only reads arrays written by tools.v7 and computes the pre-registered statistics; it trains nothing.
It is not part of the hash-frozen code (a defect in a table can be fixed without touching any run); every change
after the stage-2 freeze is visible in git.   python -m tools.v7_report --setting confirm|dev"""
from __future__ import annotations

import argparse
import json
import time

import numpy as np

from src import ret7 as R
from tools.v7 import (ARMS, BUDGETS, DEEPC, EPS1, EPS2, HEAD, OSC_LIKE, load_cache, load_gauge, log, rdir, scale_of, tag,
                      target_vectors)


def _logit(q):
    return np.log(q) - np.log1p(-q)


def lo_gain20(Zb, Za, valid):
    """log-odds gain of V under the law restricted to the first 20 letters (the index set common to all prompts;
    Theorem B needs one fixed index set). None if V has no letter among them."""
    V = np.zeros(20, dtype=bool)
    V[[v for v in valid if v < 20]] = True
    if not V.any() or V.all():
        return None
    q = lambda z: np.exp(z[:20] - z[:20].max())[V].sum() / np.exp(z[:20] - z[:20].max()).sum()
    return float(_logit(q(Za)) - _logit(q(Zb)))


def arm_block(setting, kind, S, ch, seeds, base_test, base_old, eps):
    """per-arm arrays at tolerance eps: lnrank [seeds, N], stats; None where a run is missing."""
    out = {}
    for arm in ARMS:
        if arm not in ch:
            continue
        rows = []
        for s in seeds:
            f = rdir(setting, kind) / (tag(arm, ch[arm], eps, s, ch.get("oscw_lambda")) + ".npz")
            if f.exists():
                rows.append(dict(np.load(f)))
        if rows:
            out[arm] = rows
    return out


def verdict_block(blk, base_ln, clusters, fams):
    res = {"arms": {}}
    ln = {arm: np.stack([R.task_stats(r["Zs_test"], blk["_tasks"])["lnrank"] for r in rows]) for arm, rows in blk.items() if arm != "_tasks"}
    for arm, L in ln.items():
        rows = blk[arm]
        b = R.two_level_boot(base_ln[None, :] - L, clusters)
        res["arms"][arm] = {"n_seeds": len(rows), "gain": b["mean"], "gain_ci95": [b["q025"], b["q975"]], "gain_p": b["p_le0"],
                            "s_star": [float(r["s"]) for r in rows], "osc_before_shrink_max": [float(r["oscP1"].max()) for r in rows],
                            "osc_after_shrink_max": [float(r["oscP"].max()) for r in rows],
                            "gain_per_seed": [float((base_ln - l).mean()) for l in L],
                            "gain_by_family": {f: float((base_ln - L.mean(0))[fams == f].mean()) for f in sorted(set(fams))}}
    for test in OSC_LIKE:                       # "osc": the registered arm (H3 / H5); "oscw": added arm (H3' / H5')
        if test not in ln:
            continue
        comp, pv, pm_ = {}, {}, {}
        for c in ("kl", "null", "plain"):
            if c not in ln:
                continue
            n = min(len(ln[c]), len(ln[test]))
            b = R.two_level_boot(ln[c][:n] - ln[test][:n], clusters)
            comp[c] = {"D": b["mean"], "ci95": [b["q025"], b["q975"]], "p_test_better": b["p_le0"], "p_control_better": b["p_ge0"],
                       "seed_signs_test_better": int(sum((ln[c][i] - ln[test][i]).mean() > 0 for i in range(n)))}
            pv[c], pm_[c] = b["p_le0"], b["p_ge0"]
        h, hm = R.holm(pv), R.holm(pm_)
        for c in comp:
            comp[c]["holm_test_better"], comp[c]["holm_control_better"] = h[c], hm[c]
        g = res["arms"][test]
        if g["gain"] >= 0.05 and g["gain_p"] <= 0.05 and len(comp) == 3 and all(comp[c]["holm_test_better"] and comp[c]["D"] > 0 for c in comp):
            v = "CONFIRMED"
        elif g["gain"] < 0.05 or any(comp[c]["holm_control_better"] for c in comp):
            v = "REFUTED"
        else:
            v = "PARTIAL"
        res["H_" + test] = {"comparisons": comp, "verdict": v}
    if all(t in ln for t in OSC_LIKE):
        n = min(len(ln["osc"]), len(ln["oscw"]))
        b = R.two_level_boot(ln["osc"][:n] - ln["oscw"][:n], clusters)
        res["oscw_minus_osc_gain"] = {"D": b["mean"], "ci95": [b["q025"], b["q975"]]}
    return res


def cmd_report(a):
    from scipy.stats import mannwhitneyu
    setting = a.setting
    fz = R.require_frozen() if setting == "confirm" else None
    S = R.setting(setting)
    C, meta = load_cache(setting)
    c = scale_of(C)
    if fz:
        ch = fz["choices"]
    else:
        sel = json.loads((rdir("dev") / "select.json").read_text())
        ch = {"head": sel["head"]["choice"], "deep": sel["deep"]["choice"], "V2": {}}
    out = {"setting": setting, "time": time.strftime("%Y-%m-%d %H:%M:%S"), "choices": ch,
           "theta0": json.loads((R.theta0_dir(setting) / "theta0.json").read_text())}
    test, old = S["new_test"], S["old_test"]
    clusters = np.array([t["cluster"] for t in test])
    fams = np.array([t["family"] for t in test])
    idx_test = {t["id"]: i for i, t in enumerate(test)}
    idx_old = {t["id"]: i for i, t in enumerate(old)}
    G = load_gauge(setting) if (rdir(setting) / "gauge.jsonl").exists() else {}

    # ---- V2 (or V0 on dev)
    if G:
        by = {}
        for (g, tid), r in G.items():
            if r.get("status") == 0:
                by.setdefault(g, []).append(EPS1 * r["primal"])
        far = [x for g in by if g.startswith("far") for x in by[g]]
        near = by["near"]
        mw = mannwhitneyu(far, near, alternative="greater")
        v2 = {"n": {g: len(v) for g, v in by.items()}, "median_eps_gamma": {g: float(np.median(v)) for g, v in by.items()},
              "q25_q75": {g: [float(np.quantile(v, 0.25)), float(np.quantile(v, 0.75))] for g, v in by.items()},
              "median_far": float(np.median(far)), "median_near": float(np.median(near)), "mannwhitney_p_far_gt_near": float(mw.pvalue),
              "median_phi_norm": {g: float(np.median([r["phi_norm"] for (gg, _), r in G.items() if gg == g and r.get("status") == 0])) for g in by},
              "max_duality_gap": float(max(abs(r["primal"] - r["dual"]) / r["dual"] for r in G.values() if r.get("status") == 0)),
              "lp_failures": sum(1 for r in G.values() if r.get("status") != 0)}
        if ch.get("V2"):
            v2.update(tau_near=ch["V2"]["tau_near"], tau_far=ch["V2"]["tau_far"], formed=ch["V2"]["threshold_prediction_formed"])
            order_ok = bool(np.median(far) > np.median(near) and mw.pvalue <= 0.01)
            thr_ok = bool(np.median(far) >= ch["V2"]["tau_far"] and np.median(near) <= ch["V2"]["tau_near"])
            v2["ordering_test_pass"], v2["threshold_test_pass"] = order_ok, thr_ok
            v2["verdict"] = ("REFUTED" if not order_ok else "SUPPORTED" if (ch["V2"]["threshold_prediction_formed"] and thr_ok)
                             else "ORDERING ONLY")
        out["V2"] = v2

    # ---- V3 and V5
    blocks = {}
    for kind, seeds in (("head", HEAD["seeds"]), ("deep", DEEPC["seeds"])):
        if not (R.RUNS / setting / kind).exists():
            continue
        base_test = C["Z_new_test"] if kind == "head" else np.load(rdir(setting, kind) / "base.npz")["new_test"]
        base_old = C["Z_old_test"] if kind == "head" else np.load(rdir(setting, kind) / "base.npz")["old_test"]
        st0, so0 = R.task_stats(base_test, test), R.task_stats(base_old, old)
        res = {"base_new_test": R.summary(st0), "base_old_test": R.summary(so0)}
        for eps in (EPS1, EPS2):
            blk = arm_block(setting, kind, S, ch[kind], seeds, base_test, base_old, eps)
            if not blk:
                continue
            blk["_tasks"] = test
            r = verdict_block(blk, st0["lnrank"], clusters, fams)
            # secondary metrics, observed retention on unprotected old tasks, frontier ratio
            for arm, rows in blk.items():
                if arm == "_tasks":
                    continue
                sec = [R.task_stats(x["Zs_test"], test) for x in rows]
                r["arms"][arm]["mean_neg_lnQ_gain"] = float(np.mean([np.log(s_["Q"]).mean() - np.log(st0["Q"]).mean() for s_ in sec]))
                r["arms"][arm]["log_odds_gain_mean"] = float(np.mean([(_logit(s_["Q"]) - _logit(st0["Q"])).mean() for s_ in sec]))
                if "Zs_old" in rows[0]:
                    so = [R.task_stats(x["Zs_old"], old) for x in rows]
                    rr = {f"B{B}": float(np.mean([R.rho_ret(so0["Q"], s_["Q"], B) for s_ in so])) for B in (1, 8, 64)}
                    r["arms"][arm]["old_heldout"] = {"dMLR": float(np.mean([s_["lnrank"].mean() - so0["lnrank"].mean() for s_ in so])),
                                                    "rho_ret": rr, "generalises": bool(max(rr.values()) <= 1 - np.exp(-eps))}
                    # amendment A9: what the certificate on P does not cover (old held-out prompts, same floor)
                    from src.ret7c import L_change
                    KMo, VMo = R.kmask(old), R.vmask(old)
                    oo = [R.osc(x["Zs_old"] - base_old, KMo) for x in rows]
                    Lo = [L_change(base_old, x["Zs_old"] - base_old, KMo, VMo) for x in rows]
                    r["arms"][arm]["old_heldout"].update(
                        osc_max=float(np.max([o.max() for o in oo])), share_osc_above_eps=float(np.mean([(o > eps).mean() for o in oo])),
                        share_certified_odds_below_minus_eps=float(np.mean([(l < -eps).mean() for l in Lo])),
                        mean_osc_ratio_heldout_over_P=float(np.mean([o.mean() / max(float(x["oscP"].mean()), 1e-12) for o, x in zip(oo, rows)])))
                fr = []
                for (g, tid), gr in G.items():
                    if g == "far_newfam" and gr.get("status") == 0 and tid in idx_test:
                        i = idx_test[tid]
                        lg = [lo_gain20(base_test[i], x["Zs_test"][i], test[i]["valid"]) for x in rows]
                        if lg[0] is not None:
                            fr.append(np.mean(lg) / (eps * gr["primal"]))
                if fr:
                    r["arms"][arm]["frontier_ratio"] = {"n": len(fr), "median": float(np.median(fr)), "max": float(np.max(fr))}
                if "info" in rows[0]:
                    inf = [json.loads(str(x["info"])) for x in rows]
                    r["arms"][arm]["info"] = {k: [i_.get(k) for i_ in inf] for k in ("train_s", "cert_eval_s", "null_free_median", "null_free", "null_rank") if any(k in i_ for i_ in inf)}
            res[f"eps{eps:g}"] = r
            blocks[(kind, eps)] = blk
        out["V3_head" if kind == "head" else "V5_deep"] = res

    # ---- V1 (correctness; head adapters of V3 at eps = 0.05)
    if G and "tg_near" in meta and "tg_far_newfam" in meta:        # on dev this is a dry run of the same code
        U = C["H_P"].astype(np.float64) / c
        Ualt = C["H_P_alt"].astype(np.float64) / c
        KMP = R.kmask(S["P"])
        Z0P = C["Z_P"]
        tv = target_vectors(C, meta)
        tgs = [("near", t) for t in meta["tg_near"][:10]] + [("far_newfam", t) for t in meta["tg_far_newfam"][:10]]
        v1 = {"n_targets": len(tgs), "a_gap": 0.0, "a_resid": 0.0, "b_violations": 0, "b_checks": 0, "c_max_rel_err": 0.0,
              "d_checks": 0, "d_violations": 0, "e_max_osc_P_other_batches": 0.0, "e_max_gain_shift": 0.0}
        hb = blocks.get(("head", EPS1), {})
        for g, tid in tgs:
            r = G[(g, tid)]
            phi = np.load(rdir(setting, "phi") / (f"{g}|{tid}".replace("|", "__") + ".npy"))
            gam = r["primal"]
            task, Zt = (old[idx_old[tid]], C["Z_old_test"][idx_old[tid]]) if g == "near" else (test[idx_test[tid]], C["Z_new_test"][idx_test[tid]])
            v1["a_gap"] = max(v1["a_gap"], abs(r["primal"] - r["dual"]) / r["dual"])
            v1["a_resid"] = max(v1["a_resid"], r["dual_resid"])
            V = np.zeros(R.N_LET, dtype=bool)
            V[list(task["valid"])] = True
            sh = EPS1 * (U @ phi)                                    # shift of the V letters at each protected prompt
            z0 = np.where(KMP, Z0P, -np.inf)
            z1 = z0 + sh[:, None] * V[None, :]
            l0 = z0 - np.log(np.exp(z0 - z0.max(1, keepdims=True)).sum(1, keepdims=True)) - z0.max(1, keepdims=True)
            l1 = z1 - np.log(np.exp(z1 - z1.max(1, keepdims=True)).sum(1, keepdims=True)) - z1.max(1, keepdims=True)
            dl = np.where(KMP, l1 - l0, 0.0)
            v1["b_checks"] += int(KMP.sum())
            v1["b_violations"] += int((np.abs(dl) > EPS1 * (1 + 1e-9)).sum())
            K = len(task["candidates"])
            a_vec = tv[(g, tid)].astype(np.float64) / c
            zt0 = Zt[:K]
            zt1 = zt0 + EPS1 * (phi @ a_vec) * V[:K]
            q = lambda z: np.exp(z - z.max())[V[:K]].sum() / np.exp(z - z.max()).sum()
            Q0, Q1 = q(zt0), q(zt1)
            lhs = np.log((1 - Q1) / Q1) - np.log((1 - Q0) / Q0)
            v1["c_max_rel_err"] = max(v1["c_max_rel_err"], abs(lhs + EPS1 * gam) / (EPS1 * gam))
            for arm, rows in hb.items():
                if arm == "_tasks":
                    continue
                for x in rows:
                    Za, Zb = (x["Zs_old"][idx_old[tid]], C["Z_old_test"][idx_old[tid]]) if g == "near" else (x["Zs_test"][idx_test[tid]], C["Z_new_test"][idx_test[tid]])
                    dd = (Za - Zb)[:20]                  # fixed index set: the first 20 letters (K >= 20 everywhere)
                    lo = lo_gain20(Zb, Za, task["valid"])
                    v1["d_checks"] += 2
                    v1["d_violations"] += int(dd.max() - dd.min() > EPS1 * gam * (1 + 1e-9)) + int(lo is not None and lo > EPS1 * gam * (1 + 1e-9))
                    v1["d_max_ratio"] = max(v1.get("d_max_ratio", 0.0), float((dd.max() - dd.min()) / (EPS1 * gam)))
            v1["e_max_osc_P_other_batches"] = max(v1["e_max_osc_P_other_batches"], float(np.abs(EPS1 * (Ualt @ phi)).max()))
            if g == "far_newfam" or g == "near":
                k_ = "tg_" + g
                alt = C["H_" + k_][meta[k_].index(tid)].astype(np.float64) / c
                v1["e_max_gain_shift"] = max(v1["e_max_gain_shift"], float(abs(EPS1 * (phi @ alt) - EPS1 * (phi @ a_vec))))
        v1["pass"] = bool(v1["a_gap"] <= 1e-6 and v1["a_resid"] <= 1e-6 and v1["b_violations"] == 0 and v1["c_max_rel_err"] <= 1e-9
                          and v1["d_violations"] == 0)
        out["V1"] = v1

    # ---- V4 (verifier-free retention bound), eps = 0.05 adapters + unshrunk seed 0
    v4 = {}
    n = len(old)
    VMo = R.vmask(old)
    for kind in ("head", "deep"):
        blk = blocks.get((kind, EPS1))
        if not blk:
            continue
        base_old = C["Z_old_test"] if kind == "head" else np.load(rdir(setting, kind) / "base.npz")["old_test"]
        so0 = R.task_stats(base_old, old)
        j = 0
        for arm, rows in blk.items():
            if arm == "_tasks":
                continue
            for si, x in enumerate(rows):
                for which in (["Zs_old"] + (["Z1_old"] if si == 0 and "Z1_old" in x else [])):
                    if which not in x:
                        continue
                    so = R.task_stats(x[which], old)
                    target = max(R.rho_ret(so0["Q"], so["Q"], B) for B in BUDGETS)
                    rng = np.random.default_rng(4242 + j)
                    j += 1
                    Us = np.array([R.c2_bound(so0["Q"], so["Q"], so0["logq"], so["logq"], VMo, n, 0.05, rng) for _ in range(1000)])
                    v4[f"{kind}|{arm}|seed{si}|{'shrunk' if which == 'Zs_old' else 'unshrunk'}"] = {
                        "target_max_rho_ret": float(target), "rho_ret_B1": R.rho_ret(so0["Q"], so["Q"], 1),
                        "coverage": float((Us >= target).mean()), "accept_rate": float((Us <= 0.05).mean()),
                        "median_bound": float(np.median(Us)), "median_slack": float(np.median(Us) - target)}
    if v4:
        cov = min(v["coverage"] for v in v4.values())
        small = [v for v in v4.values() if v["target_max_rho_ret"] <= 0.01]
        big = [v for v in v4.values() if v["target_max_rho_ret"] > 0.05]
        out["V4"] = {"n_tasks": n, "radius": float(np.sqrt(np.log(20) / (2 * n))), "adapters": v4, "min_coverage": cov,
                     "valid": bool(cov >= 0.93), "n_small_target": len(small),
                     "useful": bool(small and all(v["accept_rate"] >= 0.90 for v in small)),
                     "n_big_target": len(big), "false_accepts_ok": bool(all(v["accept_rate"] <= 0.05 for v in big)),
                     "median_slack_head": float(np.median([v["median_slack"] for k, v in v4.items() if k.startswith("head")] or [np.nan])),
                     "median_slack_deep": float(np.median([v["median_slack"] for k, v in v4.items() if k.startswith("deep")] or [np.nan]))}
    f = R.LAB / "research" / f"v7_results_{setting}.json"
    f.write_text(json.dumps(out, indent=1))
    log("written", f)




def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--setting", default="confirm", choices=["dev", "confirm"])
    cmd_report(ap.parse_args(argv))


if __name__ == "__main__":
    main()
