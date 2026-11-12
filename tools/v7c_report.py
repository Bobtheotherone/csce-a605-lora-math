"""Phase 7, analysis V7: statistics from the stored arrays (rules: research/prereg/PHASE7_V7_PREREG.md, section 7-8).
Reads the arrays written by tools.v7c; trains nothing; not part of the hash-frozen code (a defect in a table can be
fixed without touching a run; every change after the freeze is visible in git).
  python -m tools.v7c_report --setting confirm|dev     -> research/v7c_<setting>.json and a printed table"""
from __future__ import annotations

import argparse
import json
import math
import time

import numpy as np

from src import ret7 as R
from src import ret7c as C
from tools import v7
from tools.v7c import dev_sel, tag

BUD = (1, 4, 8)
DELTA = EPS_RET = 0.05


def cp_upper(k, n, conf=0.95) -> float:
    """exact (Clopper-Pearson) upper bound for a binomial proportion with k events among n units."""
    from scipy.stats import beta
    return 1.0 if k >= n else float(beta.ppf(conf, k + 1, n - k))


def decision(rho_ucb, rho_lcb, d_lcb, d_ucb) -> str:
    if rho_ucb <= EPS_RET and d_lcb >= DELTA:
        return "SUPPORT"
    if rho_lcb > EPS_RET or d_ucb < DELTA:
        return "FALSIFY"
    return "INCONCLUSIVE"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--setting", default="confirm", choices=["dev", "confirm"])
    a = ap.parse_args(argv)
    if a.setting == "confirm":
        ch = R.require_frozen()["choices"]["v7"]
        seeds = C.CFG["seeds"]
    else:
        s7 = dev_sel()
        k, c = s7.get("choice", {}).get("kl"), s7.get("choice", {}).get("cert")
        ch = {"test_arm": s7.get("test_arm"), "arms": C.ARMS,
              "knobs": {"plain": 0.0, "null": C.NULL_TOL, "projagg": 0.0, "proj": 0.0, "kl": k, "klp": k, "cert": c, "projcert": c}}
        seeds = [0]
    S = C.setting2(a.setting)
    out_dir = v7.rdir(a.setting, "v7c")
    test, rep = S["new_test"], S["rep"]
    cl_t, fam_t = np.array([t["cluster"] for t in test]), np.array([t["family"] for t in test])
    cl_r = np.array([t["cluster"] for t in rep])
    n_prot = len(S["P2"])
    KMr, VMr = R.kmask(rep), R.vmask(rep)
    base = {s: dict(np.load(out_dir / f"base_s{s}.npz")) for s in seeds if (out_dir / f"base_s{s}.npz").exists()}
    seeds = [s for s in seeds if s in base]
    bt = {s: R.task_stats(base[s]["test"], test) for s in seeds}
    br = {s: R.task_stats(base[s]["rep"], rep) for s in seeds}
    res = {"setting": a.setting, "time": time.strftime("%Y-%m-%d %H:%M:%S"), "choices": ch, "eps": C.EPS,
           "sizes": {k: len(S[k]) for k in ("P", "PG", "P2", "Ga", "Gb", "cal", "rep", "new_test")},
           "clusters": {"new_test": len(set(cl_t)), "rep": len(set(cl_r)), "cal": len({t["cluster"] for t in S["cal"]})},
           "round1": {str(s): json.loads((out_dir / f"round1_s{s}.json").read_text()) for s in seeds},
           "base_MLR_theta1": {str(s): float(bt[s]["lnrank"].mean()) for s in seeds}, "arms": {}}
    ln, D = {}, {}
    for arm in ch["arms"]:
        if ch["knobs"].get(arm) is None:
            continue
        rows = {s: dict(np.load(f)) for s in seeds if (f := out_dir / (tag(arm, ch["knobs"][arm], s) + ".npz")).exists()}
        if not rows:
            continue
        ss = sorted(rows)
        st = {s: R.task_stats(rows[s]["Zt_s"], test) for s in ss}
        sr = {s: R.task_stats(rows[s]["Zr_s"], rep) for s in ss}
        ln[arm] = {s: st[s]["lnrank"] for s in ss}
        d = np.stack([bt[s]["lnrank"] - st[s]["lnrank"] for s in ss])
        b = R.two_level_boot(d, cl_t)
        Lr = {s: C.L_change(base[s]["rep"], rows[s]["Zr_s"] - base[s]["rep"], KMr, VMr) for s in ss}
        kbad = [int(len(set(cl_r[Lr[s] < -C.EPS]))) for s in ss]
        ncl = len(set(cl_r))
        x = {"n_seeds": len(ss), "gain": b["mean"], "gain_ci95": [b["q025"], b["q975"]], "gain_p": b["p_le0"],
             "gain_per_seed": [float(r.mean()) for r in d], "s_star": [float(rows[s]["s"]) for s in ss],
             "gain_by_family": {f: float(d.mean(0)[fam_t == f].mean()) for f in sorted(set(fam_t))},
             "minL_P2_at_s": [float(rows[s]["Ls"][:n_prot].min()) for s in ss], "minL_cal_at_s": [float(rows[s]["Ls"][n_prot:].min()) for s in ss],
             "minL_P2_full": [float(rows[s]["L1"][:n_prot].min()) for s in ss],
             "share_P2_below_full": [float((rows[s]["L1"][:n_prot] < -C.EPS).mean()) for s in ss],
             "share_cal_below_full": [float((rows[s]["L1"][n_prot:] < -C.EPS).mean()) for s in ss],
             "rep": {"share_prompts_below": [float((Lr[s] < -C.EPS).mean()) for s in ss], "clusters_below": kbad, "n_clusters": ncl,
                     "cluster_violation_cp95_upper_worst_seed": cp_upper(max(kbad), ncl), "min_L": [float(Lr[s].min()) for s in ss],
                     "dMLR": float(np.mean([sr[s]["lnrank"].mean() - br[s]["lnrank"].mean() for s in ss])),
                     "rho_ret": {f"B{B}": float(np.mean([R.rho_ret(br[s]["Q"], sr[s]["Q"], B) for s in ss])) for B in BUD}}}
        # H7c: the paper's C14.4 in its own form (exact success of an i.i.d. sampler; mean over seeds per task)
        c144 = {}
        for B in BUD:
            dr = np.stack([C.success(br[s]["Q"], B) - C.success(sr[s]["Q"], B) for s in ss])          # loss on REP (rho_ret)
            dn = np.stack([C.success(st[s]["Q"], B) - C.success(bt[s]["Q"], B) for s in ss])          # gain on the new test
            hr, hn = C.hoeffding_half(dr.shape[1]), C.hoeffding_half(dn.shape[1])
            br_, bn_ = R.two_level_boot(dr, cl_r, qs=[0.0125, 0.9875]), R.two_level_boot(dn, cl_t, qs=[0.0125, 0.9875])
            c144[f"B{B}"] = {"rho_ret": float(dr.mean()), "delta_new": float(dn.mean()),
                             "hoeffding": {"half_rho": hr, "half_delta": hn,
                                           "decision": decision(dr.mean() + hr, dr.mean() - hr, dn.mean() - hn, dn.mean() + hn)},
                             "bootstrap": {"rho_bounds": [br_["q"]["0.0125"], br_["q"]["0.9875"]], "delta_bounds": [bn_["q"]["0.0125"], bn_["q"]["0.9875"]],
                                           "decision": decision(br_["q"]["0.9875"], br_["q"]["0.0125"], bn_["q"]["0.0125"], bn_["q"]["0.9875"])}}
        x["C14_4"] = c144
        for name in ("sP", "1"):
            if all("Zt_" + name in rows[s] for s in ss):
                x["gain_" + name] = float(np.mean([bt[s]["lnrank"].mean() - R.task_stats(rows[s]["Zt_" + name], test)["lnrank"].mean() for s in ss]))
                Lq = [C.L_change(base[s]["rep"], rows[s]["Zr_" + name] - base[s]["rep"], KMr, VMr) for s in ss]
                x["rep"]["share_prompts_below_" + name] = [float((l < -C.EPS).mean()) for l in Lq]
                x["rep"]["clusters_below_" + name] = [int(len(set(cl_r[l < -C.EPS]))) for l in Lq]
            elif "Zt_" + name in rows[ss[0]]:
                x["gain_" + name + "_seed0"] = float(bt[ss[0]]["lnrank"].mean() - R.task_stats(rows[ss[0]]["Zt_" + name], test)["lnrank"].mean())
                Lq = C.L_change(base[ss[0]]["rep"], rows[ss[0]]["Zr_" + name] - base[ss[0]]["rep"], KMr, VMr)
                x["rep"]["share_prompts_below_" + name + "_seed0"] = float((Lq < -C.EPS).mean())
                x["rep"]["clusters_below_" + name + "_seed0"] = int(len(set(cl_r[Lq < -C.EPS])))
        if "s_P" in rows[ss[0]]:
            x["s_P_seed0"] = float(rows[ss[0]]["s_P"])
        inf = [json.loads(str(rows[s]["info"])) for s in ss]
        x["info"] = {k: [i.get(k) for i in inf] for k in ("train_s", "cert_eval_s", "overhead_s", "scans", "refreshes", "proj_steps", "active_sum", "scan_minL", "scan_share_below", "null_free_max")}
        if arm == "null" and all("Zt_1" in rows[s] for s in ss):                                    # H7a, at full scale
            d1 = np.stack([bt[s]["lnrank"] - R.task_stats(rows[s]["Zt_1"], test)["lnrank"] for s in ss])
            b1 = R.two_level_boot(d1, cl_t)
            res["H7a"] = {"null_gain_full_scale": b1["mean"], "ci95": [b1["q025"], b1["q975"]],
                          "verdict": "HOLDS" if b1["q975"] < 0.02 else "FAILS" if b1["q025"] >= 0.02 else "UNDECIDED"}
        res["arms"][arm] = x
        D[arm] = d
    ta = ch.get("test_arm")
    if ta in ln:
        comp, pv, pm_ = {}, {}, {}
        for c in ("kl", "null", "plain", "projagg", "klp", "cert", "proj", "projcert"):
            if c == ta or c not in ln:
                continue
            ss = sorted(set(ln[c]) & set(ln[ta]))
            b = R.two_level_boot(np.stack([ln[c][s] - ln[ta][s] for s in ss]), cl_t)
            comp[c] = {"D": b["mean"], "ci95": [b["q025"], b["q975"]], "p_test_better": b["p_le0"], "p_control_better": b["p_ge0"],
                       "n_seeds": len(ss), "seed_signs_test_better": int(sum((ln[c][s] - ln[ta][s]).mean() > 0 for s in ss))}
            if c in ("kl", "null", "plain", "projagg"):
                pv[c], pm_[c] = b["p_le0"], b["p_ge0"]
        h, hm = R.holm(pv), R.holm(pm_)
        for c in pv:
            comp[c]["holm_test_better"], comp[c]["holm_control_better"] = h[c], hm[c]
        g = res["arms"][ta]
        if g["gain"] >= 0.05 and g["gain_p"] <= 0.05 and len(pv) == 4 and all(comp[c]["holm_test_better"] and comp[c]["D"] > 0 for c in pv):
            v = "CONFIRMED"
        elif g["gain"] < 0.05 or any(comp[c]["holm_control_better"] for c in pv):
            v = "REFUTED"
        else:
            v = "PARTIAL"
        res["H7b"] = {"test_arm": ta, "comparisons": comp, "verdict": v}
        res["H7c"] = {"test_arm": ta, **{B: {"hoeffding": g["C14_4"][B]["hoeffding"]["decision"], "bootstrap": g["C14_4"][B]["bootstrap"]["decision"]} for B in g["C14_4"]}}
    # ---- amendment V7-A2: frontier curves (seed 0) and the mean floor; H7c at the mean floor for the mean-floor arm
    from tools.v7c import curve_rows, mean_floor
    s0 = seeds[0]
    curves, Q0c = {}, None
    for arm in ch["arms"]:
        cf = out_dir / (tag(arm, ch["knobs"][arm], s0) + ".curve.npz") if ch["knobs"].get(arm) is not None else None
        if cf is None or not cf.exists():
            continue
        d = np.load(cf)
        if Q0c is None:
            Q0c = R.task_stats(d["base_cal"], S["cal"])["Q"]
        rows = curve_rows(cf, S, bt[s0]["lnrank"], Q0c)
        mf = mean_floor(rows)
        curves[arm] = {"curve": rows, "s_rho": mf["s"] if mf else 0.0, "gain_rho": mf["gain"] if mf else 0.0}
        if arm == ch.get("mean_floor_arm") and mf is not None and f"Zr_{rows.index(mf)}" in d:
            i = rows.index(mf)
            sr_, st_ = R.task_stats(d[f"Zr_{i}"], rep), R.task_stats(d[f"Zt_{i}"], test)
            c144 = {}
            for B in BUD:
                dr = (C.success(br[s0]["Q"], B) - C.success(sr_["Q"], B))[None, :]
                dn = (C.success(st_["Q"], B) - C.success(bt[s0]["Q"], B))[None, :]
                hr, hn = C.hoeffding_half(dr.shape[1]), C.hoeffding_half(dn.shape[1])
                b1, b2 = R.two_level_boot(dr, cl_r, qs=[0.0125, 0.9875]), R.two_level_boot(dn, cl_t, qs=[0.0125, 0.9875])
                c144[f"B{B}"] = {"rho_ret": float(dr.mean()), "delta_new": float(dn.mean()),
                                 "hoeffding": decision(dr.mean() + hr, dr.mean() - hr, dn.mean() - hn, dn.mean() + hn),
                                 "bootstrap": decision(b1["q"]["0.9875"], b1["q"]["0.0125"], b2["q"]["0.0125"], b2["q"]["0.9875"]),
                                 "rho_bounds_boot": [b1["q"]["0.0125"], b1["q"]["0.9875"]], "delta_bounds_boot": [b2["q"]["0.0125"], b2["q"]["0.9875"]]}
            Lr_ = C.L_change(base[s0]["rep"], d[f"Zr_{i}"] - base[s0]["rep"], KMr, VMr)
            res["H7c_mean_floor"] = {"arm": arm, "seed": s0, "s_rho": mf["s"], "gain_MLR": mf["gain"], "C14_4": c144,
                                     "rep_share_prompts_below": float((Lr_ < -C.EPS).mean())}
    res["curves_seed0"] = curves
    res["theorem_bounds"] = {"per_prompt_drop_B1": math.tanh(C.EPS / 4), "per_prompt_drop_any_B": (math.exp(C.EPS) - 1) / math.e}
    (R.LAB / "research" / f"v7c_{a.setting}.json").write_text(json.dumps(res, indent=1))
    print(f"V7 {a.setting}: seeds {seeds}; round-1 gain {[round(res['round1'][str(s)]['round1_gain'], 4) for s in seeds]}; "
          f"round-1 osc max on P {[round(res['round1'][str(s)]['osc_max_P'], 5) for s in seeds]}; MLR(theta1) {[round(v, 4) for v in res['base_MLR_theta1'].values()]}")
    print(f"{'arm':9s}{'seeds':>6s}{'gain@s*':>9s}{'ci95':>19s}{'s* (per seed)':>24s}{'gain@1':>8s}{'%P2<@1':>8s}{'%cal<@1':>8s}{'rep%<@s*':>9s}{'repcl':>7s}{'cp95':>7s}{'rho1':>9s}{'dnew1':>8s}{'C14.4 B1 hoeff/boot':>26s}")
    for arm, x in res["arms"].items():
        g1 = x.get("gain_1", x.get("gain_1_seed0"))
        c1 = x["C14_4"]["B1"]
        print(f"{arm:9s}{x['n_seeds']:>6d}{x['gain']:>9.4f}{'[%.4f, %.4f]' % tuple(x['gain_ci95']):>19s}{' '.join('%.3f' % s for s in x['s_star']):>24s}"
              f"{(('%.4f' % g1) if g1 is not None else '-'):>8s}{np.mean(x['share_P2_below_full']):>8.3f}{np.mean(x['share_cal_below_full']):>8.3f}"
              f"{np.mean(x['rep']['share_prompts_below']):>9.4f}{max(x['rep']['clusters_below']):>7d}{x['rep']['cluster_violation_cp95_upper_worst_seed']:>7.3f}"
              f"{c1['rho_ret']:>9.5f}{c1['delta_new']:>8.4f}{(c1['hoeffding']['decision'] + ' / ' + c1['bootstrap']['decision']):>26s}")
    if curves:
        print("\nfrontier curves, seed 0 (V7-A2): per scale  gain | rho1 on CAL | rho8 on CAL | share of CAL below -eps;  s_rho = mean floor")
        for arm, cv in curves.items():
            print(f"{arm:9s}  " + "  ".join(f"s={c['s']:<6g} {c['gain']:.3f}|{c['rho1']:.4f}|{c['rho8']:.4f}|{c['share_below']:.3f}" for c in cv["curve"])
                  + f"   s_rho={cv['s_rho']:g} gain={cv['gain_rho']:.4f}")
    if "H7c_mean_floor" in res:
        print("H7c at the mean floor:", json.dumps(res["H7c_mean_floor"]))
    for k in ("H7a", "H7b", "H7c"):
        if k in res:
            print(k, json.dumps(res[k] if k != "H7b" else {"test_arm": res[k]["test_arm"], "verdict": res[k]["verdict"],
                                                             "D": {c: [round(v["D"], 4), v.get("holm_test_better")] for c, v in res[k]["comparisons"].items()}}))


if __name__ == "__main__":
    main()
