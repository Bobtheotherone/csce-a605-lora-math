"""Phase 7, analysis V7 driver (pre-registration: research/prereg/PHASE7_V7_PREREG.md). Run from lab/:
  python -m tools.v7c run --setting dev --seed 0 --mode grid [--only arm,arm]     round 1 + the round-2 arms; resumable
  python -m tools.v7c run --setting confirm --seed S --mode final                 frozen arms and knobs
  python -m tools.v7c select                                                      dev table, knob choice, test arm
Statistics of the confirmation runs: tools/v7c_report.py (reads the stored arrays only)."""
from __future__ import annotations

import argparse
import json
import sys
import time

import numpy as np

from src import ret7 as R
from src import ret7c as C
from tools import v7

log = v7.log


def tag(arm, knob, seed) -> str:
    return f"{arm}_k{knob:g}_s{seed}"


def _ext() -> dict:
    f = R.RUNS / "dev" / "v7c_ext.json"
    return json.loads(f.read_text()) if f.exists() else {}


def grid_for(arm) -> list:
    return sorted(set(C.GRID[arm]) | set(_ext().get(arm, [])))


def dev_sel() -> dict:
    f = R.RUNS / "dev" / "v7c_select.json"
    return json.loads(f.read_text()) if f.exists() else {}


def run_list(mode, seed=0) -> list:
    if mode == "final":                      # amendment V7-A1: the reported-only arms run for seed 0 only
        ch = R.frozen_choices()["v7"]
        main = ["plain", "kl", "null", "projagg", ch["test_arm"]]
        arms = main + ([a for a in ch["arms"] if a not in main] if seed == 0 else [])
        return [(a, ch["knobs"][a]) for a in arms]
    kl, ce = grid_for("kl"), grid_for("cert")
    runs = [("plain", 0.0), ("proj", 0.0), ("cert", ce[1]), ("kl", kl[1]), ("projagg", 0.0), ("null", C.NULL_TOL)]
    runs += [("kl", b) for b in kl if b != kl[1]] + [("cert", l) for l in ce if l != ce[1]]
    sel = dev_sel()
    ch, need = sel.get("choice", {}), sel.get("edge_extension_needed", {})
    if "kl" in ch and "kl" not in need:
        runs.append(("klp", ch["kl"]))
    if "cert" in ch and "cert" not in need:
        runs.append(("projcert", ch["cert"]))
    return runs


def cmd_run(a):
    import torch
    from src import lm
    if a.setting == "confirm":
        R.require_frozen()
        if a.mode != "final" or a.steps or a.sub:
            sys.exit("the confirm setting runs the frozen choices only")
    S = C.setting2(a.setting)
    out = v7.rdir(a.setting, "v7c" + (("_" + a.sub) if a.sub else ""))
    cfg = dict(C.CFG)
    if a.steps:                                              # smoke test of the code paths, dev only
        cfg.update(steps=a.steps, mine_first=2, mine_every=4, refresh_every=2, n_active=16, hard_pool=8)
    seed = a.seed
    runs = run_list(a.mode, seed)
    if a.only:
        runs = [r for r in runs if r[0] in a.only.split(",")]
    todo = [r for r in runs if not (out / (tag(r[0], r[1], seed) + ".npz")).exists()]
    log(f"v7c {a.setting} {a.mode} seed {seed}: {len(todo)} runs to do of {len(runs)}; sizes",
        {k: len(S[k]) for k in ("P", "PG", "P2", "Ga", "Gb", "cal", "rep", "new_test")})
    r1f, r1j = out / f"round1_s{seed}.lora.pt", out / f"round1_s{seed}.json"
    if not todo and r1j.exists():
        return
    model, tok = R.load_theta0(a.setting)
    enc = {g: lm.encode(tok, C.prompts_of(S[g])) for g in ("P", "P2", "cal", "rep", "new_test")}
    fwd = lambda pm, g: R.forward(pm, tok, None, ids=g)
    mk = lambda sd: R.make_lora(model, R.DEEP["r"], R.DEEP["alpha"], R.DEEP["targets"], sd)
    mlr = lambda Z: float(R.task_stats(Z, S["new_test"])["lnrank"].mean())

    # ---------------- round 1: null-space LoRA (T11.7) on G_a, then merged
    t0 = time.time()
    pm = mk(seed)
    pm.eval()
    b0 = {g: fwd(pm, enc[g]) for g in ("P", "new_test")}                     # theta_0 (B = 0)
    info1 = json.loads(r1j.read_text()) if r1j.exists() else {}
    if r1f.exists():
        pm.load_state_dict(torch.load(r1f), strict=False)
    else:
        ef = v7.rdir(a.setting, "deep") / "null_eigs.pt"
        if ef.exists():
            eigs = torch.load(ef)
        else:
            eigs = R.null_eigs(pm, tok, C.prompts_of(S["P"]), log=log)
            torch.save(eigs, ef)
        npj = R.NullProj(pm, eigs, C.NULL_TOL)
        hist = R.train_deep(pm, tok, S["Ga"], None, None, None, "null", C.NULL_TOL, C.EPS, seed, cfg["steps"],
                            cfg["lr"], R.DEEP["batch"], log=log)
        npj.fold()
        torch.save(R.lora_state(pm), r1f)
        info1 = {"free_dims_by_layer_first6": [int(x) for x in npj.free[::2]][:6], "free_dims_max": int(max(npj.free)),
                 "loss_first10": float(np.mean([h["task"] for h in hist[:10]])),
                 "loss_last10": float(np.mean([h["task"] for h in hist[-10:]])), "train_s": round(time.time() - t0, 1)}
        del eigs, npj
    model = pm.merge_and_unload()
    del pm
    torch.cuda.empty_cache()

    # ---------------- theta_1: reference logits (wrapper with B = 0), round-1 certificate
    ids_all, tasks_all = enc["P2"] + enc["cal"], S["P2"] + S["cal"]
    KM_all, VM_all = R.kmask(tasks_all), R.vmask(tasks_all)
    n_prot, n_old = len(S["P2"]), len(S["P"])
    sel_all = np.ones(len(ids_all), dtype=bool)
    sel_P = sel_all.copy()
    sel_P[n_prot:] = False
    KM_rep, VM_rep = R.kmask(S["rep"]), R.vmask(S["rep"])
    pm = mk(1000 + seed)
    pm.eval()
    bf = out / f"base_s{seed}.npz"
    if bf.exists():
        base = dict(np.load(bf))
    else:
        base = {"all": fwd(pm, ids_all), "test": fwd(pm, enc["new_test"]), "rep": fwd(pm, enc["rep"]), "P": fwd(pm, enc["P"])}
        np.savez(bf, **base)
    if "round1_gain" not in info1:
        KMp, VMp = R.kmask(S["P"]), R.vmask(S["P"])
        D = base["P"] - b0["P"]
        info1.update(osc_max_P=float(R.osc(D, KMp).max()), minL_P=float(C.L_change(b0["P"], D, KMp, VMp).min()),
                     MLR_theta0=mlr(b0["new_test"]), MLR_theta1=mlr(base["test"]),
                     round1_gain=mlr(b0["new_test"]) - mlr(base["test"]), n_Ga=len(S["Ga"]), n_Gb=len(S["Gb"]))
        r1j.write_text(json.dumps(info1, indent=1))
    log("round 1:", json.dumps(info1))
    model = pm.unload()
    del pm
    base_mlr = mlr(base["test"])

    # ---------------- round-2 arms
    eigs2 = None
    for arm, knob in todo:
        if not C.on_ac():
            log("on battery: stopping before the next run (resumable)")
            sys.exit(2)
        t0 = time.time()
        pm = mk(1000 + seed)
        pm.eval()
        npj = None
        if arm == "null":
            if eigs2 is None:
                eigs2 = R.null_eigs(pm, tok, C.prompts_of(S["P2"]), log=log)
            npj = R.NullProj(pm, eigs2, knob)
            log(f"  null-space tol {knob:g}: free dims by layer (first 6) {[int(x) for x in npj.free[::2]][:6]} max {max(npj.free)}")
        torch.cuda.reset_peak_memory_stats()
        hist, st = C.train2(pm, tok, S["Gb"], enc["P2"], S["P2"], base["all"][:n_prot], n_old, arm, knob, C.EPS, seed, cfg, log)
        t_train = time.time() - t0
        info = {"null_free_max": int(max(npj.free)) if npj is not None else None}
        if npj is not None:
            npj.fold()
        sc = R.Scaler(pm)
        t1 = time.time()
        s, Ls, L1, n_full = C.cert_floor(pm, tok, sc, ids_all, base["all"], KM_all, VM_all, sel_all, log=log)
        arr = {"s": s, "Ls": Ls, "L1": L1}

        def ev(name):
            arr["Zt_" + name], arr["Zr_" + name] = fwd(pm, enc["new_test"]), fwd(pm, enc["rep"])
        ev("s")
        if a.sp or (a.mode == "final" and seed == 0):          # the uncalibrated floor (P2 only), for comparison
            sP, LsP, _, n2 = C.cert_floor(pm, tok, sc, ids_all, base["all"], KM_all, VM_all, sel_P, log=log, L1=L1)
            arr.update(s_P=sP, LsP=LsP)
            n_full += n2
            if sP == s:
                arr["Zt_sP"], arr["Zr_sP"] = arr["Zt_s"], arr["Zr_s"]
            else:
                ev("sP")
        if a.mode == "grid" or seed == 0 or arm == "null":     # NULL: H7a is stated at full scale, every seed
            sc.set(1.0)
            ev("1")
        info.update(train_s=round(t_train, 1), cert_eval_s=round(time.time() - t1, 1), n_full_passes=n_full,
                    steps=len(hist), loss_first10=float(np.mean([h["task"] for h in hist[:10]])),
                    loss_last10=float(np.mean([h["task"] for h in hist[-10:]])),
                    pen_last10=float(np.mean([h.get("pen", 0.0) for h in hist[-10:]])),
                    peak_gb=round(torch.cuda.max_memory_allocated() / 1e9, 2), **st)
        np.savez(out / (tag(arm, knob, seed) + ".npz"), info=json.dumps(info), **arr)
        sc.set(1.0)
        torch.save(R.lora_state(pm), out / (tag(arm, knob, seed) + ".lora.pt"))
        Lr = C.L_change(base["rep"], arr["Zr_s"] - base["rep"], KM_rep, VM_rep)
        log("v7c", tag(arm, knob, seed), f"s*={s:.4f} gain_at_floor={base_mlr - mlr(arr['Zt_s']):.4f}",
            (f"s_P={arr['s_P']:.4f} gain_sP={base_mlr - mlr(arr['Zt_sP']):.4f}" if "s_P" in arr else ""),
            (f"gain_unshrunk={base_mlr - mlr(arr['Zt_1']):.4f}" if "Zt_1" in arr else ""),
            f"minL1_P2={L1[:n_prot].min():.3f} minL1_cal={L1[n_prot:].min():.3f}",
            f"rep_share_below={float((Lr < -C.EPS).mean()):.4f}", info)
        model = pm.unload()
        del pm, sc
        torch.cuda.empty_cache()


CURVE_S = [1.0, 0.5, 0.25, 0.125, 0.0625]


def cmd_curve(a):
    """amendment V7-A2: every stored round-2 adapter at the scales CURVE_S. Stores, per scale, the logits of the new
    test set and the change L of the certified log-odds on CAL; resumable (one .curve.npz per adapter)."""
    import torch
    from src import lm
    if a.setting == "confirm":
        ch = R.require_frozen()["choices"]["v7"]
        if a.seed != 0:
            sys.exit("confirm curves are computed for seed 0 only (amendment V7-A2)")
        want = [tag(x, ch["knobs"][x], 0) for x in ["plain", "kl", "null", "projagg", ch["test_arm"]] + [ch.get("mean_floor_arm")] if x]
    else:
        want = None
    S = C.setting2(a.setting)
    out = v7.rdir(a.setting, "v7c")
    seed = a.seed
    fs = [f for f in sorted(out.glob(f"*_s{seed}.lora.pt")) if not f.name.startswith("round1")]
    fs = [f for f in fs if (want is None or f.name.replace(".lora.pt", "") in want) and not (out / f.name.replace(".lora.pt", ".curve.npz")).exists()]
    log(f"curve {a.setting} seed {seed}: {len(fs)} adapters")
    if not fs:
        return
    model, tok = R.load_theta0(a.setting)
    pm = R.make_lora(model, R.DEEP["r"], R.DEEP["alpha"], R.DEEP["targets"], seed)
    pm.load_state_dict(torch.load(out / f"round1_s{seed}.lora.pt"), strict=False)
    model = pm.merge_and_unload()
    del pm
    enc = {g: lm.encode(tok, C.prompts_of(S[g])) for g in ("cal", "new_test", "rep")}
    KMc, VMc = R.kmask(S["cal"]), R.vmask(S["cal"])
    with_rep = a.setting == "confirm"                     # REP at every scale: needed for H7c at the mean floor
    base_cal = None
    for f in fs:
        if not R.on_ac():
            log("on battery: stopping before the next adapter (resumable)")
            sys.exit(2)
        t0 = time.time()
        pm = R.make_lora(model, R.DEEP["r"], R.DEEP["alpha"], R.DEEP["targets"], 1000 + seed)
        pm.eval()
        if base_cal is None:
            base_cal = R.forward(pm, tok, None, ids=enc["cal"])            # theta_1 on CAL with the CAL-only batches
        pm.load_state_dict(torch.load(f), strict=False)
        sc = R.Scaler(pm)
        arr = {"scales": np.array(CURVE_S), "base_cal": base_cal}
        for i, s in enumerate(CURVE_S):
            sc.set(s)
            arr[f"Zt_{i}"] = R.forward(pm, tok, None, ids=enc["new_test"])
            arr[f"Lc_{i}"] = C.L_change(base_cal, R.forward(pm, tok, None, ids=enc["cal"]) - base_cal, KMc, VMc)
            if with_rep:
                arr[f"Zr_{i}"] = R.forward(pm, tok, None, ids=enc["rep"])
        np.savez(out / f.name.replace(".lora.pt", ".curve.npz"), **arr)
        log("curve", f.name, f"{time.time() - t0:.0f}s")
        model = pm.unload()
        del pm, sc
        torch.cuda.empty_cache()


def curve_rows(f, S, base_ln, Q0c) -> list:
    """per scale: gain on the new test set, rho_ret(1), rho_ret(8) and the share below -eps on CAL."""
    d = np.load(f)
    lo0 = np.log(Q0c) - np.log1p(-Q0c)
    rows = []
    for i, s in enumerate(d["scales"]):
        Q1 = 1.0 / (1.0 + np.exp(-(lo0 + d[f"Lc_{i}"])))                    # exact: L is the change of the log-odds of V
        rows.append({"s": float(s), "gain": float(base_ln.mean() - R.task_stats(d[f"Zt_{i}"], S["new_test"])["lnrank"].mean()),
                     "rho1": R.rho_ret(Q0c, Q1, 1), "rho8": R.rho_ret(Q0c, Q1, 8), "share_below": float((d[f"Lc_{i}"] < -C.EPS).mean()),
                     "minL": float(d[f"Lc_{i}"].min())})
    return rows


def mean_floor(rows, cap=0.025):
    ok = [r for r in rows if r["rho1"] <= cap and r["rho8"] <= cap]
    return max(ok, key=lambda r: r["s"]) if ok else None


def row_of(setting, f, S, base, base_ln) -> dict:
    d = np.load(f)
    n_prot = len(S["P2"])
    KM_rep, VM_rep = R.kmask(S["rep"]), R.vmask(S["rep"])
    cl = np.array([t["cluster"] for t in S["rep"]])
    so0 = R.task_stats(base["rep"], S["rep"])
    L1 = d["L1"]
    out = {"s": float(d["s"]), "minL1_P2": float(L1[:n_prot].min()), "share_P2_below_1": float((L1[:n_prot] < -C.EPS).mean()),
           "minL1_cal": float(L1[n_prot:].min()), "share_cal_below_1": float((L1[n_prot:] < -C.EPS).mean())}
    if "s_P" in d:
        out["s_P"] = float(d["s_P"])
    for name in ("s", "sP", "1"):
        if "Zt_" + name not in d:
            continue
        Lr = C.L_change(base["rep"], d["Zr_" + name] - base["rep"], KM_rep, VM_rep)
        bad = Lr < -C.EPS
        so = R.task_stats(d["Zr_" + name], S["rep"])
        out["gain_" + name] = float(base_ln.mean() - R.task_stats(d["Zt_" + name], S["new_test"])["lnrank"].mean())
        out["rep_share_below_" + name] = float(bad.mean())
        out["rep_clusters_below_" + name] = int(len(set(cl[bad])))
        out["rep_minL_" + name] = float(Lr.min())
        out["rep_rho1_" + name] = R.rho_ret(so0["Q"], so["Q"], 1)
        out["rep_dMLR_" + name] = float(so["lnrank"].mean() - so0["lnrank"].mean())
    info = json.loads(str(d["info"]))
    out.update({k: info.get(k) for k in ("train_s", "cert_eval_s", "overhead_s", "scans", "refreshes", "proj_steps",
                                         "active_sum", "loss_last10", "pen_last10", "scan_minL", "scan_share_below")})
    return out


def cmd_select(a):
    S = C.setting2("dev")
    out = v7.rdir("dev", "v7c")
    base = dict(np.load(out / "base_s0.npz"))
    base_ln = R.task_stats(base["test"], S["new_test"])["lnrank"]
    res = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "round1": json.loads((out / "round1_s0.json").read_text()),
           "sizes": {k: len(S[k]) for k in ("P", "PG", "P2", "Ga", "Gb", "cal", "rep", "new_test")},
           "rep_clusters": len({t["cluster"] for t in S["rep"]}), "cal_clusters": len({t["cluster"] for t in S["cal"]}),
           "base_MLR_theta1": float(base_ln.mean()), "grid": {}, "choice": {}, "edge_extension_needed": {}}
    Q0c = None
    for arm in C.ARMS:
        rows = {}
        for f in sorted(out.glob(f"{arm}_k*_s0.npz")):
            if f.name.endswith(".curve.npz"):
                continue
            r = row_of("dev", f, S, base, base_ln)
            cf = out / f.name.replace(".npz", ".curve.npz")
            if cf.exists():                                # amendment V7-A2: frontier curve and the mean floor
                if Q0c is None:
                    Q0c = R.task_stats(np.load(cf)["base_cal"], S["cal"])["Q"]
                r["curve"] = curve_rows(cf, S, base_ln, Q0c)
                mf = mean_floor(r["curve"])
                r["s_rho"], r["gain_rho"] = (mf["s"], mf["gain"]) if mf else (0.0, 0.0)
            rows[f.name.split("_k")[1].split("_s0")[0]] = r
        res["grid"][arm] = rows
        if arm in C.GRID:
            g = grid_for(arm)
            if all(f"{k:g}" in rows for k in g):
                best = max(g, key=lambda k: (rows[f"{k:g}"]["gain_s"], -g.index(k)))
                res["choice"][arm] = best
                if not _ext().get(arm) and g.index(best) in (0, len(g) - 1):
                    res["edge_extension_needed"][arm] = best / 10 if g.index(best) == 0 else best * 10
    one = lambda arm: next(iter(res["grid"][arm].values()), None) if arm not in C.GRID else res["grid"][arm].get(f"{res['choice'].get(arm, -1):g}")
    cand = {arm: one(arm)["gain_s"] for arm in C.CERT_ARMS if one(arm) is not None}
    if len(cand) == len(C.CERT_ARMS) and not res["edge_extension_needed"]:
        res["test_arm"] = max(C.CERT_ARMS, key=lambda k: (cand[k], -C.CERT_ARMS.index(k)))
    mfc = {arm: one(arm)["gain_rho"] for arm in C.ARMS if one(arm) is not None and "gain_rho" in one(arm)}
    if len(mfc) == len(C.ARMS):
        res["mean_floor_arm"] = max(C.ARMS, key=lambda k: (mfc[k], -C.ARMS.index(k)))
    pl = one("plain")
    if pl is not None:
        res["trainability_gain"] = pl.get("gain_1")
        res["trainability_pass"] = bool(pl.get("gain_1", -1) >= 0.10)
    (R.RUNS / "dev" / "v7c_select.json").write_text(json.dumps(res, indent=1))
    print("round 1:", json.dumps(res["round1"]))
    print("sizes:", res["sizes"], "rep clusters", res["rep_clusters"], "cal clusters", res["cal_clusters"], "MLR theta1", round(res["base_MLR_theta1"], 4))
    hdr = f"{'arm':9s}{'knob':>7s}{'s*':>8s}{'s_P':>8s}{'gain@s*':>9s}{'gain@sP':>9s}{'gain@1':>8s}{'minL P2':>9s}{'%P2<':>7s}{'minLcal':>9s}{'%cal<':>7s}{'rep%@s*':>8s}{'repcl@s*':>9s}{'rep%@sP':>8s}{'rep%@1':>8s}{'rho1@s*':>9s}{'train':>7s}{'ovh':>6s}"
    print(hdr)
    for arm in C.ARMS:
        for k, r in res["grid"][arm].items():
            g = lambda key, f="{:.4f}": f.format(r[key]) if r.get(key) is not None else "-"
            print(f"{arm:9s}{k:>7s}{g('s'):>8s}{g('s_P'):>8s}{g('gain_s'):>9s}{g('gain_sP'):>9s}{g('gain_1'):>8s}{g('minL1_P2', '{:.3f}'):>9s}"
                  f"{g('share_P2_below_1', '{:.3f}'):>7s}{g('minL1_cal', '{:.3f}'):>9s}{g('share_cal_below_1', '{:.3f}'):>7s}{g('rep_share_below_s'):>8s}"
                  f"{g('rep_clusters_below_s', '{}'):>9s}{g('rep_share_below_sP'):>8s}{g('rep_share_below_1'):>8s}{g('rep_rho1_s', '{:.5f}'):>9s}"
                  f"{g('train_s', '{:.0f}'):>7s}{g('overhead_s', '{:.0f}'):>6s}")
    print("choice:", res["choice"], "| pending edge extension:", res["edge_extension_needed"], "| test arm:", res.get("test_arm"),
          "| trainability:", res.get("trainability_gain"), res.get("trainability_pass"))
    if Q0c is not None:
        print("\nfrontier curves (amendment V7-A2): per scale  gain | rho1 on CAL | rho8 on CAL | share of CAL below -eps;  s_rho = mean floor")
        for arm in C.ARMS:
            for k, r in res["grid"][arm].items():
                if "curve" in r:
                    print(f"{arm:9s}{k:>7s}  " + "  ".join(f"s={c['s']:<6g} {c['gain']:.3f}|{c['rho1']:.4f}|{c['rho8']:.4f}|{c['share_below']:.3f}" for c in r["curve"])
                          + f"   s_rho={r['s_rho']:g} gain={r['gain_rho']:.4f}")
        print("mean-floor arm:", res.get("mean_floor_arm"))


def cmd_extend(a):
    sel, ext = dev_sel(), _ext()
    for arm, v in sel.get("edge_extension_needed", {}).items():
        ext.setdefault(arm, []).append(v)
    (R.RUNS / "dev" / "v7c_ext.json").write_text(json.dumps(ext, indent=1))
    print(json.dumps(ext))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "select", "extend", "curve"])
    ap.add_argument("--setting", default="dev", choices=["dev", "confirm"])
    ap.add_argument("--mode", default="grid", choices=["grid", "final"])
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--only", default=None)
    ap.add_argument("--steps", type=int, default=None)
    ap.add_argument("--sub", default=None)
    ap.add_argument("--sp", action="store_true", help="also compute the uncalibrated floor s_P (P2 only)")
    a = ap.parse_args(argv)
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
