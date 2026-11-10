"""Phase 7 validation driver. Pre-registration: research/prereg/PHASE7_VALIDATION_PREREG.md.  Run from lab/:
  python -m tools.v7 theta0  --setting dev|confirm      stage-0 adapter (theta_0) and sanity gate S0
  python -m tools.v7 cache   --setting ..               theta_0 logits and final hidden states of every set
  python -m tools.v7 gauge   --setting .. [--workers 8] gauge LPs of V0 (dev) / V2 (confirm); resumable
  python -m tools.v7 head    --setting .. --mode grid|final     head arms (V3)
  python -m tools.v7 deep    --setting .. --mode grid|final     deep LoRA arms (V5); resumable per run
  python -m tools.v7 select                             dev: knob selection and thresholds by the pre-registered rules
  python -m tools.v7 freeze2                            stage-2 freeze (hashes of the pre-registration and the code)
  python -m tools.v7 report  --setting confirm          V1-V5 statistics from the stored arrays
Every confirm command goes through src.ret7.require_frozen()."""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np

from src import ret7 as R

BASE_ARMS = ["osc", "kl", "null", "plain"]
ARMS = BASE_ARMS + ["oscw"]                     # oscw: amendment A5 (added after the dev head grid; separate verdict)
OSC_LIKE = ("osc", "oscw")
GRID = {"osc": [1.0, 10.0, 100.0], "kl": [1.0, 10.0, 100.0], "null": [1e-4, 1e-3, 1e-2], "plain": [0.25, 0.5, 1.0],
        "oscw": [1e-5, 1e-3, 1e-1]}


def _ext() -> dict:
    f = R.RUNS / "dev" / "grid_ext.json"
    return json.loads(f.read_text()) if f.exists() else {}


def grid_for(kind, arm) -> list:
    """the arm's grid plus its edge extension, if any (amendment A4)."""
    base = GRID_DEEP.get(arm, GRID[arm]) if kind == "deep" else GRID[arm]
    return sorted(set(base) | set(_ext().get(kind, {}).get(arm, [])))


def dev_choice(kind) -> dict:
    f = R.RUNS / "dev" / "select.json"
    return json.loads(f.read_text()).get(kind, {}).get("choice", {}) if f.exists() else {}


def dev_lambda(kind):
    """lambda for the OSC-W grid: OSC's selected value, once that selection is final (no edge extension pending)."""
    f = R.RUNS / "dev" / "select.json"
    k = json.loads(f.read_text()).get(kind, {}) if f.exists() else {}
    if "osc" in k.get("choice", {}) and "osc" not in k.get("edge_extension_needed", {}):
        return k["choice"]["osc"]
    return None
EPS1, EPS2 = 0.05, 0.2
HEAD = dict(steps=1000, lr=1e-2, seeds=[0, 1, 2, 3, 4])
DEEPC = dict(steps=150, lr=3e-4, seeds=[0, 1, 2])           # steps: amendment A6
GRID_DEEP = {"osc": [0.01, 0.1, 1.0]}                       # amendment A6
BUDGETS = [1, 2, 4, 8, 16, 64]


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def rdir(setting, sub=None) -> Path:
    p = R.RUNS / setting / sub if sub else R.RUNS / setting
    p.mkdir(parents=True, exist_ok=True)
    return p


def tag(arm, knob, eps, seed, lam=None) -> str:
    """file stem of a run; OSC-W carries its lambda, so runs made with a superseded lambda are never picked up."""
    return f"{arm}_k{knob:g}" + ((f"_l{lam:g}" if lam is not None else "_lNA") if arm == "oscw" else "") + f"_e{eps:g}_s{seed}"


def prompts_of(ts):
    from src.prompts import repair_prompt
    return [repair_prompt(t)[0] for t in ts]


# ------------------------------------------------------------------ theta0
def cmd_theta0(a):
    import torch
    from src import lm
    S = R.setting(a.setting)
    out = R.theta0_dir(a.setting)
    out.mkdir(parents=True, exist_ok=True)
    resf = out / "theta0.json"
    if resf.exists():
        print(resf.read_text())
        return
    t0 = time.time()
    model, tok = lm.load(R.MODEL, dtype="fp32")
    op = prompts_of(S["old_test"])
    base = R.summary(R.task_stats(R.forward(model, tok, op), S["old_test"]))
    log("base on old held-out", base)
    c = R.STAGE0
    pm = R.make_lora(model, c["r"], c["alpha"], c["targets"], c["seed"])
    hist = R.train_deep(pm, tok, S["old_train"], None, None, None, "stage0", 1.0, 0.0, c["seed"], c["steps"], c["lr"],
                        c["batch"], warmup=c["warmup"], log=log)
    pm.save_pretrained(str(out / "adapter"))
    del pm, model
    torch.cuda.empty_cache()
    model, tok = R.load_theta0(a.setting)
    th = R.summary(R.task_stats(R.forward(model, tok, op), S["old_test"]))
    res = {"setting": a.setting, "stage0": c, "n_old_train": len(S["old_train"]), "n_old_test": len(S["old_test"]),
           "base_old_test": base, "theta0_old_test": th, "S0_gain_nats": base["MLR"] - th["MLR"],
           "S0_pass": bool(base["MLR"] - th["MLR"] >= 0.20), "loss_first10": float(np.mean([h["task"] for h in hist[:10]])),
           "loss_last10": float(np.mean([h["task"] for h in hist[-10:]])), "seconds": round(time.time() - t0, 1),
           "peak_gb": round(torch.cuda.max_memory_allocated() / 1e9, 2)}
    resf.write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))


# ------------------------------------------------------------------ cache
def cmd_cache(a):
    S = R.setting(a.setting)
    d = rdir(a.setting)
    if (d / "cache.npz").exists():
        log("cache exists")
        return
    model, tok = R.load_theta0(a.setting)
    arrays, meta = {}, {}
    for g in ("P", "old_test", "new_train", "new_test"):
        t0 = time.time()
        Z, H = R.forward(model, tok, prompts_of(S[g]), hidden=True)
        arrays["Z_" + g], arrays["H_" + g] = Z, H
        meta[g] = [t["id"] for t in S[g]]
        log(g, len(S[g]), f"{time.time() - t0:.0f}s")
    cap = R.MAX_TOK
    R.MAX_TOK = 3000                                   # a different batch composition, for V1's descriptive check
    _, arrays["H_P_alt"] = R.forward(model, tok, prompts_of(S["P"]), hidden=True)
    R.MAX_TOK = cap
    for g, items in R.gauge_targets(a.setting, S).items():
        _, H = R.forward(model, tok, [p for _, p in items], hidden=True)
        arrays["H_tg_" + g] = H
        meta["tg_" + g] = [i for i, _ in items]
    np.savez(d / "cache.npz", **arrays)
    (d / "cache_meta.json").write_text(json.dumps(meta))
    log("cache written", {k: v.shape for k, v in arrays.items()})


def load_cache(setting):
    d = rdir(setting)
    return np.load(d / "cache.npz"), json.loads((d / "cache_meta.json").read_text())


def scale_of(C) -> float:
    return float(np.median(np.linalg.norm(C["H_P"].astype(np.float64), axis=1)))


def target_vectors(C, meta):
    """{(group, id): activation}. A target that belongs to a cached task set uses that set's stored activation, so
    that the LP and the adapters are evaluated on the identical vector."""
    where = {}
    for g in ("old_test", "new_test"):
        for i, tid in enumerate(meta[g]):
            where[tid] = (g, i)
    out = {}
    for k in meta:
        if not k.startswith("tg_"):
            continue
        g = k[3:]
        for i, tid in enumerate(meta[k]):
            out[(g, tid)] = C["H_" + where[tid][0]][where[tid][1]] if tid in where else C["H_tg_" + g][i]
    return out


# ------------------------------------------------------------------ gauge LPs
_U = None


def _init(path):
    global _U
    H = np.load(path)["H_P"].astype(np.float64)
    _U = H / np.median(np.linalg.norm(H, axis=1))


def _solve(job):
    key, avec = job
    r = R.gauge_lp(_U, avec)
    phi = r.pop("phi", None)
    return key, r, phi


def cmd_gauge(a):
    from concurrent.futures import ProcessPoolExecutor
    if a.setting == "confirm":
        R.require_frozen()
    C, meta = load_cache(a.setting)
    c = scale_of(C)
    d = rdir(a.setting)
    pd = rdir(a.setting, "phi")
    resf = d / "gauge.jsonl"
    done = {json.loads(l)["key"] for l in resf.read_text().splitlines()} if resf.exists() else set()
    jobs = [(f"{g}|{tid}", v.astype(np.float64) / c) for (g, tid), v in target_vectors(C, meta).items()]
    jobs = [j for j in jobs if j[0] not in done]
    log(f"gauge: {len(jobs)} LPs to solve, {len(done)} done, workers {a.workers}")
    t0 = time.time()
    with ProcessPoolExecutor(a.workers, initializer=_init, initargs=(str(d / "cache.npz"),)) as ex:
        for n, (key, r, phi) in enumerate(ex.map(_solve, jobs)):
            if phi is not None:
                np.save(pd / (key.replace("|", "__") + ".npy"), phi)
            with resf.open("a") as f:
                f.write(json.dumps({"key": key, **r}) + "\n")
            if n % 10 == 0:
                log(f"  {n + 1}/{len(jobs)} {key} {r.get('primal')} {time.time() - t0:.0f}s")
    log("gauge done", f"{time.time() - t0:.0f}s")


def load_gauge(setting) -> dict:
    out = {}
    for l in (rdir(setting) / "gauge.jsonl").read_text().splitlines():
        r = json.loads(l)
        g, tid = r["key"].split("|", 1)
        out[(g, tid)] = r
    return out


# ------------------------------------------------------------------ head arms (V3)
class HeadData:
    def __init__(self, setting):
        import torch
        self.S = R.setting(setting)
        C, self.meta = load_cache(setting)
        self.c = scale_of(C)
        self.X = {g: torch.tensor(C["H_" + g].astype(np.float64) / self.c, device="cuda") for g in ("P", "old_test", "new_train", "new_test")}
        self.Z0 = {g: C["Z_" + g] for g in ("P", "old_test", "new_train", "new_test")}
        self.KM = {g: R.kmask(self.S[g]) for g in self.Z0}
        self.VM = {g: R.vmask(self.S[g]) for g in self.Z0}


def run_head(D: HeadData, arm, knob, eps_list, seed, out_dir: Path, lam=None):
    import torch
    t = lambda x, dt=None: torch.as_tensor(x, device="cuda", dtype=dt)
    if all((out_dir / (tag(arm, knob, e, seed, lam) + ".npz")).exists() for e in eps_list):
        return
    info, Qn, Pw = {}, None, None
    if arm == "null":
        Qn, k = R.head_null_basis(D.X["P"], knob)
        info["null_rank"], info["null_free"] = k, D.X["P"].shape[1] - k
    Xn, Xp = D.X["new_train"], D.X["P"]
    if arm == "oscw":
        Pw = R.head_whitener(D.X["P"], knob)
        Xn, Xp = Xn @ Pw, Xp @ Pw
        info["lambda"] = lam
    for eps in (eps_list if arm in OSC_LIKE else eps_list[:1]):
        dW = R.train_head(Xn, t(D.Z0["new_train"]), t(D.KM["new_train"]), t(D.VM["new_train"]), Xp,
                          t(D.Z0["P"]), t(D.KM["P"]), "osc" if arm == "oscw" else arm, lam if arm == "oscw" else knob,
                          eps, seed, HEAD["steps"], HEAD["lr"], Qn)
        if Pw is not None:
            dW = dW @ Pw                                 # logits shift (x P) G^T = x (G P)^T, P symmetric
        for e in ([eps] if arm in OSC_LIKE else eps_list):
            o1 = R.osc_t(D.X["P"] @ dW.T, t(D.KM["P"])).cpu().numpy()
            s, oP = R.head_shrink(dW, D.X["P"], t(D.KM["P"]), e)
            sh = {g: (D.X[g] @ dW.T).cpu().numpy() for g in ("new_test", "old_test")}
            np.savez(out_dir / (tag(arm, knob, e, seed, lam) + ".npz"), dW=dW.cpu().numpy(), s=s, oscP=oP, oscP1=o1,
                     Zs_test=D.Z0["new_test"] + s * sh["new_test"], Z1_test=D.Z0["new_test"] + sh["new_test"],
                     Zs_old=D.Z0["old_test"] + s * sh["old_test"], Z1_old=D.Z0["old_test"] + sh["old_test"],
                     info=json.dumps(info))


def cmd_head(a):
    D = HeadData(a.setting)
    out = rdir(a.setting, "head")
    if a.mode == "grid":
        runs = [(arm, k, [EPS1], 0, None) for arm in BASE_ARMS for k in grid_for("head", arm)]
        lam = dev_lambda("head")
        if lam is not None:
            runs += [("oscw", k, [EPS1], 0, lam) for k in grid_for("head", "oscw")]
    else:
        ch = R.frozen_choices()["head"]
        runs = [(arm, ch[arm], [EPS1, EPS2], s, ch["oscw_lambda"]) for arm in ARMS for s in HEAD["seeds"]]
    for arm, k, el, s, lam in runs:
        t0 = time.time()
        run_head(D, arm, k, el, s, out, lam)
        log("head", tag(arm, k, el[0], s, lam), f"{time.time() - t0:.1f}s")


# ------------------------------------------------------------------ deep arms (V5)
def cmd_deep(a):
    import torch
    from src import lm
    S = R.setting(a.setting)
    out = rdir(a.setting, "deep")
    if a.mode == "grid":
        runs = [(arm, k, [EPS1], 0, None) for arm in BASE_ARMS for k in grid_for("deep", arm)]
        lam = dev_lambda("deep")
        if lam is not None:
            runs += [("oscw", k, [EPS1], 0, lam) for k in grid_for("deep", "oscw")]
        if a.only:
            runs = [r for r in runs if r[0] in a.only.split(",")]
    else:
        ch = R.frozen_choices()["deep"]
        runs = []
        for s in DEEPC["seeds"]:
            for arm in ARMS:
                runs.append((arm, ch[arm], [EPS1] if (arm in OSC_LIKE or s > 0) else [EPS1, EPS2], s, ch["oscw_lambda"]))
        runs.append(("osc", ch["osc"], [EPS2], 0, None))
        runs.append(("oscw", ch["oscw"], [EPS2], 0, ch["oscw_lambda"]))
    final = a.mode == "final"
    todo = [r for r in runs if not all((out / (tag(r[0], r[1], e, r[3], r[4]) + ".npz")).exists() for e in r[2])]
    todo = [r for i, r in enumerate(todo) if r not in todo[:i]]
    log(f"deep {a.mode}: {len(todo)} runs to do of {len(runs)}")
    if not todo:
        return
    model, tok = R.load_theta0(a.setting)
    ids = {g: lm.encode(tok, prompts_of(S[g])) for g in ("P", "new_test", "old_test")}
    KM_P = R.kmask(S["P"])
    t = lambda x, dt=None: torch.as_tensor(x, device="cuda", dtype=dt)
    base, eigs = None, None
    for arm, knob, eps_list, seed, lam in todo:
        t0 = time.time()
        pm = R.make_lora(model, R.DEEP["r"], R.DEEP["alpha"], R.DEEP["targets"], seed)
        pm.eval()
        if base is None:
            bf = out / "base.npz"
            if bf.exists():
                base = dict(np.load(bf))
            else:
                base = {g: R.forward(pm, tok, None, ids=ids[g]) for g in ids}       # B = 0 at init: this is theta_0
                np.savez(bf, **base)
            C, _ = load_cache(a.setting)
            log("base under the LoRA wrapper vs cache: max |dz| =",
                {g: float(np.abs(base[g] - C["Z_" + g]).max()) for g in base})
        Z0P = t(base["P"], torch.float32)
        npj, wpj = None, None
        if arm in ("null", "oscw"):
            if eigs is None:
                ef = out / "null_eigs.pt"
                if ef.exists():
                    eigs = torch.load(ef)
                else:
                    eigs = R.null_eigs(pm, tok, prompts_of(S["P"]), log=log)
                    torch.save(eigs, ef)
            if arm == "null":
                npj = R.NullProj(pm, eigs, knob)
                log(f"  null-space tol {knob:g}: free dims min {min(npj.free)} median {int(np.median(npj.free))} max {max(npj.free)}")
            else:
                wpj = R.WhitenProj(pm, eigs, knob)
        torch.cuda.reset_peak_memory_stats()
        hist = R.train_deep(pm, tok, S["new_train"], ids["P"], Z0P, t(KM_P), "osc" if arm == "oscw" else arm,
                            lam if arm == "oscw" else knob, eps_list[0], seed, DEEPC["steps"],
                            DEEPC["lr"], R.DEEP["batch"], R.DEEP["pbatch"], R.DEEP["warmup"], log=log)
        t_train = time.time() - t0
        if npj is not None:
            npj.fold()
        if wpj is not None:
            wpj.fold()
        sc = R.Scaler(pm)
        o1 = None
        for eps in eps_list:
            t1 = time.time()
            s, o, o1, n_full = R.deep_shrink(pm, tok, sc, ids["P"], base["P"], KM_P, eps, o1=o1, log=log)
            arr = {"s": s, "oscP": o, "oscP1": o1, "Zs_test": R.forward(pm, tok, None, ids=ids["new_test"])}
            if final:
                arr["Zs_old"] = R.forward(pm, tok, None, ids=ids["old_test"])
            if eps == eps_list[0] and (not final or seed == 0):
                sc.set(1.0)
                arr["Z1_test"] = R.forward(pm, tok, None, ids=ids["new_test"])
                if final:
                    arr["Z1_old"] = R.forward(pm, tok, None, ids=ids["old_test"])
                sc.set(s)
            info = {"train_s": round(t_train, 1), "cert_eval_s": round(time.time() - t1, 1), "n_full_passes": n_full,
                    "steps": len(hist), "loss_first10": float(np.mean([h["task"] for h in hist[:10]])),
                    "loss_last10": float(np.mean([h["task"] for h in hist[-10:]])),
                    "pen_last10": float(np.mean([h.get("pen", 0.0) for h in hist[-10:]])),
                    "null_free_median": int(np.median(npj.free)) if npj is not None else None,
                    "peak_gb": round(torch.cuda.max_memory_allocated() / 1e9, 2)}
            np.savez(out / (tag(arm, knob, eps, seed, lam) + ".npz"), info=json.dumps(info), **arr)
            g = R.task_stats(base["new_test"], S["new_test"])["lnrank"].mean() - R.task_stats(arr["Zs_test"], S["new_test"])["lnrank"].mean()
            log("deep", tag(arm, knob, eps, seed, lam), f"s*={s:.4f} gain_after_shrink={g:.4f}", info)
        sc.set(1.0)
        torch.save(R.lora_state(pm), out / (tag(arm, knob, eps_list[0], seed, lam) + ".lora.pt"))
        model = pm.unload()
        del pm, sc
        torch.cuda.empty_cache()


# ------------------------------------------------------------------ dev selection (pre-registered rules)
def gains(setting, kind, arm, knob, eps, seed, base_ln, S, lam=None):
    f = rdir(setting, kind) / (tag(arm, knob, eps, seed, lam) + ".npz")
    d = np.load(f)
    out = {"s": float(d["s"]), "oscP1_max": float(d["oscP1"].max()), "oscP_max": float(d["oscP"].max()),
           "gain_shrunk": float(base_ln.mean() - R.task_stats(d["Zs_test"], S["new_test"])["lnrank"].mean())}
    if "Z1_test" in d:
        out["gain_unshrunk"] = float(base_ln.mean() - R.task_stats(d["Z1_test"], S["new_test"])["lnrank"].mean())
    return out


def cmd_select(a):
    S = R.setting("dev")
    C, meta = load_cache("dev")
    res = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "theta0_dev": json.loads((R.theta0_dir("dev") / "theta0.json").read_text())}
    for kind in ("head", "deep"):
        if kind == "deep" and not (rdir("dev", "deep") / "base.npz").exists():
            continue
        base_Z = C["Z_new_test"] if kind == "head" else np.load(rdir("dev", "deep") / "base.npz")["new_test"]
        base_ln = R.task_stats(base_Z, S["new_test"])["lnrank"]
        table, choice, need = {}, {}, {}
        for arm in ARMS:
            rows, grid = {}, grid_for(kind, arm)
            for k in grid:
                try:
                    rows[f"{k:g}"] = gains("dev", kind, arm, k, EPS1, 0, base_ln, S, choice.get("osc"))
                except FileNotFoundError:
                    pass
            table[arm] = rows
            if len(rows) == len(grid) and not (arm == "oscw" and "osc" in need):
                best = max(grid, key=lambda k: (rows[f"{k:g}"]["gain_shrunk"], -grid.index(k)))
                choice[arm] = best
                i = grid.index(best)
                if not _ext().get(kind, {}).get(arm):              # edge rule (A4): one extension per arm
                    if i == 0:
                        need[arm] = best / (2 if arm == "plain" else 10)
                    elif i == len(grid) - 1 and arm != "plain":
                        need[arm] = best * 10
        if "osc" in choice:
            choice["oscw_lambda"] = choice["osc"]
        res[kind] = {"base_MLR": float(base_ln.mean()), "grid": table, "choice": choice, "edge_extension_needed": need}
        if "1" in table.get("plain", {}):
            gate = 0.05 if kind == "head" else 0.10
            res[kind]["trainability_gain"] = table["plain"]["1"].get("gain_unshrunk")
            res[kind]["trainability_pass"] = bool(table["plain"]["1"].get("gain_unshrunk", -1) >= gate)
    if (rdir("dev") / "gauge.jsonl").exists():
        G = load_gauge("dev")
        by = {}
        for (g, tid), r in G.items():
            if r.get("status") == 0:
                by.setdefault(g, []).append(EPS1 * r["primal"])
        med = {g: float(np.median(v)) for g, v in by.items()}
        far = by.get("far_newfam", []) + by.get("far_word8", [])
        tn, tf = 1.5 * med["near"], float(np.median(far)) / 1.5
        res["V0"] = {"n": {g: len(v) for g, v in by.items()}, "median_eps_gamma": med,
                     "q25_q75": {g: [float(np.quantile(v, 0.25)), float(np.quantile(v, 0.75))] for g, v in by.items()},
                     "median_far_pooled": float(np.median(far)), "ratio_far_near": float(np.median(far) / med["near"]),
                     "tau_near": tn, "tau_far": tf, "threshold_prediction_formed": bool(tf > tn),
                     "median_phi_norm": {g: float(np.median([r["phi_norm"] for (gg, _), r in G.items() if gg == g and r.get("status") == 0])) for g in by},
                     "lp_failures": sum(1 for r in G.values() if r.get("status") != 0)}
    (rdir("dev") / "select.json").write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))


def cmd_extend(a):
    """applies the edge rule (A4): adds the pending extension points to runs7v/dev/grid_ext.json."""
    sel = json.loads((rdir("dev") / "select.json").read_text())
    ext = _ext()
    for kind in ("head", "deep"):
        for arm, v in sel.get(kind, {}).get("edge_extension_needed", {}).items():
            ext.setdefault(kind, {}).setdefault(arm, []).append(v)
    (R.RUNS / "dev" / "grid_ext.json").write_text(json.dumps(ext, indent=1))
    print(json.dumps(ext))


def cmd_freeze2(a):
    sel = json.loads((rdir("dev") / "select.json").read_text())
    for kind in ("head", "deep"):
        if sel[kind]["edge_extension_needed"] or any(arm not in sel[kind]["choice"] for arm in ARMS):
            sys.exit(f"{kind}: selection incomplete (pending edge extension or missing arm); not frozen")
    cs = json.loads((rdir("dev") / "certset_select.json").read_text())
    if cs["choice"]["certw_delta"] != sel["head"]["choice"]["oscw"]:
        sys.exit("certset selection was made with a different OSC-W delta; rerun tools.v7_certset on dev")
    choices = {"head": sel["head"]["choice"], "deep": sel["deep"]["choice"], "certset": cs["choice"],
               "V2": {k: sel["V0"][k] for k in ("tau_near", "tau_far", "threshold_prediction_formed")}}
    files = R.FROZEN_CODE + ["research/prereg/PHASE7_VALIDATION_PREREG.md"]
    fz = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "choices": choices, "sha256": {f: R.sha256_file(R.LAB / f) for f in files}}
    if R.FREEZE2.exists():
        sys.exit("V7_FREEZE2.json already exists; it is never rewritten")
    R.FREEZE2.write_text(json.dumps(fz, indent=1))
    print(json.dumps(fz, indent=1))


# ------------------------------------------------------------------ report (confirm)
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
    if G and setting == "confirm":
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
    ap.add_argument("cmd", choices=["theta0", "cache", "gauge", "head", "deep", "select", "extend", "freeze2", "report"])
    ap.add_argument("--setting", default="dev", choices=["dev", "confirm"])
    ap.add_argument("--mode", default="grid", choices=["grid", "final"])
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--only", default=None)
    a = ap.parse_args(argv)
    if a.setting == "confirm" and a.mode == "grid" and a.cmd in ("head", "deep"):
        sys.exit("the confirm setting runs the frozen choices only (--mode final)")
    globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    main()
