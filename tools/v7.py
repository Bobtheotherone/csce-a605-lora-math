"""Phase 7 validation driver. Pre-registration: research/prereg/PHASE7_VALIDATION_PREREG.md.  Run from lab/:
  python -m tools.v7 theta0  --setting dev|confirm      stage-0 adapter (theta_0) and sanity gate S0
  python -m tools.v7 cache   --setting ..               theta_0 logits and final hidden states of every set
  python -m tools.v7 gauge   --setting .. [--workers 8] gauge LPs of V0 (dev) / V2 (confirm); resumable
  python -m tools.v7 head    --setting .. --mode grid|final     head arms (V3)
  python -m tools.v7 deep    --setting .. --mode grid|final     deep LoRA arms (V5); resumable per run
  python -m tools.v7 select                             dev: knob selection and thresholds by the pre-registered rules
  python -m tools.v7 freeze2                            stage-2 freeze (hashes of the pre-registration and the code)
Statistics: tools/v7_report.py (reads the stored arrays only). Every confirm command goes through
src.ret7.require_frozen()."""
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
        if not R.on_ac():
            log("on battery: stopping before the next run (resumable)")
            sys.exit(2)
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


def cmd_reshrink(a):
    """amendment A8: repeats the shrink of every stored dev deep adapter with the log-scale bisection (no retraining).
    The previous result files move to runs7v/dev/deep/superseded/pre_A8/."""
    import torch
    from src import lm
    if a.setting != "dev":
        sys.exit("reshrink is a dev-only step")
    S = R.setting("dev")
    out = rdir("dev", "deep")
    old = out / "superseded" / "pre_A8"
    old.mkdir(parents=True, exist_ok=True)
    todo = [f for f in sorted(out.glob("*.lora.pt")) if not (old / f.name.replace(".lora.pt", ".npz")).exists()]
    log(f"reshrink: {len(todo)} adapters")
    if not todo:
        return
    model, tok = R.load_theta0("dev")
    ids = {g: lm.encode(tok, prompts_of(S[g])) for g in ("P", "new_test")}
    KM_P, base = R.kmask(S["P"]), dict(np.load(out / "base.npz"))
    base_ln = R.task_stats(base["new_test"], S["new_test"])["lnrank"].mean()
    for f in todo:
        stem = f.name.replace(".lora.pt", "")
        d = dict(np.load(out / (stem + ".npz")))
        pm = R.make_lora(model, R.DEEP["r"], R.DEEP["alpha"], R.DEEP["targets"], 0)
        pm.load_state_dict(torch.load(f), strict=False)
        pm.eval()
        sc = R.Scaler(pm)
        s, o, o1, n_full = R.deep_shrink(pm, tok, sc, ids["P"], base["P"], KM_P, EPS1, log=log)
        Zs = R.forward(pm, tok, None, ids=ids["new_test"])
        info = dict(json.loads(str(d["info"])), reshrunk="A8", s_before_A8=float(d["s"]))
        new = dict(d, s=s, oscP=o, oscP1=o1, Zs_test=Zs, info=json.dumps(info))
        (out / (stem + ".npz")).replace(old / (stem + ".npz"))
        np.savez(out / (stem + ".npz"), **new)
        log("reshrink", stem, f"s {float(d['s']):.5f} -> {s:.5f}  gain {base_ln - R.task_stats(Zs, S['new_test'])['lnrank'].mean():.4f}")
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
    s7 = json.loads((rdir("dev") / "v7c_select.json").read_text())          # analysis V7 (its own pre-registration)
    if s7["edge_extension_needed"] or "test_arm" not in s7 or not s7.get("trainability_pass"):
        sys.exit("V7: dev selection incomplete (pending edge extension, no test arm, or trainability gate failed); not frozen")
    knobs = {"plain": 0.0, "null": 1e-4, "projagg": 0.0, "proj": 0.0, "kl": s7["choice"]["kl"], "klp": s7["choice"]["kl"],
             "cert": s7["choice"]["cert"], "projcert": s7["choice"]["cert"]}
    if "mean_floor_arm" not in s7:
        sys.exit("V7: the frontier curves of amendment V7-A2 are incomplete (no mean-floor arm); not frozen")
    choices["v7"] = {"test_arm": s7["test_arm"], "mean_floor_arm": s7["mean_floor_arm"], "knobs": knobs,
                     "arms": ["plain", "kl", "null", "projagg", "klp", "cert", "proj", "projcert"]}
    files = R.FROZEN_CODE + ["research/prereg/PHASE7_VALIDATION_PREREG.md", "research/prereg/PHASE7_V7_PREREG.md"]
    fz = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "choices": choices, "sha256": {f: R.sha256_file(R.LAB / f) for f in files}}
    if R.FREEZE2.exists():
        sys.exit("V7_FREEZE2.json already exists; it is never rewritten")
    R.FREEZE2.write_text(json.dumps(fz, indent=1))
    print(json.dumps(fz, indent=1))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["theta0", "cache", "gauge", "head", "deep", "select", "extend", "freeze2", "reshrink"])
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
