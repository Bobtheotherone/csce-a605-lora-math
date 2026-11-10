"""Phase 7, session R2: EXPLORATORY deep-LoRA run on the DEV setting only (not pre-registered; decides no verdict).
Question for the user's next decision: can an inner-layer LoRA learn the new family while every protected prompt keeps
the log-odds of its certified set within eps (certified-set floor, R2)?  Head adapters could (dev: gain 0.99 nats).

Arms (LoRA r=8 on q_proj/v_proj, 150 steps, lr 3e-4, 8 new tasks + 8 protected prompts per step, seed 0, as in V5):
  cert   : ell_V + lam * mean_j (relu(-L_j - eps/2)/eps)^2,  L_j = change of the certified log-odds at protected prompt j
  certw  : the same with the LoRA inputs multiplied by (C/cbar + delta I)^(-1/2)   (the projection of arm OSC-W)
  plain  : the dev-grid PLAIN adapter (full steps), re-scaled to the certified-set floor   (control)
Each adapter is scaled by s (all LoRA B matrices) to the largest s found with min_j L_j >= -eps on ALL protected prompts.
Run from lab/:  python research/r2_certset_deep_dev.py  -> research/r2_certset_deep_dev.json"""
import json, os, random, sys, time
import numpy as np
import torch

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from src import lm, ret7 as R
from tools import v7
from tools.v7_certset import L_change

EPS, LAM, DELTA, STEPS, LR = 0.05, 1.0, 1e-3, 150, 3e-4
T0 = time.time()
S = R.setting("dev")
model, tok = R.load_theta0("dev")
ids = {g: lm.encode(tok, v7.prompts_of(S[g])) for g in ("P", "new_test", "old_test", "new_train")}
base = dict(np.load(v7.rdir("dev", "deep") / "base.npz"))
KM = {g: R.kmask(S[g]) for g in ("P", "new_test", "old_test", "new_train")}
VM = {g: R.vmask(S[g]) for g in ("P", "new_test", "old_test", "new_train")}
t = lambda x, dt=None: torch.as_tensor(x, device="cuda", dtype=dt)
st0, so0 = R.task_stats(base["new_test"], S["new_test"]), R.task_stats(base["old_test"], S["old_test"])
out = {"note": "exploratory, dev setting, seed 0", "eps": EPS, "lam": LAM, "delta": DELTA, "arms": {}}


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def lodds(z, KMt, VMt):
    zz = z.masked_fill(~KMt, float("-inf"))
    return torch.logsumexp(zz.masked_fill(~VMt, float("-inf")), 1) - torch.logsumexp(zz.masked_fill(VMt, float("-inf")), 1)


def train_cert(pm, seed=0):
    rng = random.Random(7919 * seed + 13)
    KMn, VMn, KMp, VMp, Z0P = t(KM["new_train"]), t(VM["new_train"]), t(KM["P"]), t(VM["P"]), t(base["P"], torch.float32)
    params = [p for p in pm.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=LR, weight_decay=0.0)
    pm.train()
    hist = []
    for step in range(STEPS):
        for gp in opt.param_groups:
            gp["lr"] = R._lr_at(step, STEPS, LR, 10)
        rows = rng.sample(range(len(ids["new_train"])), 8)
        loss = R.validset_loss(R._grad_logits(pm, tok, ids["new_train"], rows), KMn[rows], VMn[rows])
        task = float(loss)
        loss.backward()
        pr = rng.sample(range(len(ids["P"])), 8)
        zp = R._grad_logits(pm, tok, ids["P"], pr)
        Lj = lodds(zp, KMp[pr], VMp[pr]) - lodds(Z0P[pr], KMp[pr], VMp[pr])
        pen = (torch.relu(-Lj - 0.5 * EPS) / EPS).pow(2).mean()
        (LAM * pen).backward()
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append((task, float(pen)))
        if step % 50 == 0 or step == STEPS - 1:
            log(f"   step {step} task {task:.3f} pen {float(pen):.4f}")
    pm.eval()
    return hist


def cert_shrink(pm, sc):
    Lfull = lambda: L_change(base["P"], R.forward(pm, tok, None, ids=ids["P"]) - base["P"], KM["P"], VM["P"])
    sc.set(1.0)
    ZP1 = R.forward(pm, tok, None, ids=ids["P"])
    L1 = L_change(base["P"], ZP1 - base["P"], KM["P"], VM["P"])
    o1 = R.osc(ZP1 - base["P"], KM["P"])
    if L1.min() >= -EPS:
        return 1.0, L1, L1, o1
    idx = np.argsort(L1)[:128]
    sub = [ids["P"][i] for i in idx]
    sc.set(0.0)
    Z0s = R.forward(pm, tok, None, ids=sub)
    lo, hi = -4.0, 0.0
    for _ in range(10):
        mid = 0.5 * (lo + hi)
        sc.set(10 ** mid)
        ok = L_change(Z0s, R.forward(pm, tok, None, ids=sub) - Z0s, KM["P"][idx], VM["P"][idx]).min() >= -EPS
        lo, hi = (mid, hi) if ok else (lo, mid)
    s = 10 ** lo
    while True:
        sc.set(s)
        L = Lfull()
        if L.min() >= -EPS or s < 1e-6:
            break
        s *= 0.9
    return s, L, L1, o1


def evaluate(pm, name, hist=None):
    sc = R.Scaler(pm)
    s, L, L1, o1 = cert_shrink(pm, sc)
    sc.set(s)
    Zt, Zo = R.forward(pm, tok, None, ids=ids["new_test"]), R.forward(pm, tok, None, ids=ids["old_test"])
    sc.set(1.0)
    Zt1 = R.forward(pm, tok, None, ids=ids["new_test"])
    so = R.task_stats(Zo, S["old_test"])
    Lold = L_change(base["old_test"], Zo - base["old_test"], KM["old_test"], VM["old_test"])
    r = {"s_certset": float(s), "minL_P_at_s": float(L.min()), "minL_P_unshrunk": float(L1.min()), "share_P_below_unshrunk": float((L1 < -EPS).mean()),
         "osc_max_P_unshrunk": float(o1.max()), "osc_median_P_unshrunk": float(np.median(o1)),
         "gain_certset_floor": float(st0["lnrank"].mean() - R.task_stats(Zt, S["new_test"])["lnrank"].mean()),
         "gain_unshrunk": float(st0["lnrank"].mean() - R.task_stats(Zt1, S["new_test"])["lnrank"].mean()),
         "old_heldout_dMLR": float(so["lnrank"].mean() - so0["lnrank"].mean()),
         "old_heldout_rho_ret": {f"B{B}": R.rho_ret(so0["Q"], so["Q"], B) for B in (1, 8, 64)},
         "old_heldout_share_L_below_minus_eps": float((Lold < -EPS).mean()), "old_heldout_min_L": float(Lold.min())}
    if hist:
        r.update(task_first10=float(np.mean([h[0] for h in hist[:10]])), task_last10=float(np.mean([h[0] for h in hist[-10:]])),
                 pen_last10=float(np.mean([h[1] for h in hist[-10:]])))
    out["arms"][name] = r
    log(name, json.dumps(r))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r2_certset_deep_dev.json"), "w"), indent=1)


eigs = torch.load(v7.rdir("dev", "deep") / "null_eigs.pt") if (v7.rdir("dev", "deep") / "null_eigs.pt").exists() else None
for name in ("certw", "cert", "plain"):
    pm = R.make_lora(model, R.DEEP["r"], R.DEEP["alpha"], R.DEEP["targets"], 0)
    pm.eval()
    if name == "plain":
        f = v7.rdir("dev", "deep") / (v7.tag("plain", 1.0, 0.05, 0) + ".lora.pt")
        if not f.exists():
            log("no dev PLAIN adapter yet; control skipped")
            model = pm.unload()
            continue
        pm.load_state_dict(torch.load(f), strict=False)
        evaluate(pm, name)
    else:
        wp = None
        if name == "certw":
            if eigs is None:
                eigs = R.null_eigs(pm, tok, v7.prompts_of(S["P"]), log=log)
            wp = R.WhitenProj(pm, eigs, DELTA)
        h = train_cert(pm)
        if wp is not None:
            wp.fold()
        evaluate(pm, name, h)
    model = pm.unload()
    del pm
    torch.cuda.empty_cache()
out["seconds"] = round(time.time() - T0, 1)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r2_certset_deep_dev.json"), "w"), indent=1)
log("done", out["seconds"])
