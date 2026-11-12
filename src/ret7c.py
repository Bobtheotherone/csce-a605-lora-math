"""Phase 7, analysis V7: refinement of a family that is already in the retention set (second consolidation).
Pre-registration: research/prereg/PHASE7_V7_PREREG.md.  Uses src/ret7.py for the model, forward passes and settings;
the confirmation setting stays locked by ret7.require_frozen().

theta_1 = theta_0 + a round-1 null-space LoRA (paper T11.7) trained on half of the new-train clusters (G_a), merged.
Round 2: a fresh LoRA on theta_1, trained on the other half (G_b), with the retention set P2 = P + P_G (P_G from G_a).
Floor: every prompt of P2 and of the calibration set CAL keeps the log-odds of its certified set within -eps."""
from __future__ import annotations

import random
import time

import numpy as np
import torch

from src import lm, ret7 as R
from src.prompts import repair_prompt

EPS = 0.05
PG_MAX = 512
ARMS = ["plain", "kl", "klp", "null", "projagg", "cert", "proj", "projcert"]
CERT_ARMS = ["cert", "proj", "projcert"]
GRID = {"kl": [1.0, 10.0, 100.0], "cert": [0.1, 1.0, 10.0]}
NULL_TOL = 1e-4
CFG = dict(steps=150, lr=3e-4, n_active=128, mine_first=5, mine_every=50, refresh_every=25, hard_pool=64, fam_batch=2,
           seeds=[0, 1, 2])                    # scan / refresh schedule: amendment V7-A1 (cost)


def on_ac() -> bool:
    """power rule of the charter: no GPU run starts on battery. True if the laptop is on AC power."""
    import subprocess
    try:
        r = subprocess.run(["powershell", "-NoProfile", "-Command",
                            "(Get-CimInstance -Namespace root\\wmi -ClassName BatteryStatus).PowerOnline"],
                           capture_output=True, text=True, timeout=30)
        return "True" in r.stdout
    except Exception:
        return False


def _half(salt, cluster) -> int:
    return int(R.hk(salt, cluster), 16) % 2


def setting2(name: str) -> dict:
    S = R.setting(name)
    Ga = [t for t in S["new_train"] if _half("V7round", t["cluster"]) == 0]
    Gb = [t for t in S["new_train"] if _half("V7round", t["cluster"]) == 1]
    PG = sorted(Ga, key=lambda t: R.hk("V7PG", t["id"]))[:PG_MAX]
    S.update(Ga=Ga, Gb=Gb, PG=PG, P2=S["P"] + PG,
             cal=[t for t in S["old_test"] if _half("V7cal", t["cluster"]) == 0],
             rep=[t for t in S["old_test"] if _half("V7cal", t["cluster"]) == 1])
    return S


def prompts_of(ts):
    return [repair_prompt(t)[0] for t in ts]


# ------------------------------------------------------------------ certified log-odds
def lse(z, mask):
    zz = np.where(mask, z, -np.inf)
    m = zz.max(1, keepdims=True)
    return (m + np.log(np.exp(zz - m).sum(1, keepdims=True)))[:, 0]


def L_change(Z_base, D, KM, VM):
    """change of the log-odds of the certified set at each prompt under the logit shift D (numpy, float64)."""
    V, Vc = VM & KM, (~VM) & KM
    return (lse(Z_base + D, V) - lse(Z_base + D, Vc)) - (lse(Z_base, V) - lse(Z_base, Vc))


def lodds_t(z, KM, VM):
    zz = z.masked_fill(~KM, float("-inf"))
    return torch.logsumexp(zz.masked_fill(~VM, float("-inf")), 1) - torch.logsumexp(zz.masked_fill(VM, float("-inf")), 1)


def cert_penalty(L, eps):
    """mean_j (relu(-L_j - eps/2) / eps)^2 : pushes the fall of the certified log-odds below half the tolerance."""
    return (torch.relu(-L - 0.5 * eps) / eps).pow(2).mean()


# ------------------------------------------------------------------ projections of an update (paper T13.2 / T13.3)
def flat(params):
    return torch.cat([p.detach().reshape(-1) for p in params])


@torch.no_grad()
def add_flat_(params, u):
    i = 0
    for p in params:
        n = p.numel()
        p.add_(u[i:i + n].view_as(p))
        i += n


def _gram(G):
    M = (G @ G.T).double()
    return M + 1e-8 * (torch.trace(M) / M.shape[0]) * torch.eye(M.shape[0], dtype=M.dtype, device=M.device)


def project_span(delta, G):
    """the paper's projected step: delta minus its component in span{rows of G}  (P = I - G^T (G G^T)^-1 G)."""
    y = torch.linalg.solve(_gram(G), (G @ delta).double())
    return delta - G.T @ y.to(delta.dtype)


def project_cone(delta, G):
    """one-sided form: the nearest u to delta with G u >= 0.  u = delta + G^T y, y = argmin_{y>=0} 1/2 y^T M y + y^T c,
    M = G G^T, c = G delta (KKT: M y + c >= 0, y >= 0, y.(M y + c) = 0). Returns (u, number of active constraints)."""
    c = (G @ delta).double()
    if bool((c >= 0).all()):
        return delta, 0
    from scipy.optimize import nnls
    Rc = torch.linalg.cholesky(_gram(G), upper=True)                         # M = Rc^T Rc
    b = -torch.linalg.solve_triangular(Rc.T, c[:, None], upper=False)[:, 0]    # 1/2 |Rc y - b|^2 = the objective + const
    try:
        y, _ = nnls(Rc.cpu().numpy(), b.cpu().numpy(), maxiter=30 * Rc.shape[0])
    except RuntimeError:                                                     # no convergence: fall back to the span
        return project_span(delta, G[c < 0]), int((c < 0).sum())
    y = torch.as_tensor(y, device=delta.device, dtype=delta.dtype)
    return delta + G.T @ y, int((y > 0).sum())


def active_grads(pm, tok, ids, rows, KM, VM, params):
    """exact gradients of the certified log-odds Lambda_j at the current parameters, one backward pass per prompt."""
    G = torch.empty((len(rows), sum(p.numel() for p in params)), device="cuda", dtype=torch.float32)
    for i, j in enumerate(rows):
        lam = lodds_t(R._grad_logits(pm, tok, ids, [j]), KM[[j]], VM[[j]])[0]
        gs = torch.autograd.grad(lam, params, allow_unused=True)
        G[i] = torch.cat([(g if g is not None else torch.zeros_like(p)).reshape(-1) for g, p in zip(gs, params)])
    return G


# ------------------------------------------------------------------ round-2 training
def train2(pm, tok, new_tasks, P_ids, P_tasks, Z0_np, n_old, arm, knob, eps, seed, cfg=CFG, log=print):
    """trains the round-2 LoRA in place. P_ids / P_tasks: the retention set P2 (its first n_old prompts are the
    old-family part). Z0_np: reference logits of P2 under theta_1 (same wrapper, B = 0). Returns (hist, stats)."""
    rng = random.Random(7919 * seed + 13)
    ids = lm.encode(tok, prompts_of(new_tasks))
    KM, VM = R._t(R.kmask(new_tasks)), R._t(R.vmask(new_tasks))
    KMp_np, VMp_np = R.kmask(P_tasks), R.vmask(P_tasks)
    KMp, VMp = R._t(KMp_np), R._t(VMp_np)
    Z0P = R._t(Z0_np, torch.float32)
    L_ref = lodds_t(Z0P, KMp, VMp)
    params = [p for p in pm.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=cfg["lr"], weight_decay=0.0)
    steps, batch, pbatch = cfg["steps"], R.DEEP["batch"], R.DEEP["pbatch"]
    use_pen, use_proj = arm in ("cert", "projcert"), arm in ("proj", "projcert")
    fams = None
    if arm == "projagg":
        fam_of = [t["family"] for t in P_tasks]
        fams = {f: [i for i, x in enumerate(fam_of) if x == f] for f in sorted(set(fam_of))}
    hard, act, G = None, None, None
    stats = {"scans": 0, "refreshes": 0, "proj_steps": 0, "active_sum": 0, "scan_minL": [], "scan_share_below": [],
             "overhead_s": 0.0}
    pm.train()
    hist, t0 = [], time.time()
    for step in range(steps):
        for gp in opt.param_groups:
            gp["lr"] = R._lr_at(step, steps, cfg["lr"], R.DEEP["warmup"])
        k = step - cfg["mine_first"]
        if (use_pen or use_proj) and k >= 0 and k % cfg["mine_every"] == 0:          # scan of the whole retention set
            t1 = time.time()
            Ln = L_change(Z0_np, R.forward(pm, tok, None, ids=P_ids) - Z0_np, KMp_np, VMp_np)
            order = np.argsort(Ln)
            hard, act, G = [int(i) for i in order[:cfg["hard_pool"]]], [int(i) for i in order[:cfg["n_active"]]], None
            stats["scans"] += 1
            stats["scan_minL"].append(round(float(Ln.min()), 4))
            stats["scan_share_below"].append(round(float((Ln < -eps).mean()), 4))
            stats["overhead_s"] += time.time() - t1
        if use_proj and act is not None and (G is None or k % cfg["refresh_every"] == 0):
            t1 = time.time()
            G = active_grads(pm, tok, P_ids, act, KMp, VMp, params)
            stats["refreshes"] += 1
            stats["overhead_s"] += time.time() - t1
        rows = rng.sample(range(len(ids)), batch)
        loss = R.validset_loss(R._grad_logits(pm, tok, ids, rows), KM[rows], VM[rows])
        rec = {"step": step, "task": round(float(loss), 4)}
        loss.backward()
        if arm in ("kl", "klp") or use_pen:
            if use_pen and hard is not None:
                pr = rng.sample(hard, pbatch // 2) + rng.sample(range(len(P_ids)), pbatch - pbatch // 2)
            else:
                pr = rng.sample(range(n_old if arm == "klp" else len(P_ids)), pbatch)
            zp = R._grad_logits(pm, tok, P_ids, pr)
            if use_pen:
                pen = cert_penalty(lodds_t(zp, KMp[pr], VMp[pr]) - L_ref[pr], eps)
            else:
                pen = R.kl_anchor(Z0P[pr], zp, KMp[pr])
            (knob * pen).backward()
            rec["pen"] = round(float(pen), 6)
        Gagg = None
        if fams is not None:                                  # the paper's section 13 as written: one loss per family
            gs = []
            for f, idx in fams.items():
                pr = rng.sample(idx, min(cfg["fam_batch"], len(idx)))
                lf = R.validset_loss(R._grad_logits(pm, tok, P_ids, pr), KMp[pr], VMp[pr])
                g = torch.autograd.grad(lf, params, allow_unused=True)
                gs.append(torch.cat([(x if x is not None else torch.zeros_like(p)).reshape(-1) for x, p in zip(g, params)]))
            Gagg = torch.stack(gs)
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        if (use_proj and G is not None) or Gagg is not None:
            old = flat(params)
            opt.step()
            with torch.no_grad():
                delta = flat(params) - old
                if Gagg is not None:
                    u, na = project_span(delta, Gagg), Gagg.shape[0]
                else:
                    u, na = project_cone(delta, G)
                add_flat_(params, u - delta)
            stats["proj_steps"] += 1
            stats["active_sum"] += na
            rec["act"] = na
        else:
            opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append(rec)
        if step % 50 == 0 or step == steps - 1:
            log(f"    step {step} {rec} {time.time() - t0:.0f}s")
    pm.eval()
    stats["overhead_s"] = round(stats["overhead_s"], 1)
    return hist, stats


# ------------------------------------------------------------------ the floor (pre-registration section 5)
def cert_floor(pm, tok, sc, ids, Z0, KM, VM, sel, eps=EPS, log=print, L1=None):
    """largest scale s found with L_j(s) >= -eps for every prompt j with sel[j]. ids / Z0 / KM / VM: the prompts of
    P2 followed by CAL; Z0 = their logits at s = 0 with the same batches. The run's Scaler sc is left at s.
    Returns (s, L over all prompts at s, L at s = 1, number of full passes)."""
    def full(s):
        sc.set(s)
        return L_change(Z0, R.forward(pm, tok, None, ids=ids) - Z0, KM, VM)
    n = 0
    if L1 is None:
        L1, n = full(1.0), 1
    if L1[sel].min() >= -eps:
        sc.set(1.0)
        return 1.0, L1, L1, n
    idx = np.where(sel)[0][np.argsort(L1[sel])[:192]]
    sub = [ids[i] for i in idx]
    sc.set(0.0)
    Zs0 = R.forward(pm, tok, None, ids=sub)               # the screen set is batched differently: its own base
    lo, hi = -3.0, 0.0
    for _ in range(10):
        mid = 0.5 * (lo + hi)
        sc.set(10.0 ** mid)
        ok = L_change(Zs0, R.forward(pm, tok, None, ids=sub) - Zs0, KM[idx], VM[idx]).min() >= -eps
        lo, hi = (mid, hi) if ok else (lo, mid)
    s = 10.0 ** lo
    while True:
        L = full(s)
        n += 1
        if L[sel].min() >= -eps:
            break
        s *= 0.9
        if s < 1e-3:
            s, L = 0.0, np.zeros_like(L1)
            sc.set(0.0)
            break
    log(f"    floor: min L(s=1) {L1[sel].min():.4f} -> s = {s:.5f}, min L {L[sel].min():.5f}, full passes {n}")
    return s, L, L1, n


def hoeffding_half(n, k=4, alpha=0.05, width=2.0) -> float:
    """half-width of the paper's T10.1 bound for one of k one-sided bounds on a mean of n values in a range of `width`."""
    return float(width * np.sqrt(np.log(k / alpha) / (2 * n)))


def success(Q, B):
    """exact success probability of an i.i.d. sampler with budget B at each task."""
    return 1.0 - (1.0 - Q) ** B
