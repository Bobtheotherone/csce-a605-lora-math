"""Phase 7, session R2: EXPLORATORY illustration on the DEV setting only (no confirmation datum; nothing here decides a
verdict). CPU only. Question: on real activations, how much more plasticity does "protect only the certified set"
leave than "protect every event"?

Uses the dev cache (theta_0 of the dev setting; protected set = 1,536 fold-A prompts of REL3/FUN4/ENDO24; new family
GRAPH5) and the dev head adapters of the selected knobs (seed 0).
  (1) Each head adapter is rescaled to the largest scale s (on a log grid) at which every protected prompt keeps the
      log-odds of ITS certified set within eps (certified-set floor), and to the every-event floor for comparison.
  (2) A head adapter trained with the certified-set penalty (raw and in the whitened coordinates of OSC-W).
  (3) The one-sided gauge of R2-C5 for 12 new-family targets (W = the target's certified letters) against eps*gamma.
Run from lab/:  python research/r2_certset_dev.py  -> research/r2_certset_dev.json"""
import json, os, sys, time
import numpy as np
import torch
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from src import ret7 as R
from tools import v7

T0 = time.time()
EPS = 0.05
torch.set_num_threads(4)
S = R.setting("dev")
C, meta = v7.load_cache("dev")
c = v7.scale_of(C)
X = {g: C["H_" + g].astype(np.float64) / c for g in ("P", "new_train", "new_test")}
Z0 = {g: C["Z_" + g] for g in ("P", "new_train", "new_test")}
KM = {g: R.kmask(S[g]) for g in Z0}
VM = {g: R.vmask(S[g]) for g in Z0}
base_ln = R.task_stats(Z0["new_test"], S["new_test"])["lnrank"]
out = {"note": "exploratory, dev setting only", "eps": EPS}


def lse(z, mask):
    zz = np.where(mask, z, -np.inf)
    m = zz.max(1, keepdims=True)
    return (m + np.log(np.exp(zz - m).sum(1, keepdims=True)))[:, 0]


def L_change(Z_base, D, KMg, VMg):
    """change of the log-odds of the certified set at each prompt under the logit shift D."""
    V, Vc = VMg & KMg, (~VMg) & KMg
    return (lse(Z_base + D, V) - lse(Z_base + D, Vc)) - (lse(Z_base, V) - lse(Z_base, Vc))


def gain_at(dW, s):
    return float(base_ln.mean() - R.task_stats(Z0["new_test"] + s * X["new_test"] @ dW.T, S["new_test"])["lnrank"].mean())


def cert_scale(dW):
    """largest s on a log grid (1e-4 .. 1, 80 points) such that min_j L_j(s' D_j) >= -eps for every grid s' <= s."""
    DP = X["P"] @ dW.T
    best = 0.0
    for s in np.logspace(-4, 0, 80):
        if L_change(Z0["P"], s * DP, KM["P"], VM["P"]).min() >= -EPS:
            best = float(s)
        else:
            break
    return best


# ---- (1) existing dev head adapters at the two floors
ch = json.load(open(R.RUNS / "dev" / "select.json"))["head"]["choice"]
rows = {}
for arm in v7.ARMS:
    f = v7.rdir("dev", "head") / (v7.tag(arm, ch[arm], EPS, 0, ch.get("oscw_lambda")) + ".npz")
    d = np.load(f)
    dW = d["dW"]
    sc = cert_scale(dW)
    rows[arm] = {"every_event_s": float(d["s"]), "every_event_gain": gain_at(dW, float(d["s"])), "certset_s": sc,
                 "certset_gain": gain_at(dW, sc), "unshrunk_gain": gain_at(dW, 1.0)}
out["arms_at_two_floors"] = rows

# ---- (2) head adapters trained with the certified-set penalty
dev = "cpu"
tt = lambda a, dt=torch.float64: torch.as_tensor(a, dtype=dt, device=dev)
Xn, Xp = tt(X["new_train"]), tt(X["P"])
Zn, Zp = tt(Z0["new_train"]), tt(Z0["P"])
KMn, VMn, KMp, VMp = (tt(KM["new_train"], torch.bool), tt(VM["new_train"], torch.bool), tt(KM["P"], torch.bool), tt(VM["P"], torch.bool))


def lodds(z, KMt, VMt):
    zz = z.masked_fill(~KMt, float("-inf"))
    return torch.logsumexp(zz.masked_fill(~VMt, float("-inf")), 1) - torch.logsumexp(zz.masked_fill(VMt, float("-inf")), 1)


def train_cert(lam, Pw=None, steps=1000, lr=1e-2, batch=256, seed=0):
    g = torch.Generator().manual_seed(1000 + seed)
    A, B = (Xn @ Pw, Xp @ Pw) if Pw is not None else (Xn, Xp)
    G = torch.zeros((R.N_LET, A.shape[1]), dtype=torch.float64, requires_grad=True)
    opt = torch.optim.Adam([G], lr=lr)
    for step in range(steps):
        for gp in opt.param_groups:
            gp["lr"] = R._lr_at(step, steps, lr)
        i = torch.randint(0, A.shape[0], (batch,), generator=g)
        j = torch.randint(0, B.shape[0], (batch,), generator=g)
        loss = R.validset_loss(Zn[i] + A[i] @ G.T, KMn[i], VMn[i])
        Lj = lodds(Zp[j] + B[j] @ G.T, KMp[j], VMp[j]) - lodds(Zp[j], KMp[j], VMp[j])
        loss = loss + lam * (torch.relu(-Lj - 0.5 * EPS) / EPS).pow(2).mean()
        opt.zero_grad(set_to_none=True)
        loss.backward()
        opt.step()
    W = (G @ Pw if Pw is not None else G).detach().numpy()
    return W


Pw = R.head_whitener(Xp, 1e-5)
cert = {}
for name, P_ in (("cert_raw", None), ("cert_whitened", Pw)):
    for lam in (0.1, 1.0, 10.0):
        dW = train_cert(lam, P_)
        sc = cert_scale(dW)
        o = R.osc(X["P"] @ dW.T, KM["P"])
        cert[f"{name}_lam{lam:g}"] = {"certset_s": sc, "certset_gain": gain_at(dW, sc), "unshrunk_gain": gain_at(dW, 1.0),
                                     "min_L_unshrunk": float(L_change(Z0["P"], X["P"] @ dW.T, KM["P"], VM["P"]).min()),
                                     "every_event_s": float(min(1.0, EPS / o.max())), "every_event_gain": gain_at(dW, float(min(1.0, EPS / o.max())))}
out["certset_trained"] = cert
print(json.dumps({k: out[k] for k in ("arms_at_two_floors", "certset_trained")}, indent=1), flush=True)

# ---- (3) one-sided gauge for new-family targets
G = v7.load_gauge("dev")
idx_test = {t["id"]: i for i, t in enumerate(S["new_test"])}
zP = np.where(KM["P"], Z0["P"], -np.inf)
pP = np.exp(zP - zP.max(1, keepdims=True))
pP /= pP.sum(1, keepdims=True)
q = np.exp(-EPS)
res = []
for tid in meta["tg_far_newfam"][:12]:
    i = idx_test[tid]
    W = VM["new_test"][i]                                   # the target's certified letters
    a_vec = X["new_test"][i]
    V, Wm = VM["P"], W[None, :] & KM["P"]
    a = (pP * (V & Wm)).sum(1); b = (pP * (V & ~Wm)).sum(1)
    cc = (pP * (~V & Wm)).sum(1); e = (pP * (~V & ~Wm & KM["P"])).sum(1)
    kap = a * e - b * cc
    rowsS, B = [], []
    n_lower = n_upper = n_free = 0
    for j in range(len(kap)):
        if kap[j] > 1e-15:
            num, den = q * e[j] * (a[j] + b[j]) - b[j] * (cc[j] + e[j]), a[j] * (cc[j] + e[j]) - q * cc[j] * (a[j] + b[j])
            if num > 0:
                rowsS.append(-X["P"][j]); B.append(-np.log(num / den)); n_lower += 1
            else:
                n_free += 1
        elif kap[j] < -1e-15:
            num, den = b[j] * (cc[j] + e[j]) - q * e[j] * (a[j] + b[j]), q * cc[j] * (a[j] + b[j]) - a[j] * (cc[j] + e[j])
            if den > 0:
                rowsS.append(X["P"][j]); B.append(np.log(num / den)); n_upper += 1
            else:
                n_free += 1
        else:
            n_free += 1
    t1 = time.time()
    r = linprog(-a_vec, A_ub=np.array(rowsS), b_ub=np.array(B), bounds=[(None, None)] * len(a_vec), method="highs-ds")
    eg = EPS * G[("far_newfam", tid)]["primal"]
    res.append({"id": tid, "status": int(r.status), "one_sided": float(-r.fun) if r.status == 0 else None, "eps_gamma": eg,
                "ratio": float(-r.fun / eg) if r.status == 0 else None, "lower_only": n_lower, "upper_only": n_upper, "free": n_free,
                "median_beta": float(np.median(B)), "lp_s": round(time.time() - t1, 1)})
    print(res[-1], flush=True)
ok = [x for x in res if x["status"] == 0]
out["one_sided_gauge"] = {"targets": len(res), "bounded": len(ok), "unbounded": sum(x["status"] == 3 for x in res),
                          "median_ratio_to_eps_gamma": float(np.median([x["ratio"] for x in ok])) if ok else None,
                          "median_free_prompts": float(np.median([x["free"] for x in res])),
                          "median_beta": float(np.median([x["median_beta"] for x in res])), "rows": res}
out["seconds"] = round(time.time() - T0, 1)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r2_certset_dev.json"), "w"), indent=1)
print("done", out["seconds"])
