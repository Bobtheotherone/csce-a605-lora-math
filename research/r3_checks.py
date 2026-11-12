"""Phase 7, session R3: quick checks of the audit's hypotheses. EXPLORATORY, dev setting only, CPU only, a few minutes.
  Q2  lexical routing: per-layer free input dimensions of the dev NULL arm; token types of protected vs new prompts;
      share of the layer-0 input of new prompts that lies outside the span of the protected token types
  Q5  margin law on random instances:  E|P_K g|^2 = E[(n - Bin(m, 1/2))_+]
  IW  finite-sample factor m(m-1)/((m-n)(m-n-3)) on random instances
  Q6  real activations (dev cache): RMS of psi.x on old held-out prompts vs on protected prompts, psi = Sigma_hat^-1 a
Run from lab/:  python research/r3_checks.py  -> research/r3_checks.json"""
import json, os, sys, time
import numpy as np
import torch
from scipy.optimize import nnls
from scipy.stats import binom

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from src import lm, ret7 as R
from tools import v7

T0 = time.time()
torch.set_num_threads(4)
rng = np.random.default_rng(3)
out = {"note": "exploratory, dev setting, CPU"}
dump = lambda: json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "r3_checks.json"), "w"), indent=1)

# ---------------------------------------------------------------- Q2a: free dimensions per layer
eigs = torch.load(v7.rdir("dev", "deep") / "null_eigs.pt")
free = {}
for tol in (1e-4, 1e-3, 1e-2):
    free[f"{tol:g}"] = [int(len(ev) - (ev.sqrt() > tol * ev[0].sqrt()).sum()) for l, (ev, V) in sorted(eigs.items())]
out["Q2_free_dims_by_layer"] = free
print("free dims by layer, tol 1e-4:", free["0.0001"])
print("free dims by layer, tol 1e-3:", free["0.001"])
print("free dims by layer, tol 1e-2:", free["0.01"], flush=True)
del eigs

# ---------------------------------------------------------------- Q2b: token types
from protected import data
S = R.setting("dev")
model, tok = lm.load(R.MODEL, device="cpu", dtype="fp32")
groups = {"protected": S["P"], "new_GRAPH5_train": S["new_train"], "new_GRAPH5_test": S["new_test"],
          "same_family_heldout": S["old_test"]}
ids = {g: lm.encode(tok, v7.prompts_of(ts)) for g, ts in groups.items()}
types = {g: set(t for row in v for t in row) for g, v in ids.items()}
TP = types["protected"]
with torch.no_grad():
    emb = model.model.embed_tokens.weight
    norm0 = model.model.layers[0].input_layernorm
    XP = norm0(emb[torch.tensor(sorted(TP))]).double()
    sv = torch.linalg.svdvals(XP)
    Q, _ = torch.linalg.qr(XP.T)                               # basis of the protected token types' layer-0 inputs
    q2 = {"protected_token_types": len(TP), "rank_of_their_layer0_inputs_1e-4": int((sv > 1e-4 * sv[0]).sum()),
          "predicted_free_dims_layer0": int(emb.shape[1] - (sv > 1e-4 * sv[0]).sum())}
    for g in ("new_GRAPH5_train", "new_GRAPH5_test", "same_family_heldout"):
        novel = sorted(types[g] - TP)
        pos = [t for row in ids[g] for t in row]
        share_pos = float(np.mean([t in set(novel) for t in pos])) if novel else 0.0
        per_prompt = float(np.mean([any(t in set(novel) for t in row) for row in ids[g]])) if novel else 0.0
        r = {"token_types": len(types[g]), "novel_types": len(novel), "share_of_token_positions_novel": share_pos,
             "share_of_prompts_with_a_novel_token": per_prompt, "novel_tokens": [tok.decode([t]) for t in novel[:40]]}
        if novel:
            Xn = norm0(emb[torch.tensor(novel)]).double()
            res = Xn - (Xn @ Q) @ Q.T
            r["novel_types_residual_fraction_median"] = float((res.norm(dim=1) / Xn.norm(dim=1)).median())
        # energy of the layer-0 input of whole prompts outside the protected span (all positions)
        allx = norm0(emb[torch.tensor(sorted(types[g]))]).double()
        resid = (allx - (allx @ Q) @ Q.T).norm(dim=1) / allx.norm(dim=1)
        r["max_residual_fraction_any_type"] = float(resid.max())
        q2[g] = r
out["Q2_tokens"] = q2
print(json.dumps(q2, indent=1, ensure_ascii=True), flush=True)
del model
dump()

# ---------------------------------------------------------------- Q5: margin law
n = 64
q5 = {}
for m in (32, 64, 96, 128, 160):
    vals = []
    for _ in range(300):
        W, g = rng.normal(size=(m, n)), rng.normal(size=n)
        vals.append(nnls(W.T, -g)[1] ** 2)                    # dist(g, polar cone)^2 = |P_K g|^2, K = {psi : W psi >= 0}
    k = np.arange(0, n)
    pred = float(((n - k) * binom.pmf(k, m, 0.5)).sum())
    q5[str(m)] = {"simulated": float(np.mean(vals)), "se": float(np.std(vals) / np.sqrt(len(vals))), "predicted": pred,
                  "share_free": float(np.mean(np.array(vals) > 1e-10)), "cover_probability": float(binom.cdf(n - 1, m, 0.5))}
out["Q5_margin_law_n64"] = q5
print(json.dumps(q5, indent=1), flush=True)

# ---------------------------------------------------------------- IW: finite-sample factor
iw = {}
for m in (96, 256, 640):
    ins, tru = [], []
    for _ in range(300):
        X, a = rng.normal(size=(m, n)), rng.normal(size=n)
        Sh = X.T @ X / m
        phi = np.linalg.solve(Sh, a)
        ins.append(phi @ Sh @ phi); tru.append(phi @ phi)
    iw[str(m)] = {"simulated_ratio": float(np.mean(tru) / np.mean(ins)), "predicted": m * (m - 1) / ((m - n) * (m - n - 3))}
out["IW_factor_n64"] = iw
print(json.dumps(iw, indent=1), flush=True)

# ---------------------------------------------------------------- Q6: real activations
C, meta = v7.load_cache("dev")
c = v7.scale_of(C)
XPr, XO, XN = (C[k].astype(np.float64) / c for k in ("H_P", "H_old_test", "H_new_test"))
Sh = XPr.T @ XPr / len(XPr)
cbar = np.trace(Sh) / Sh.shape[0]
half = len(XPr) // 2
q6 = {}
for delta in (0.0, 1e-5, 1e-3, 1e-1):
    A = np.linalg.solve(Sh + delta * cbar * np.eye(Sh.shape[0]), XN[:60].T).T          # psi for 60 new-family targets
    rp, ro = np.sqrt(((XPr @ A.T) ** 2).mean(0)), np.sqrt(((XO @ A.T) ** 2).mean(0))
    # control for "held-out vs in-sample" free of any family shift: metric from half of P, tested on the other half
    S1 = XPr[:half].T @ XPr[:half] / half
    A1 = np.linalg.solve(S1 + delta * cbar * np.eye(S1.shape[0]) + 1e-12 * cbar * np.eye(S1.shape[0]), XN[:60].T).T
    r1, r2 = np.sqrt(((XPr[:half] @ A1.T) ** 2).mean(0)), np.sqrt(((XPr[half:] @ A1.T) ** 2).mean(0))
    q6[f"{delta:g}"] = {"heldout_over_protected_rms_median": float(np.median(ro / rp)),
                        "gain_per_protected_rms_median": float(np.median(np.einsum("ij,ij->i", A, XN[:60]) / rp)),
                        "gain_per_heldout_rms_median": float(np.median(np.einsum("ij,ij->i", A, XN[:60]) / ro)),
                        "split_half_m768_other_half_over_fitted_half_rms_median": float(np.median(r2 / r1))}
out["Q6_real_activations"] = q6
print(json.dumps(q6, indent=1))
out["seconds"] = round(time.time() - T0, 1)
dump()
print("done", out["seconds"])
