"""R1 exploratory measurement (free search split only; NOT pre-registered; nothing is trained; CPU, time-bounded).
Question: how large is the retention-plasticity gauge of PHASE7_R1_LORA_MATH.md on real activations?

Setting = the phase-1 option-scoring proposer (src/lm.py): letter logits = W_letters @ h_last(prompt), so a head
adapter dW in R^{22 x d} shifts the logits by dW @ h_last. This is exactly the linear readout model of the memo.
  protected set : m repair prompts of search fold A (final hidden states u_j), tolerance eps_j = 1 (unit)
  targets       : (T1) repair prompts of fold B (same families, disjoint clusters)
                  (T2) repair prompts of the transfer family WORD8 (pool t-search)
                  (T3) FDE prompts (search pool)
For each target a we report
  resid  = |a - proj_span(U) a| / |a|          (rho * |a_perp| is the plasticity of an exact null-space adapter, T11.7)
  gauge  = max { w.a : |w.u_j| <= 1 for all j, |w|_inf <= BOX }   (LP; = min sum|lam_j| s.t. U lam = a when a in span U)
so that with a certified mass floor exp(-eps) on every event at every protected prompt, the best possible log-odds
gain on the target is eps * gauge (attained by a rank-one head adapter).

The GPU preflight reported a power cap at 15:39 on 2026-11-09, so this runs on CPU in fp32 with a time budget:
targets first, then protected prompts in hash order until FWD_S seconds are used.

Run from lab/:  python research/r1_gauge_real.py   -> research/r1_gauge_real.json"""
import hashlib, json, os, time
import numpy as np
import torch
from scipy.optimize import linprog

from protected import data
from src import lm
from src.prompts import repair_prompt, fde_prompt

T0 = time.time()
FWD_S = 420.0             # stop starting new forward chunks after this many seconds of forward time
LP_S = 240.0              # stop starting new LPs after this many seconds of LP time
BOX = 1e3
NT = 8
M_CAP = 1408
torch.set_num_threads(12)
out = {"note": "exploratory, free search split, no training, CPU fp32", "model": "Qwen3-0.6B", "box": BOX}


def hk(x):
    return hashlib.sha256(("r1|" + str(x)).encode()).hexdigest()


@torch.no_grad()
def last_hidden(model, tok, prompts, deadline, chunk=32):
    """final hidden state at the last prompt position, prompts processed IN ORDER in chunks; stops at the deadline."""
    backbone, _ = lm.parts(model)
    pad = tok.pad_token_id if tok.pad_token_id is not None else 0
    rows_out = []
    for c0 in range(0, len(prompts), chunk):
        if time.time() > deadline and c0 > 0:
            break
        ids = [tok.encode(p, add_special_tokens=False) for p in prompts[c0:c0 + chunk]]
        lens = [len(i) for i in ids]
        L = max(lens)
        x = torch.full((len(ids), L), pad, dtype=torch.long)
        m = torch.zeros((len(ids), L), dtype=torch.long)
        for r, i in enumerate(ids):
            x[r, :lens[r]] = torch.tensor(i); m[r, :lens[r]] = 1
        h = backbone(input_ids=x, attention_mask=m).last_hidden_state
        rows_out.append(h[torch.arange(len(ids)), torch.tensor(lens) - 1].float().numpy())
    return np.concatenate(rows_out, axis=0)


tasks = data.load_repair("search")
A = sorted([t for t in tasks if t["fold"] == "A"], key=lambda t: hk(t["id"]))
B = sorted([t for t in tasks if t["fold"] == "B"], key=lambda t: hk(t["id"]))
W8 = sorted(data.load_repair("t-search"), key=lambda t: hk(t["id"]))
out["counts"] = {"search_A": len(A), "search_B": len(B), "t_search": len(W8), "load_s": round(time.time() - T0, 1)}
p_T1 = [repair_prompt(t)[0] for t in B[:NT]]
p_T2 = [repair_prompt(t)[0] for t in W8[:NT]]
try:
    fde_recs = sorted(data.load_fde("search"), key=lambda r: hk(r["id"]))[:NT]
    p_T3 = [fde_prompt(r)[0] for r in fde_recs]
except Exception as e:                                  # FDE stream unavailable: skip T3, say so
    p_T3 = []
    out["T3_skipped"] = repr(e)[:200]
p_prot = [repair_prompt(t)[0] for t in A[:M_CAP]]
out["setup_s"] = round(time.time() - T0, 1)

model, tok = lm.load("Qwen3-0.6B", device="cpu", dtype="fp32")
t1 = time.time()
n_tg = len(p_T1) + len(p_T2) + len(p_T3)
H = last_hidden(model, tok, p_T1 + p_T2 + p_T3 + p_prot, deadline=time.time() + FWD_S).astype(np.float64)
out["forward_s"] = round(time.time() - t1, 1)
del model
M_MAX = H.shape[0] - n_tg
out["protected_prompts_done"] = int(M_MAX)

U_all = H[n_tg:]
scale = float(np.median(np.linalg.norm(U_all, axis=1)))
H /= scale
U_all = H[n_tg:]
tg = {"T1_same_family_new_cluster": H[:len(p_T1)],
      "T2_transfer_family_WORD8": H[len(p_T1):len(p_T1) + len(p_T2)],
      "T3_FDE": H[len(p_T1) + len(p_T2):n_tg]}
d = H.shape[1]
sv = np.linalg.svd(U_all, compute_uv=False)
out["dims"] = {"hidden": d, "m_max": int(M_MAX), "median_norm_before_scaling": scale,
               "numerical_rank_1e-6": int((sv > 1e-6 * sv[0]).sum()), "numerical_rank_1e-3": int((sv > 1e-3 * sv[0]).sum()),
               "participation_ratio": float((sv ** 2).sum() ** 2 / (sv ** 4).sum())}
Un = U_all / np.linalg.norm(U_all, axis=1, keepdims=True)
out["median_max_cosine_to_protected"] = {k: float(np.median(np.max((v / np.linalg.norm(v, axis=1, keepdims=True)) @ Un.T, axis=1)))
                                         for k, v in tg.items() if len(v)}

# residual to the span (exact-retention regime of T11.7: plasticity of a null-space adapter = rho * |a_perp|)
res = {}
for m in (16, 64, 256, 512, 1000, int(M_MAX)):
    if m > M_MAX:
        continue
    Q, _ = np.linalg.qr(U_all[:m].T)
    res[str(m)] = {k: float(np.median(np.linalg.norm(v - (v @ Q) @ Q.T, axis=1) / np.linalg.norm(v, axis=1))) for k, v in tg.items() if len(v)}
out["median_relative_residual_to_span"] = res


def gauge_lp(U, a):
    """max w.a  s.t. |U w| <= 1, |w|_inf <= BOX   (U: m x d rows = protected activations)."""
    m = U.shape[0]
    r = linprog(-a, A_ub=np.vstack([U, -U]), b_ub=np.ones(2 * m), bounds=[(-BOX, BOX)] * U.shape[1], method="highs")
    if r.status != 0:
        return None, None
    return float(-r.fun), bool(np.max(np.abs(r.x)) > 0.999 * BOX)


g = {}
t_lp = time.time()
for m in sorted({int(M_MAX), 256, 64}, reverse=True):
    if m > M_MAX:
        continue
    U = U_all[:m]
    for k, v in tg.items():
        vals, boxed, secs = [], 0, []
        for a in v[:3]:
            if time.time() - t_lp > LP_S:
                break
            t2 = time.time()
            val, bx = gauge_lp(U, a)
            secs.append(time.time() - t2)
            if val is not None:
                vals.append(val); boxed += int(bx)
        if vals:
            g[f"m{m}|{k}"] = {"n": len(vals), "median": float(np.median(vals)), "min": float(np.min(vals)), "max": float(np.max(vals)),
                              "box_active": boxed, "lp_s_median": float(np.median(secs))}
out["gauge_boxed_lp"] = g
out["total_s"] = round(time.time() - T0, 1)
p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "r1_gauge_real.json")
json.dump(out, open(p, "w", encoding="utf-8"), indent=1)
print(json.dumps(out, indent=1))
