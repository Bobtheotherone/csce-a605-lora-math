"""Phase 7 validation, build step (dev data only: phase-1 search fold A/B, plain base model, no training).
Purpose: time the fp32 GPU forward and the gauge LP at the real size (m = 1,536 protected, n = 1,024), so that the
pre-registration can fix how many LPs are affordable. Not a result.
Run from lab/:  python research/v7_lptime.py"""
import hashlib, json, os, time
import numpy as np
import torch
from scipy.optimize import linprog

from protected import data
from src import lm
from src.prompts import repair_prompt

T0 = time.time()


def hk(x):
    return hashlib.sha256(("v7|time|" + str(x)).encode()).hexdigest()


@torch.no_grad()
def last_hidden(model, tok, prompts, max_tok=24000):
    backbone, _ = lm.parts(model)
    ids = lm.encode(tok, prompts)
    order = sorted(range(len(ids)), key=lambda i: len(ids[i]))
    out = np.zeros((len(ids), backbone.config.hidden_size), dtype=np.float32)
    pad = tok.pad_token_id if tok.pad_token_id is not None else 0
    i = 0
    while i < len(order):
        j = i
        while j < len(order) and (j - i + 1) * len(ids[order[j]]) <= max_tok:
            j += 1
        j = max(j, i + 1)
        rows = order[i:j]
        lens = [len(ids[r]) for r in rows]
        L = max(lens)
        x = torch.full((len(rows), L), pad, dtype=torch.long)
        m = torch.zeros((len(rows), L), dtype=torch.long)
        for r, q in enumerate(rows):
            x[r, :lens[r]] = torch.tensor(ids[q]); m[r, :lens[r]] = 1
        h = backbone(input_ids=x.cuda(), attention_mask=m.cuda()).last_hidden_state
        out[rows] = h[torch.arange(len(rows), device="cuda"), torch.tensor(lens, device="cuda") - 1].float().cpu().numpy()
        i = j
    return out, [len(i) for i in ids]


A = sorted(data.load_repair("search", "A"), key=lambda t: hk(t["id"]))[:1536]
B = sorted(data.load_repair("search", "B"), key=lambda t: hk(t["id"]))[:4]
model, tok = lm.load("Qwen3-0.6B", dtype="fp32")
t = time.time()
H, lens = last_hidden(model, tok, [repair_prompt(x)[0] for x in A + B])
fwd = time.time() - t
print("forward_s", round(fwd, 1), "prompts", len(H), "median_tokens", int(np.median(lens)), "max_tokens", max(lens),
      "peak_gb", round(torch.cuda.max_memory_allocated() / 1e9, 2), flush=True)
del model
H = H.astype(np.float64)
H /= np.median(np.linalg.norm(H, axis=1))
U, tg = H[:1536], H[1536:]
sv = np.linalg.svd(U, compute_uv=False)
print("sv ratio s_k/s_0 at k=1,10,100,500,1000,1023:", [float(f"{sv[k] / sv[0]:.2e}") for k in (1, 10, 100, 500, 1000, 1023)], flush=True)
res = []
for meth in ("highs-ds", "highs-ipm"):
    for a in tg[:2]:
        t = time.time()
        # primal: max phi.a  s.t. |U phi| <= 1
        r = linprog(-a, A_ub=np.vstack([U, -U]), b_ub=np.ones(2 * len(U)), bounds=[(None, None)] * U.shape[1], method=meth)
        tp = time.time() - t
        t = time.time()
        # dual: min sum(lp + lm)  s.t. U^T (lp - lm) = a
        d = linprog(np.ones(2 * len(U)), A_eq=np.hstack([U.T, -U.T]), b_eq=a, bounds=[(0, None)] * (2 * len(U)), method=meth)
        td = time.time() - t
        row = {"method": meth, "primal_status": int(r.status), "primal": float(-r.fun) if r.status == 0 else None, "primal_s": round(tp, 1),
               "dual_status": int(d.status), "dual": float(d.fun) if d.status == 0 else None, "dual_s": round(td, 1),
               "phi_norm": float(np.linalg.norm(r.x)) if r.status == 0 else None,
               "max_constraint": float(np.max(np.abs(U @ r.x))) if r.status == 0 else None}
        print(row, flush=True)
        res.append(row)
print("total_s", round(time.time() - T0, 1))
