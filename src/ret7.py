"""Phase 7 validation library: retention-plasticity duality for adapters under sampling.
Pre-registration: research/prereg/PHASE7_VALIDATION_PREREG.md.  Free pools only; the confirmation setting refuses to
load until the stage-2 freeze exists and the frozen code hashes match (require_frozen).

Model: Qwen3-0.6B in fp32. Proposer: the letter logits at the last prompt position, softmax over the task's own K
option letters (src/lm.py).  theta_0 = base + a stage-0 LoRA merged.  Two adapter types on top of theta_0:
  head : dW in R^{22 x 1024} added to the 22 letter rows of the readout (the model of Theorem B)
  deep : LoRA r=8 on q_proj and v_proj of every layer (not covered by the optimality half of Theorem B)
Certificate of an adapter on the protected set P:  max_j osc_{k<K_j}(z'_jk - z_jk) <= eps, from the logits produced."""
from __future__ import annotations

import hashlib
import json
import math
import random
import re
import time
from pathlib import Path

import numpy as np
import torch

from protected import metric
from src import lm
from src.prompts import fde_prompt, repair_prompt

LAB = Path(__file__).resolve().parents[1]
RUNS = LAB / "runs7v"
PREREG = LAB / "research" / "prereg"
FREEZE2 = PREREG / "V7_FREEZE2.json"
FROZEN_CODE = ["src/ret7.py", "tools/v7.py", "tools/v7_certset.py", "src/ret7c.py", "tools/v7c.py"]
N_LET = 22
M_PROT = 1536
MODEL = "Qwen3-0.6B"
MAX_TOK = 8000            # fp32 batches: token cap per batch (src/lm.py uses the same cap for fp32)
DEEP = dict(r=8, alpha=16, targets=["q_proj", "v_proj"], batch=8, pbatch=8, warmup=10)      # amendment A3
STAGE0 = dict(r=16, alpha=32, targets=["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"],
              steps=600, lr=2e-4, batch=8, warmup=10, seed=0)


def hk(salt, x) -> str:
    return hashlib.sha256(f"v7|{salt}|{x}".encode()).hexdigest()


def sha256_file(p) -> str:
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def require_frozen():
    """the confirmation setting is readable only after the stage-2 freeze, with unchanged frozen code."""
    if not FREEZE2.exists():
        raise PermissionError("confirmation data are locked: research/prereg/V7_FREEZE2.json does not exist")
    fz = json.loads(FREEZE2.read_text())
    for f, h in fz["sha256"].items():
        if sha256_file(LAB / f) != h:
            raise PermissionError(f"frozen file changed after the stage-2 freeze: {f}")
    return fz


def frozen_choices() -> dict:
    return require_frozen()["choices"]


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


# ------------------------------------------------------------------ settings (hash-defined splits)
def setting(name: str) -> dict:
    from protected import data
    if name == "dev":
        fams = {"REL3", "FUN4", "ENDO24"}
        A, B = data.load_repair("search", "A"), data.load_repair("search", "B")
        s = dict(old_train=[t for t in A if t["family"] in fams], old_test=[t for t in B if t["family"] in fams],
                 new_train=[t for t in A if t["family"] == "GRAPH5"], new_test=[t for t in B if t["family"] == "GRAPH5"])
    elif name == "confirm":
        require_frozen()
        from protected.data2 import load_repair2
        s = dict(old_train=data.load_repair("search", "A"), old_test=data.load_repair("search", "B"),
                 new_train=load_repair2("search", "A"), new_test=load_repair2("search", "B"))
    else:
        raise ValueError(name)
    for k in s:
        s[k] = sorted(s[k], key=lambda t: t["id"])
    s["P"] = sorted(s["old_train"], key=lambda t: hk("P", t["id"]))[:M_PROT]
    s["name"] = name
    return s


def gauge_targets(name: str, s: dict) -> dict:
    """target groups for V0 (dev) and V2 (confirm): {group: [(id, prompt)]}; activations only, nothing is trained."""
    from protected import data

    def pick(ts, salt, n, per_family=False):
        if per_family:
            fams = sorted({t["family"] for t in ts})
            out = []
            for f in fams:
                out += sorted([t for t in ts if t["family"] == f], key=lambda t: hk(salt, t["id"]))[:n // len(fams)]
            return out
        return sorted(ts, key=lambda t: hk(salt, t["id"]))[:n]

    rp = lambda ts: [(t["id"], repair_prompt(t)[0]) for t in ts]
    fde = sorted(data.load_fde("search", "B"), key=lambda r: hk("fde", r["id"]))
    if name == "dev":
        w8 = data.load_repair("t-search", "B")
        return {"near": rp(pick(s["old_test"], "V0near", 30, True)), "far_newfam": rp(pick(s["new_test"], "V0far", 30)),
                "far_word8": rp(pick(w8, "V0w8", 30)), "fde": [(r["id"], fde_prompt(r)[0]) for r in fde[:30]]}
    require_frozen()
    from protected.data2 import load_repair2
    r1 = {t["id"] for t in sorted(data.load_repair("search", "B"),
                                  key=lambda t: hashlib.sha256(("r1|" + str(t["id"])).encode()).hexdigest())[:8]}
    near_pool = [t for t in s["old_test"] if t["id"] not in r1]         # the 8 fold-B tasks seen in R1 are excluded
    return {"near": rp(pick(near_pool, "V2near", 60, True)), "far_newfam": rp(pick(s["new_test"], "V2far", 60, True)),
            "far_heldout": rp(pick(load_repair2("t-search", "B"), "V2held", 30, True)),
            "fde": [(r["id"], fde_prompt(r)[0]) for r in fde[30:60]]}


# ------------------------------------------------------------------ model and forward passes
def theta0_dir(name: str) -> Path:
    return RUNS / name / "theta0"


def load_theta0(name: str):
    return lm.load(MODEL, base_adapter=str(theta0_dir(name) / "adapter"), dtype="fp32")


def _batches(lens):
    order = sorted(range(len(lens)), key=lambda i: (lens[i], i))
    out, i = [], 0
    while i < len(order):
        j = i
        while j < len(order) and (j - i + 1) * lens[order[j]] <= MAX_TOK:
            j += 1
        j = max(j, i + 1)
        out.append(order[i:j])
        i = j
    return out


def _pad(ids_list, rows, pad):
    lens = [len(ids_list[i]) for i in rows]
    L = max(lens)
    x = torch.full((len(rows), L), pad, dtype=torch.long)
    m = torch.zeros((len(rows), L), dtype=torch.long)
    for r, i in enumerate(rows):
        x[r, :lens[r]] = torch.tensor(ids_list[i])
        m[r, :lens[r]] = 1
    return x.cuda(), m.cuda(), torch.tensor(lens, device="cuda")


@torch.no_grad()
def forward(model, tok, prompts, hidden=False, ids=None):
    """letter logits [N, 22] (float64; head product done in float64 from the fp32 final hidden state) and, if asked,
    the final hidden states [N, d] float32. Batches depend on the prompt lengths only, so two calls on the same
    prompts use identical batches."""
    backbone, head = lm.parts(model)
    W = head.weight[torch.tensor(lm.letter_ids(tok, N_LET), device="cuda")].double()
    ids = ids if ids is not None else lm.encode(tok, prompts)
    pad = tok.pad_token_id if tok.pad_token_id is not None else 0
    Z = np.zeros((len(ids), N_LET))
    H = np.zeros((len(ids), W.shape[1]), dtype=np.float32) if hidden else None
    for rows in _batches([len(i) for i in ids]):
        x, m, lens = _pad(ids, rows, pad)
        h = backbone(input_ids=x, attention_mask=m).last_hidden_state
        last = h[torch.arange(len(rows), device="cuda"), lens - 1].float()
        Z[rows] = (last.double() @ W.T).cpu().numpy()
        if hidden:
            H[rows] = last.cpu().numpy()
    return (Z, H) if hidden else Z


def kmask(tasks_or_K) -> np.ndarray:
    K = [len(t["candidates"]) if isinstance(t, dict) else int(t) for t in tasks_or_K]
    M = np.zeros((len(K), N_LET), dtype=bool)
    for i, k in enumerate(K):
        M[i, :k] = True
    return M


def vmask(tasks) -> np.ndarray:
    M = np.zeros((len(tasks), N_LET), dtype=bool)
    for i, t in enumerate(tasks):
        M[i, list(t["valid"])] = True
    return M


def osc(D: np.ndarray, KM: np.ndarray) -> np.ndarray:
    """oscillation of each row of D over its own option letters."""
    return np.where(KM, D, -np.inf).max(1) - np.where(KM, D, np.inf).min(1)


def task_stats(Z: np.ndarray, tasks: list) -> dict:
    """per-task: ln rank of the first certified repair (protected metric, pessimistic ties), Q = mass of V."""
    KM, VM = kmask(tasks), vmask(tasks)
    z = np.where(KM, Z, -np.inf)
    z = z - z.max(1, keepdims=True)
    lq = z - np.log(np.exp(z).sum(1, keepdims=True))
    Q = np.where(VM, np.exp(lq), 0.0).sum(1)
    lnr = metric.ln_ranks([Z[i, :KM[i].sum()] for i in range(len(tasks))], [t["valid"] for t in tasks])
    return {"lnrank": lnr, "Q": Q, "logq": lq}


def summary(st: dict) -> dict:
    Q = st["Q"]
    return {"MLR": float(st["lnrank"].mean()), "p@1": float((st["lnrank"] == 0).mean()), "mean_neg_lnQ": float(-np.log(Q).mean()),
            "mean_excess_effort": float(((1 - Q) / Q).mean())}


# ------------------------------------------------------------------ losses (torch; logits [B, 22])
def _t(a, dtype=None):
    return torch.as_tensor(a, device="cuda", dtype=dtype)


def validset_loss(logits, KM, VM):
    """ell_V = -ln q(V), q = softmax over the task's own letters (paper D12.8, T12.3)."""
    z = logits.masked_fill(~KM, float("-inf"))
    return -(torch.logsumexp(z.masked_fill(~VM, float("-inf")), 1) - torch.logsumexp(z, 1)).mean()


def osc_t(D, KM):
    return D.masked_fill(~KM, float("-inf")).max(1).values - D.masked_fill(~KM, float("inf")).min(1).values


def osc_penalty(D, KM, eps):
    """mean_j (relu(osc_j - eps/2) / eps)^2 : pushes the oscillation at protected prompts below half the tolerance."""
    return (torch.relu(osc_t(D, KM) - 0.5 * eps) / eps).pow(2).mean()


def kl_anchor(z0, z, KM):
    """ell_ret = KL(q_0 || q) on protected prompts (paper D12.8)."""
    l0 = torch.log_softmax(z0.masked_fill(~KM, float("-inf")), 1)
    l1 = torch.log_softmax(z.masked_fill(~KM, float("-inf")), 1)
    return (l0.exp() * (l0.clamp(min=-1e4) - l1.clamp(min=-1e4))).masked_fill(~KM, 0.0).sum(1).mean()


def _lr_at(step, steps, lr, warmup=10):
    return lr * min(1.0, (step + 1) / warmup) * 0.5 * (1 + math.cos(math.pi * step / steps))


# ------------------------------------------------------------------ head adapters (exact linear readout model)
def train_head(X_new, Z0_new, KM_new, VM_new, X_P, Z0_P, KM_P, arm, knob, eps, seed, steps, lr, Qnull=None, batch=256):
    """X_*: scaled activations (float64, cuda); returns dW [22, d] float64 (cuda), unshrunk.
    arm: plain (knob = step fraction) | osc (knob = lambda) | kl (knob = beta) | null (Qnull given)."""
    g = torch.Generator(device="cpu").manual_seed(1000 + seed)
    dW = torch.zeros((N_LET, X_new.shape[1]), dtype=torch.float64, device="cuda", requires_grad=True)
    opt = torch.optim.Adam([dW], lr=lr)
    n_steps = int(round(steps * knob)) if arm == "plain" else steps
    for step in range(n_steps):
        for gp in opt.param_groups:
            gp["lr"] = _lr_at(step, n_steps, lr)
        W = dW - (dW @ Qnull) @ Qnull.T if arm == "null" else dW
        i = torch.randint(0, X_new.shape[0], (batch,), generator=g).cuda()
        loss = validset_loss(Z0_new[i] + X_new[i] @ W.T, KM_new[i], VM_new[i])
        if arm in ("osc", "kl"):
            j = torch.randint(0, X_P.shape[0], (batch,), generator=g).cuda()
            D = X_P[j] @ W.T
            if arm == "osc":
                loss = loss + knob * osc_penalty(D, KM_P[j], eps)
            else:
                loss = loss + knob * kl_anchor(Z0_P[j], Z0_P[j] + D, KM_P[j])
        opt.zero_grad(set_to_none=True)
        loss.backward()
        opt.step()
    with torch.no_grad():
        return (dW - (dW @ Qnull) @ Qnull.T if arm == "null" else dW).detach().clone()


def head_null_basis(X_P, tol):
    """orthonormal basis Q [d, k] of the protected activations with singular value > tol * largest (T11.7)."""
    _, S, Vh = torch.linalg.svd(X_P, full_matrices=False)
    k = int((S > tol * S[0]).sum())
    return Vh[:k].T.contiguous(), k


def head_whitener(X_P, delta):
    """P = (C / cbar + delta I)^(-1/2), C = second-moment matrix of the protected activations, cbar = tr(C) / d
    (arm OSC-W, amendment A5). Symmetric [d, d]."""
    C = X_P.T @ X_P / X_P.shape[0]
    cbar = torch.trace(C) / C.shape[0]
    ev, V = torch.linalg.eigh(C)
    return (V * (ev.clamp(min=0) / cbar + delta).rsqrt()) @ V.T


def head_shrink(dW, X_P, KM_P, eps):
    """osc is linear in the scale of a head adapter: s* = min(1, eps / max_j osc_j). Returns (s*, osc at s*)."""
    o = osc_t(X_P @ dW.T, KM_P)
    s = min(1.0, eps / float(o.max())) if float(o.max()) > 0 else 1.0
    s = s * (1 - 1e-12)
    return s, (o * s).cpu().numpy()


# ------------------------------------------------------------------ deep LoRA
def lora_layers(pm):
    from peft.tuners.lora import LoraLayer
    return {n: m for n, m in pm.named_modules() if isinstance(m, LoraLayer)}


def layer_index(name: str) -> int:
    return int(re.search(r"layers\.(\d+)\.", name).group(1))


class Scaler:
    """multiplies every LoRA B matrix by s (the 'shrink' of a deep adapter)."""

    def __init__(self, pm):
        self.w = [m.lora_B["default"].weight for m in lora_layers(pm).values()]
        self.w0 = [w.detach().clone() for w in self.w]

    @torch.no_grad()
    def set(self, s: float):
        for w, w0 in zip(self.w, self.w0):
            w.copy_(w0 * s)


@torch.no_grad()
def null_eigs(pm, tok, prompts, log=print):
    """per layer: eigen-decomposition (float64) of the Gram matrix of the inputs of q_proj/v_proj (the same tensor)
    at ALL real token positions of the protected prompts. Returns {layer: (eigvals desc, eigvecs [d, d])}."""
    mods = {layer_index(n): m for n, m in lora_layers(pm).items() if n.endswith("q_proj")}
    G = {l: None for l in mods}
    cur = {}
    hs = []
    for l, m in mods.items():
        def hook(mod, args, l=l):
            x = args[0][cur["mask"]].double()
            g = x.T @ x
            G[l] = g if G[l] is None else G[l] + g
        hs.append(m.register_forward_pre_hook(hook))
    ids = lm.encode(tok, prompts)
    pad = tok.pad_token_id if tok.pad_token_id is not None else 0
    backbone, _ = lm.parts(pm)
    n_pos = 0
    for rows in _batches([len(i) for i in ids]):
        x, m, _ = _pad(ids, rows, pad)
        cur["mask"] = m.bool()
        n_pos += int(m.sum())
        backbone(input_ids=x, attention_mask=m)
    for h in hs:
        h.remove()
    out = {}
    for l, g in G.items():
        ev, V = torch.linalg.eigh(g)
        out[l] = (ev.flip(0).clamp(min=0).cpu(), V.flip(1).float().cpu())
    log(f"null_eigs: {len(out)} layers, {n_pos} token positions")
    return out


class NullProj:
    """A_eff = A (I - Q Q^T) at every LoRA module, Q = protected-activation directions with singular value
    > tol * largest (paper T11.7; the lab's src/train.py NullSpace, extended to all token positions)."""

    def __init__(self, pm, eigs, tol):
        self.mods, self.Q, self.hooks, self.free = lora_layers(pm), {}, [], []
        for n, m in self.mods.items():
            ev, V = eigs[layer_index(n)]
            k = int((ev.sqrt() > tol * ev[0].sqrt()).sum())
            Q = V[:, :k].cuda().contiguous()
            self.Q[n] = Q
            self.free.append(V.shape[0] - k)

            def pre(mod, args, Q=Q):
                x = args[0]
                return (x - (x @ Q) @ Q.T,) + tuple(args[1:])
            self.hooks.append(m.lora_A["default"].register_forward_pre_hook(pre))

    @torch.no_grad()
    def fold(self):
        for n, m in self.mods.items():
            a = m.lora_A["default"].weight
            a.copy_(a - (a @ self.Q[n]) @ self.Q[n].T)
        for h in self.hooks:
            h.remove()
        self.hooks = []


class WhitenProj:
    """A_eff = A P at every LoRA module, P = (C / cbar + delta I)^(-1/2) from the same per-layer Gram matrices as
    NullProj (arm OSC-W, amendment A5): the soft form of the null-space projection."""

    def __init__(self, pm, eigs, delta):
        self.mods, self.P, self.hooks = lora_layers(pm), {}, []
        cache = {}
        for n, m in self.mods.items():
            l = layer_index(n)
            if l not in cache:
                ev, V = eigs[l]
                Vd = V.double()
                cache[l] = ((Vd * (ev / (ev.sum() / len(ev)) + delta).rsqrt()) @ Vd.T).float().cuda().contiguous()
            P = cache[l]
            self.P[n] = P

            def pre(mod, args, P=P):
                return (args[0] @ P,) + tuple(args[1:])
            self.hooks.append(m.lora_A["default"].register_forward_pre_hook(pre))

    @torch.no_grad()
    def fold(self):
        for n, m in self.mods.items():
            a = m.lora_A["default"].weight
            a.copy_(a @ self.P[n])
        for h in self.hooks:
            h.remove()
        self.hooks = []


def make_lora(model, r, alpha, targets, seed):
    from peft import LoraConfig, get_peft_model
    torch.manual_seed(seed)
    return get_peft_model(model, LoraConfig(r=r, lora_alpha=alpha, lora_dropout=0.0, target_modules=list(targets),
                                            task_type="CAUSAL_LM"))


def _grad_logits(pm, tok, ids, rows):
    """letter logits with grad, fp32 throughout (bf16 would add logit noise of the order of eps = 0.05)."""
    backbone, head = lm.parts(pm)
    W = head.weight[torch.tensor(lm.letter_ids(tok, N_LET), device="cuda")].float()
    x, m, lens = _pad(ids, rows, tok.pad_token_id if tok.pad_token_id is not None else 0)
    h = backbone(input_ids=x, attention_mask=m).last_hidden_state
    return h[torch.arange(len(rows), device="cuda"), lens - 1].float() @ W.T


def train_deep(pm, tok, new_tasks, P_ids, Z0_P, KM_P, arm, knob, eps, seed, steps, lr, batch, pbatch=16, warmup=10,
               log=print):
    """trains the LoRA in place. arm: plain (knob = step fraction) | osc (lambda) | kl (beta) | null (projection
    hooks already installed by the caller) | stage0 (plain on the old tasks)."""
    rng = random.Random(7919 * seed + 13)
    prompts = [repair_prompt(t)[0] for t in new_tasks]
    ids = lm.encode(tok, prompts)
    KM, VM = _t(kmask(new_tasks)), _t(vmask(new_tasks))
    params = [p for p in pm.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=0.0)
    n_steps = int(round(steps * knob)) if arm == "plain" else steps
    pm.train()
    hist, t0 = [], time.time()
    for step in range(n_steps):
        for gp in opt.param_groups:
            gp["lr"] = _lr_at(step, n_steps, lr, warmup)
        rows = rng.sample(range(len(ids)), batch)
        loss = validset_loss(_grad_logits(pm, tok, ids, rows), KM[rows], VM[rows])
        rec = {"step": step, "task": round(float(loss), 4)}
        if arm in ("osc", "kl"):
            loss.backward()                              # two backward passes: halves the peak memory
            pr = rng.sample(range(len(P_ids)), pbatch)
            zp = _grad_logits(pm, tok, P_ids, pr)
            if arm == "osc":
                pen = osc_penalty(zp - Z0_P[pr], KM_P[pr], eps)
            else:
                pen = kl_anchor(Z0_P[pr], zp, KM_P[pr])
            loss = knob * pen
            rec["pen"] = round(float(pen), 6)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append(rec)
        if step % 50 == 0 or step == n_steps - 1:
            log(f"    step {step} {rec} {time.time() - t0:.0f}s")
    pm.eval()
    return hist


def deep_shrink(pm, tok, sc, P_ids, Z0_P_np, KM_P_np, eps, o1=None, log=print):
    """largest scale s in [0, 1] found by bisection (on the 128 worst protected prompts, then verified on ALL of P)
    with max_j osc_j(s) <= eps. sc: the run's Scaler (left at s on return). Z0_P_np: logits of the same wrapped
    model at s = 0 with the same batches. Returns (s, osc over P at s, osc over P at s = 1, number of full passes)."""
    full = lambda: osc(forward(pm, tok, None, ids=P_ids) - Z0_P_np, KM_P_np)
    n_full = 0
    if o1 is None:
        sc.set(1.0)
        o1 = full()
        n_full = 1
    if o1.max() <= eps:
        sc.set(1.0)
        return 1.0, o1, o1, n_full
    idx = np.argsort(o1)[-128:]                       # amendment A6: 8 bisection steps on the 128 worst prompts
    sub_ids = [P_ids[i] for i in idx]
    sc.set(0.0)
    Z0_sub = forward(pm, tok, None, ids=sub_ids)      # the screen set is batched differently, so it gets its own base
    lo, hi = -4.0, 0.0                                # amendment A8: bisection on log10 s (a linear grid returns
    for _ in range(8):                                # exactly 0 below 1/256 and is coarse at small scales)
        mid = 0.5 * (lo + hi)
        sc.set(10.0 ** mid)
        ok = osc(forward(pm, tok, None, ids=sub_ids) - Z0_sub, KM_P_np[idx]).max() <= eps
        lo, hi = (mid, hi) if ok else (lo, mid)
    s = 10.0 ** lo
    while True:
        sc.set(s)
        o = full()
        n_full += 1
        if o.max() <= eps or s == 0.0:
            break
        s = 0.97 * s if s > 1e-4 else 0.0
    log(f"    shrink: osc(s=1) max {o1.max():.4f} -> s* = {s:.5f}, max osc {o.max():.5f}, full passes {n_full}")
    return s, o, o1, n_full


def lora_state(pm) -> dict:
    return {k: v.detach().cpu() for k, v in pm.state_dict().items() if "lora_" in k}


# ------------------------------------------------------------------ gauge LP (Theorem B)
def gauge_lp(U: np.ndarray, a: np.ndarray, method="highs-ds"):
    """gamma_1(a) with unit tolerances: primal max{phi.a : |U phi| <= 1}, dual min{|lam|_1 : U^T lam = a}.
    Returns dict(primal, dual, phi (rescaled to exact feasibility), status)."""
    from scipy.optimize import linprog
    m, n = U.shape
    t0 = time.time()
    r = linprog(-a, A_ub=np.vstack([U, -U]), b_ub=np.ones(2 * m), bounds=[(None, None)] * n, method=method)
    out = {"status": int(r.status), "primal_s": round(time.time() - t0, 2)}
    if r.status != 0:
        return out
    phi = r.x
    mx = float(np.max(np.abs(U @ phi)))
    if mx > 1.0:
        phi = phi / mx                                  # exact feasibility after the solver's tolerance
    lam = -(r.ineqlin.marginals[:m] - r.ineqlin.marginals[m:])          # dual certificate from the same solve
    out.update(primal=float(phi @ a), dual=float(np.abs(lam).sum()), dual_resid=float(np.linalg.norm(U.T @ lam - a) / np.linalg.norm(a)),
               phi=phi, phi_norm=float(np.linalg.norm(phi)), support=int((np.abs(lam) > 1e-9).sum()))
    return out


# ------------------------------------------------------------------ statistics
def two_level_boot(d: np.ndarray, clusters, n_boot=10000, seed=7, qs=None) -> dict:
    """d [S, N]: per-seed per-item paired differences (positive = the first arm is better). Each replicate resamples
    the S seeds and the clusters with replacement. One-sided p for H0: mean <= 0 is (1 + #{boot <= 0}) / (1 + n_boot)."""
    d = np.atleast_2d(np.asarray(d, dtype=np.float64))
    _, inv = np.unique(np.asarray(clusters), return_inverse=True)
    C = inv.max() + 1
    Sd = np.stack([np.bincount(inv, weights=row, minlength=C) for row in d])        # [S, C]
    N = np.bincount(inv, minlength=C).astype(np.float64)
    rng = np.random.default_rng(seed)
    S = d.shape[0]
    boots = np.empty(n_boot)
    for b0 in range(0, n_boot, 1000):
        nb = min(1000, n_boot - b0)
        w = np.stack([np.bincount(rng.integers(0, S, S), minlength=S) for _ in range(nb)]) / S      # [nb, S]
        ci = rng.integers(0, C, size=(nb, C))
        mix = w @ Sd                                                                               # [nb, C]
        boots[b0:b0 + nb] = np.take_along_axis(mix, ci, 1).sum(1) / N[ci].sum(1)
    out = {"mean": float(d.mean()), "p_le0": float((1 + (boots <= 0).sum()) / (1 + n_boot)),
           "p_ge0": float((1 + (boots >= 0).sum()) / (1 + n_boot)), "q025": float(np.quantile(boots, 0.025)),
           "q975": float(np.quantile(boots, 0.975)), "n_items": int(d.shape[1]), "n_clusters": int(C), "n_seeds": int(S)}
    if qs is not None:                                  # extra quantiles of the same replicates (V7, H7c)
        out["q"] = {f"{q:g}": float(np.quantile(boots, q)) for q in qs}
    return out


def holm(pvals: dict, alpha=0.05) -> dict:
    """Holm step-down: {name: rejected?}."""
    items = sorted(pvals.items(), key=lambda kv: kv[1])
    out, stop = {}, False
    for i, (k, p) in enumerate(items):
        rej = (not stop) and p <= alpha / (len(items) - i)
        stop = stop or not rej
        out[k] = bool(rej)
    return out


def c2_bound(Q0, Q1, lq0, lq1, VM, n, alpha, rng):
    """one replicate of the verifier-free retention bound (memo C2 item 4): n tasks drawn with replacement, one stored
    success a ~ q_0(.|V) per task, X = min(q'(a)/q_0(a), 1); returns 1 - mean(X) + sqrt(ln(1/alpha) / (2 n))."""
    N = len(Q0)
    ti = rng.integers(0, N, n)
    p = np.where(VM[ti], np.exp(lq0[ti]), 0.0)
    cdf = np.cumsum(p, 1)
    u = rng.random(n) * cdf[:, -1]
    a = (cdf < u[:, None]).sum(1).clip(max=p.shape[1] - 1)
    X = np.minimum(np.exp(lq1[ti, a] - lq0[ti, a]), 1.0)
    return float(1 - X.mean() + math.sqrt(math.log(1 / alpha) / (2 * n)))


def rho_ret(Q0, Q1, B) -> float:
    """exact retention loss of an i.i.d. sampler with budget B: mean_x [(1-(1-Q0)^B) - (1-(1-Q1)^B)]  (paper C14.4)."""
    return float(((1 - Q1) ** B - (1 - Q0) ** B).mean())
