"""LoRA training on FREE splits only.

Objectives (paper D12.8):  ell_repair = -ln q(V)  (valid-set mass; T12.3 links it to search effort)
                           ell_cf     = -ln(1 - q_x'(V_x))  on counterfactual pairs with disjoint certified sets
                           ell_ret    = KL(q_frozen || q)    on retention prompts
Exact retention (paper T11.7): the input of every LoRA A-matrix is projected onto the orthogonal complement of
the frozen model's activations on the old prompts (A_eff = A (I - P_U)), so Delta W a = 0 on old activations.
Every switch defaults to OFF (off-switch == incumbent behaviour)."""
from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path

import numpy as np
import torch

from protected.data import load_fde, load_repair
from . import lm
from .prompts import fde_prompt, repair_prompt

N_LET = 22

DEFAULTS = dict(
    data="R",                 # R: repair search | F: FDE search | RF: mixture with fraction mix_f of FDE rows
    fold="A",                 # A | B | AB (both folds; used for the gate's full adapter)
    steps=100, total_steps=None, batch=8, lr=2e-4, warmup=10, schedule="constant", weight_decay=0.0,
    r=16, alpha=32, dropout=0.0,
    targets=["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"],
    loss="validset",          # validset | first | uniform
    label_shuffle=False,      # NEGATIVE CONTROL: train on a fixed random candidate set of the same size
    t64_mask=False,           # softmax over T6.4 survivors only during training (matches hybrid inference)
    distill=None,             # {"path": "cache/teacher_A.json", "weight": 1.0}: out-of-fold K2 soft targets
    shuffle_aug=False,        # random option permutation per example per step
    prompt=None, fde_prompt=None,
    seed=0, time_cap_s=38.0,
    cf_weight=0.0,            # ell_cf weight (repair rows; pairs from cf_disjoint inside the training fold)
    mix_f=0.0,                # fraction of FDE rows when data == "RF"
    fde_max_depth=None,       # train FDE only on formulas up to this depth (depth-generalisation tests)
    ret_weight=0.0, ret_source=None, ret_n=64,   # ell_ret: KL to frozen on ret_n prompts of ret_source
    nullspace=None,           # {"source": "repair"|"fde", "n_old": 4, "tol": 1e-4}: exact-retention projection
    init_adapter=None,        # chain continuation
    base_adapter=None,        # merged into the base first: theta_0 of a continual-learning step
    retention_probe=None,     # {"source": "repair"|"fde", "n": 16}: exact before/after logits on old prompts
    model="Qwen3-0.6B",
)


def _probe_logits(model, tok, prompts):
    """one prompt per forward (identical shapes before/after training, so differences are the adapter's)."""
    ids = lm.encode(tok, prompts)
    with torch.no_grad():
        return torch.cat([lm.option_logits(model, tok, ids, N_LET, [i]) for i in range(len(ids))], 0)


def _retention_stats(ref, new, n_old):
    d = (new - ref).abs()
    per = d.max(1).values
    top2 = ref.topk(2, dim=1).values
    margin = top2[:, 0] - top2[:, 1]
    out = {}
    for name, sl in (("in_Xold", slice(0, n_old)), ("held_out", slice(n_old, len(ref)))):
        if sl.stop - sl.start <= 0:
            continue
        out[name] = {"n": sl.stop - sl.start, "max_abs_dlogit": float(per[sl].max()),
                     "mean_max_abs_dlogit": float(per[sl].mean()),
                     "argmax_same": float((ref[sl].argmax(1) == new[sl].argmax(1)).float().mean()),
                     "T11.9_margin_certified": float((margin[sl] > 2 * per[sl]).float().mean())}
    return out


def _training_data(c):
    folds = ["A", "B"] if c["fold"] == "AB" else [c["fold"]]
    R, F = [], []
    if c["data"] in ("R", "RF"):
        src = c.get("source", "p1")       # p1 | p2 | p12 (phase-2 in-family search); never held-out-family pools
        if src in ("p1", "p12"):
            R += [t for f in folds for t in load_repair("search", f)]
        if src in ("p2", "p12"):
            from protected.data2 import load_repair2
            R += [t for f in folds for t in load_repair2("search", f)]
    if c["data"] in ("F", "RF"):
        F = [r for f in folds for r in load_fde("search", f)]
        if c["fde_max_depth"] is not None:
            F = [r for r in F if r["depth"] <= c["fde_max_depth"]]
    return R, F


def _old_prompts(source, n, fold_exclude):
    """deterministic old-task prompts for retention / null-space (taken from the fold NOT used for training
    when possible, so the retention probe is disjoint from new-task data)."""
    fold = "B" if fold_exclude in ("A", "AB") else "A"
    if source == "repair":
        ts = sorted(load_repair("search", fold), key=lambda t: t["id"])[:n]
        return [(repair_prompt(t)[0], N_LET) for t in ts], ts
    rs = sorted(load_fde("search", fold), key=lambda r: r["id"])[:n]
    return [(fde_prompt(r)[0], 4) for r in rs], rs


# ------------------------------------------------------------------ exact retention projection (paper T11.7)
class NullSpace:
    def __init__(self, model, tok, prompts, tol):
        from peft.tuners.lora import LoraLayer
        self.mods = {n: m for n, m in model.named_modules() if isinstance(m, LoraLayer)}
        cap = {n: [] for n in self.mods}
        hs = []
        for n, m in self.mods.items():
            def hook(mod, args, n=n):
                cap[n].append(args[0].detach().reshape(-1, args[0].shape[-1]).float())
            hs.append(m.register_forward_pre_hook(hook))
        with torch.no_grad(), model.disable_adapter():
            for p, _ in prompts:
                ids = torch.tensor([tok.encode(p, add_special_tokens=False)], device="cuda")
                lm.parts(model)[0](input_ids=ids)
        for h in hs:
            h.remove()
        self.Q, self.rank = {}, {}
        for n, xs in cap.items():
            X = torch.cat(xs, 0)
            _, S, Vh = torch.linalg.svd(X, full_matrices=False)
            k = int((S > tol * S[0]).sum())
            self.Q[n] = Vh[:k].T.contiguous()          # [in, k] orthonormal basis of old activations
            self.rank[n] = (k, X.shape[1])
        self.hooks = []
        for n, m in self.mods.items():
            Q = self.Q[n]

            def pre(mod, args, Q=Q):
                x = args[0]
                xf = x.float()
                return ((xf - (xf @ Q) @ Q.T).to(x.dtype),) + tuple(args[1:])
            for a in m.lora_A.values():
                self.hooks.append(a.register_forward_pre_hook(pre))

    def fold_into_weights(self):
        """A <- A (I - Q Q^T) so the saved adapter is exact without hooks; then remove hooks."""
        with torch.no_grad():
            for n, m in self.mods.items():
                Q = self.Q[n]
                for a in m.lora_A.values():
                    W = a.weight.float()
                    a.weight.copy_((W - (W @ Q) @ Q.T).to(a.weight.dtype))
        for h in self.hooks:
            h.remove()
        self.hooks = []


# ------------------------------------------------------------------ losses
def train_labels(t, c):
    """certified repair set, or (negative control, label_shuffle=True) a fixed random set of the same size."""
    if not c.get("label_shuffle"):
        return t["valid"]
    import hashlib
    h = hashlib.sha256(("lab|" + t["id"]).encode()).hexdigest()
    return sorted(random.Random(int(h, 16)).sample(range(len(t["candidates"])), len(t["valid"])))


def _repair_rows(tasks, c, rng):
    prompts, valid_disp, orders = [], [], []
    for t in tasks:
        pc = dict(c["prompt"] or {})
        if c["shuffle_aug"]:
            pc.update(shuffle=True, shuffle_seed=rng.randrange(10 ** 9))
        p, order = repair_prompt(t, pc)
        prompts.append(p)
        orders.append(order)
        lab = set(train_labels(t, c))
        valid_disp.append([k for k, j in enumerate(order) if j in lab])
    return prompts, valid_disp, orders


_RL_STATS = {"kernel_calls": 0, "certified": 0.0}
_TEACHERS = {}


def _logq(logits, K):
    mask = torch.full_like(logits, float("-inf"))
    for b, k in enumerate(K):
        mask[b, :k] = 0.0
    return torch.log_softmax(logits + mask, dim=-1)


def repair_loss(model, tok, tasks, c, rng):
    prompts, vd, orders = _repair_rows(tasks, c, rng)
    ids = lm.encode(tok, prompts)
    logits = lm.option_logits(model, tok, ids, N_LET, list(range(len(ids))))
    if c.get("t64_mask"):
        # train the softmax over T6.4 survivors only (candidates true at the countermodel are provably not
        # repairs and are pruned at inference by the hybrid scorer), so capacity goes to ranking survivors
        from .evaluate import t64_prior
        M = torch.zeros_like(logits)
        for b, t in enumerate(tasks):
            pr = t64_prior(t)
            for k, j in enumerate(orders[b]):
                if pr[j] == 0:
                    M[b, k] = float("-inf")
        logits = logits + M
    lq = _logq(logits, [len(t["candidates"]) for t in tasks])
    terms = []
    for b, v in enumerate(vd):
        if c["loss"] == "validset":
            terms.append(-torch.logsumexp(lq[b, v], 0))
        elif c["loss"] == "first":
            terms.append(-lq[b, min(v)])
        elif c["loss"] == "uniform":
            terms.append(-lq[b, v].mean())
        elif c["loss"] == "reinforce":
            # paper D12.8 RL objective J = E[Y]: sample k candidates from q, the KERNEL checks only those samples
            # (reward 1 iff certified), REINFORCE with a leave-one-out baseline. Never sees the full set V.
            K = len(tasks[b]["candidates"])
            p = lq[b, :K].detach().exp()
            if c.get("rl_t64_sample", True):
                from .evaluate import t64_prior
                pr = t64_prior(tasks[b])
                surv = torch.tensor([float(pr[orders[b][k]]) for k in range(K)], device=p.device)
                p = p * surv
            p = p / p.sum()
            k_s = c.get("rl_k", 4)
            smp = torch.multinomial(p, k_s, replacement=True)
            vs = set(v)
            r = torch.tensor([1.0 if int(s) in vs else 0.0 for s in smp], device=p.device)
            base = (r.sum() - r) / max(1, k_s - 1)
            terms.append(-((r - base) * lq[b, smp]).mean())
            _RL_STATS["kernel_calls"] += k_s
            _RL_STATS["certified"] += float(r.sum())
        else:
            raise ValueError(c["loss"])
    loss = torch.stack(terms).mean()
    if c.get("distill"):
        # distillation from an out-of-fold statistical teacher (K2): cross-entropy H(p_teacher, q) in display order
        import re
        dcfg = c["distill"]
        # the out-of-fold teacher must match the training fold(s): teacher_<fold>.json
        path = re.sub(r"teacher_((?:p1|p2|p12)_)?(A|B|AB)\.json",
                      lambda m: f"teacher_{m.group(1) or ''}{c['fold']}.json", dcfg["path"])
        if path not in _TEACHERS:
            _TEACHERS[path] = json.loads(Path(path).read_text())
        T = _TEACHERS[path]
        dterms = []
        for b, t in enumerate(tasks):
            if t["id"] not in T:
                continue
            pt = T[t["id"]]
            K = len(t["candidates"])
            w = torch.tensor([pt[orders[b][k]] for k in range(K)], device=lq.device, dtype=lq.dtype)
            dterms.append(-(w * lq[b, :K].clamp(min=-1e4)).sum())
        if dterms:
            loss = loss + dcfg.get("weight", 1.0) * torch.stack(dterms).mean()
    if c.get("ar_weight", 0) > 0:
        # smooth-rank surrogate of ln(rank of the first certified repair) (Qin, Liu & Li 2010, "A general
        # approximation framework for direct optimization of IR measures"): soft max over V, sigmoid indicator for
        # each invalid candidate; by default only T6.4 survivors count (the others are pruned at inference)
        from .evaluate import t64_prior
        tau = c.get("ar_tau", 1.0)
        ar_terms = []
        for b, v in enumerate(vd):
            K = len(tasks[b]["candidates"])
            pr = t64_prior(tasks[b])
            vs = set(v)
            inval = [k for k in range(K) if k not in vs and (pr[orders[b][k]] == 1 or not c.get("ar_survivors_only", True))]
            if not inval:
                continue
            s = logits[b, :K]
            m = tau * torch.logsumexp(s[v] / tau, 0)
            ar_terms.append(torch.log1p(torch.sigmoid((s[inval] - m) / tau).sum()))
        if ar_terms:
            loss = loss + c["ar_weight"] * torch.stack(ar_terms).mean()
    cf = None
    if c["cf_weight"] > 0:
        pos = {t["id"]: b for b, t in enumerate(tasks)}
        cterms = []
        for b, t in enumerate(tasks):
            for pid in t.get("cf_disjoint", []):
                if pid in pos:
                    b2 = pos[pid]
                    other_valid = set(tasks[b2]["valid"])          # same candidate list (same P, Q)
                    disp = [k for k, j in enumerate(orders[b]) if j in other_valid]
                    mass = torch.logsumexp(lq[b, disp], 0).exp().clamp(max=1 - 1e-6)
                    cterms.append(-torch.log1p(-mass))
        if cterms:
            cf = torch.stack(cterms).mean()
            loss = loss + c["cf_weight"] * cf
    return loss, cf


def fde_loss(model, tok, recs, c):
    from protected import fde as F
    built = [fde_prompt(r, c["fde_prompt"]) for r in recs]
    ids = lm.encode(tok, [b[0] for b in built])
    logits = lm.option_logits(model, tok, ids, 4, list(range(len(ids))))
    lq = _logq(logits, [b[1] for b in built])
    y = [(F.EVAL_LABELS if r["kind"] == "eval" else F.ENTAIL_LABELS).index(r["label"]) for r in recs]
    if c.get("label_shuffle"):           # NEGATIVE CONTROL: a fixed random option per item
        import hashlib
        y = [int(hashlib.sha256(("flab|" + r["id"]).encode()).hexdigest(), 16) % b[1] for r, b in zip(recs, built)]
    return -torch.stack([lq[b, y[b]] for b in range(len(recs))]).mean()


# ------------------------------------------------------------------ main
def train(cfg: dict, out_dir: str, log=print) -> dict:
    from peft import LoraConfig, PeftModel, get_peft_model
    c = {**DEFAULTS, **(cfg or {})}
    t0 = time.time()
    offset = 0
    if c["init_adapter"]:
        sp = Path(c["init_adapter"]).parent / "train_state.json"
        if sp.exists():
            offset = json.loads(sp.read_text())["global_step"]
    random.seed(c["seed"] + offset)
    np.random.seed(c["seed"] + offset)
    torch.manual_seed(c["seed"] + offset)
    rng = random.Random(c["seed"] * 1000003 + offset)
    model, tok = lm.load(c["model"], base_adapter=c.get("base_adapter"), dtype=c.get("dtype", "bf16"))
    if c["init_adapter"]:
        model = PeftModel.from_pretrained(model, c["init_adapter"], is_trainable=True)
    else:
        model = get_peft_model(model, LoraConfig(r=c["r"], lora_alpha=c["alpha"], lora_dropout=c["dropout"],
                                                 target_modules=list(c["targets"]), task_type="CAUSAL_LM"))
    ns = None
    info = {"setup_s": None}
    if c["nullspace"]:
        old, _ = _old_prompts(c["nullspace"]["source"], c["nullspace"]["n_old"], c["fold"])
        ns = NullSpace(model, tok, old, c["nullspace"].get("tol", 1e-4))
        ranks = list(ns.rank.values())
        info["nullspace_rank"] = {"min_free": int(min(n - k for k, n in ranks)), "max_rank": int(max(k for k, _ in ranks)),
                                  "mean_frac_free": float(np.mean([(n - k) / n for k, n in ranks]))}
    ret = None
    if c["ret_weight"] > 0:
        ret_items, _ = _old_prompts(c["ret_source"], c["ret_n"], c["fold"])
        with torch.no_grad(), model.disable_adapter():
            ids = lm.encode(tok, [p for p, _ in ret_items])
            frozen = torch.cat([lm.option_logits(model, tok, ids, N_LET, [i]) for i in range(len(ids))], 0)
        ret = (ids, frozen, [n for _, n in ret_items])
    probe = None
    if c.get("retention_probe"):
        rp = c["retention_probe"]
        items, _ = _old_prompts(rp.get("source", "repair"), rp.get("n", 16), c["fold"])
        probe = [p for p, _ in items]
        model.eval()
        ref_logits = _probe_logits(model, tok, probe)
    model.train()
    R, F = _training_data(c)
    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=c["lr"], weight_decay=c["weight_decay"])
    if offset:
        op = Path(c["init_adapter"]).parent / "opt.pt"
        if op.exists():
            opt.load_state_dict(torch.load(op, map_location="cuda"))
    total = c.get("total_steps") or (offset + c["steps"])
    info["setup_s"] = round(time.time() - t0, 2)
    info["global_step_start"] = offset
    hist = []
    t1 = time.time()
    for step in range(c["steps"]):
        if time.time() - t1 > c["time_cap_s"]:
            break
        gs = offset + step
        lr = c["lr"] * min(1.0, (gs + 1) / max(1, c["warmup"]))
        if c["schedule"] == "cosine":
            lr *= 0.5 * (1 + math.cos(math.pi * min(gs, total) / total))
        for g in opt.param_groups:
            g["lr"] = lr
        n_f = 0
        if c["data"] == "F":
            n_f = c["batch"]
        elif c["data"] == "RF":
            n_f = sum(rng.random() < c["mix_f"] for _ in range(c["batch"]))
        n_r = c["batch"] - n_f
        loss = torch.zeros((), device="cuda")
        rec = {"step": step}
        if n_r:
            if c["cf_weight"] > 0:
                pool = [t for t in R if t.get("cf_disjoint")]
                byid = {t["id"]: t for t in R}
                half = rng.sample(pool, max(1, n_r // 2))
                batch = []
                for t in half:
                    batch.append(t)
                    partners = [byid[p] for p in t["cf_disjoint"] if p in byid]
                    if partners:
                        batch.append(rng.choice(partners))
                batch = batch[:n_r]
            else:
                batch = rng.sample(R, n_r)
            lr_, cf = repair_loss(model, tok, batch, c, rng)
            loss = loss + lr_ * (n_r / c["batch"])
            rec["repair"] = round(float(lr_), 4)
            if cf is not None:
                rec["cf"] = round(float(cf), 4)
        if n_f:
            lf = fde_loss(model, tok, rng.sample(F, n_f), c)
            loss = loss + lf * (n_f / c["batch"])
            rec["fde"] = round(float(lf), 4)
        if ret is not None:
            ids, frozen, nopt = ret
            rows = rng.sample(range(len(ids)), min(4, len(ids)))
            cur = lm.option_logits(model, tok, ids, N_LET, rows)
            K = [nopt[i] for i in rows]
            p0 = _logq(frozen[rows], K).exp()
            kl = (p0 * (_logq(frozen[rows], K).clamp(min=-1e4) - _logq(cur, K).clamp(min=-1e4))).sum(-1).mean()
            loss = loss + c["ret_weight"] * kl
            rec["ret_kl"] = round(float(kl), 5)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        rec["loss"] = round(float(loss), 4)
        hist.append(rec)
    if c["loss"] == "reinforce":
        info["rl"] = {"kernel_calls": _RL_STATS["kernel_calls"],
                      "certified_rate": _RL_STATS["certified"] / max(1, _RL_STATS["kernel_calls"])}
    info.update({"steps_done": len(hist), "train_s": round(time.time() - t1, 2), "hit_time_cap": len(hist) < c["steps"],
                 "loss_first10": float(np.mean([h["loss"] for h in hist[:10]])) if hist else None,
                 "loss_last10": float(np.mean([h["loss"] for h in hist[-10:]])) if hist else None})
    if ns is not None:
        ns.fold_into_weights()
    model.eval()
    if probe is not None:
        n_old = c["nullspace"]["n_old"] if c["nullspace"] else 0
        info["retention"] = _retention_stats(ref_logits, _probe_logits(model, tok, probe), n_old)
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    model.save_pretrained(str(out / "adapter"))
    torch.save(opt.state_dict(), out / "opt.pt")
    (out / "train_state.json").write_text(json.dumps({"global_step": offset + len(hist)}))
    info["global_step_end"] = offset + len(hist)
    (out / "train_cfg.json").write_text(json.dumps(c, indent=1))
    (out / "train_hist.json").write_text(json.dumps(hist))
    info["peak_mem_gb"] = round(torch.cuda.max_memory_allocated() / 1e9, 2)
    return {"model": model, "tok": tok, "info": info, "cfg": c}
