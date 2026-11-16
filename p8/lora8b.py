"""Phase 8: LoRA training with checkpoints (AUDITED COPY of p8/lora8.py, agent arm-audit, 2026-11-13).

Same recipe as p8/lora8.py (LoRA r on q,k,v,o,gate,up,down; alpha 2r; dropout 0.05; AdamW; warm-up then cosine;
grad-clip 1.0; token-mean cross-entropy on the target tokens; length-sorted micro-batches; a checkpoint every --ckpt
steps; resume; a stop on battery; a held-out loss).
  python -m p8.lora8b --model Qwen3-4B --rows runs8/data/step_rows.json --dev runs8/data/step_rows_dev.json \
        --steps 1500 --batch 32 --out artifacts/phase8/step-4B-r0

Changes against p8/lora8.py (each marked "# FIX n"; reasons in runs8/agents/arm-audit/REPORT.md):
  1 the checkpoint and lora.pt are written atomically (temporary file, then os.replace)
  2 the checkpoint stores the torch RNG state (CPU and CUDA) and a resume restores it: the dropout masks of a
    resumed run continue instead of replaying those of step 1 onwards
  3 the checkpoint stores the settings; a resume with other frozen settings (steps, lr, batch, rows, ...) is refused
  4 the power check runs every 10 steps (was: only at checkpoints) and writes a checkpoint before stopping
  5 a non-finite loss stops the run and keeps the last good checkpoint (was: the adapter was overwritten by NaN)
  6 training time and the held-out losses are carried across resumes; train_cfg.json keeps the first start time
  7 the training loop is the function fit(), which takes the device from the model, so it can be unit-tested on
    CPU with a small module; src.qwen5 is imported only in train()
  8 dev_loss restores the mode the model was in
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import random
import time
from pathlib import Path

import torch
import torch.nn.functional as F

from p8 import common as K

FROZEN = ("model", "r", "steps", "batch", "lr", "seed", "rows_sha256", "n_rows")    # FIX 3
WARMUP = 20


def encode_rows(m, rows):
    return [(m.encode(e["prompt"]), m.encode(" " + e["target"] + "\n")) for e in rows]


def batch_loss(m, part, n_tok):
    dev = next(m.parameters()).device                                        # FIX 7 (was the literal "cuda")
    L = max(len(a) + len(b) for a, b in part)
    ids = torch.full((len(part), L), m.pad, dtype=torch.long, device=dev)
    lab = torch.full((len(part), L), -100, dtype=torch.long, device=dev)
    att = torch.zeros((len(part), L), dtype=torch.bool, device=dev)
    for i, (a, b) in enumerate(part):
        x = a + b
        ids[i, :len(x)] = torch.tensor(x, device=dev)
        lab[i, len(a):len(x)] = torch.tensor(b, device=dev)
        att[i, :len(x)] = True
    pos = torch.arange(L, device=dev)[None].expand(len(part), L)
    causal = torch.ones(L, L, dtype=torch.bool, device=dev).tril()
    mask = (causal[None] & att[:, None, :]) | torch.eye(L, dtype=torch.bool, device=dev)[None]
    h = m.hidden(ids, pos, mask[:, None], ckpt=True)[:, :-1]
    tgt = lab[:, 1:]
    sel = tgt != -100
    return F.cross_entropy(m.logits(h[sel]).float(), tgt[sel], reduction="sum") / n_tok


@torch.no_grad()
def dev_loss(m, enc, micro=16, limit=512):
    """token-mean cross-entropy on the first `limit` held-out rows (no dropout, no gradient)."""
    was = m.training                                                         # FIX 8
    m.eval()
    tot, n = 0.0, 0
    enc = sorted(enc[:limit], key=lambda ab: len(ab[0]) + len(ab[1]))
    for s0 in range(0, len(enc), micro):
        part = enc[s0:s0 + micro]
        k = sum(len(b) for _, b in part)
        tot += float(batch_loss(m, part, 1))
        n += k
    m.train(was)
    return tot / max(n, 1)


def lr_at(step: int, steps: int, lr: float, warm: int = WARMUP) -> float:
    """learning rate of 0-based step `step`: linear warm-up over `warm` steps times a cosine to zero at `steps`.
    A function of the step only, so a resume continues the schedule exactly (if --steps is unchanged: FIX 3)."""
    return lr * min(1.0, (step + 1) / warm) * (0.5 * (1 + math.cos(math.pi * step / steps)))


def torch_rng_state(device) -> dict:                                         # FIX 2
    st = {"cpu": torch.get_rng_state()}
    if device.type == "cuda":
        st["cuda"] = torch.cuda.get_rng_state_all()
    return st


def set_torch_rng_state(st: dict, device):
    torch.set_rng_state(st["cpu"].cpu())
    if device.type == "cuda" and "cuda" in st:
        try:
            torch.cuda.set_rng_state_all([x.cpu() for x in st["cuda"]])
        except Exception as e:                                               # never lose a resume over this
            K.log(f"warning: the CUDA RNG state was not restored ({type(e).__name__}: {e}); dropout masks will differ")


def save_ckpt(ck: Path, params, opt, step, hist, rng, device, **extra):
    tmp = ck.with_name(ck.name + ".tmp")                                     # FIX 1
    torch.save({"params": [p.detach() for p in params], "opt": opt.state_dict(), "step": step, "hist": hist,
                "rng": rng.getstate(), "torch_rng": torch_rng_state(device), **extra}, tmp)
    os.replace(tmp, ck)


def fit(m, enc, enc_dev, a, out: Path, cfg: dict, on_ac=None, power_every=10, restore_torch_rng=True, log=None):
    """the training loop.  m: a module in train mode with LoRA parameters (requires_grad), .hidden, .logits, .pad,
    .lora_state().  a: steps, batch, micro, lr, seed, ckpt, r, model.  Returns (exit code, info):
    0 finished (lora.pt and train_info.json written), 2 stopped on battery (checkpoint written), 3 non-finite loss."""
    on_ac = on_ac or K.on_ac
    log = log or K.log
    device = next(m.parameters()).device
    cuda = device.type == "cuda"
    params = [p for p in m.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=a.lr, weight_decay=0.0)
    rng = random.Random(a.seed)
    step0, hist, dev_hist, elapsed0, resumes = 0, [], [], 0.0, 0
    ck = out / "ckpt.pt"
    if ck.exists():
        st = torch.load(ck, map_location=device, weights_only=False)
        old = st.get("cfg") or {}
        diff = {k: [old[k], cfg.get(k)] for k in FROZEN if k in old and old[k] != cfg.get(k)}
        if diff:                                                             # FIX 3
            raise ValueError(f"the checkpoint {ck} was written with other settings (old, new): {json.dumps(diff)}")
        if len(st["params"]) != len(params) or any(v.shape != p.shape for p, v in zip(params, st["params"])):
            raise ValueError(f"the checkpoint {ck} does not fit this model's LoRA parameters")
        for p, v in zip(params, st["params"]):
            p.data.copy_(v)
        opt.load_state_dict(st["opt"])
        step0, hist = int(st["step"]), list(st["hist"])
        rng.setstate(st["rng"])
        dev_hist, elapsed0 = list(st.get("dev_hist", [])), float(st.get("elapsed", 0.0))     # FIX 6
        resumes = int(st.get("resumes", 0)) + 1
        if restore_torch_rng and "torch_rng" in st:                          # FIX 2
            set_torch_rng_state(st["torch_rng"], device)
        log(f"resumed from step {step0}")
    t0 = time.time()

    def checkpoint(step_done):
        save_ckpt(ck, params, opt, step_done, hist, rng, device, cfg=cfg, dev_hist=dev_hist,
                  elapsed=elapsed0 + time.time() - t0, resumes=resumes)

    for step in range(step0, a.steps):
        lr_t = lr_at(step, a.steps, a.lr)
        for g in opt.param_groups:
            g["lr"] = lr_t
        batch = sorted(rng.sample(enc, min(a.batch, len(enc))), key=lambda ab: len(ab[0]) + len(ab[1]))
        n_tok = sum(len(b) for _, b in batch)
        lv = 0.0
        for s0 in range(0, len(batch), a.micro):
            loss = batch_loss(m, batch[s0:s0 + a.micro], n_tok)
            loss.backward()
            lv += float(loss.detach())
        if not math.isfinite(lv):                                            # FIX 5
            opt.zero_grad(set_to_none=True)
            log(f"non-finite loss at step {step + 1}: stopped; the last checkpoint is kept (resume with a lower --lr)")
            return 3, {"step": step, "hist": hist}
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append(lv)
        if (step + 1) % 25 == 0:
            rec = {"step": step + 1, "loss_last25": round(sum(hist[-25:]) / 25, 4), "lr": lr_t,
                   "secs": round(elapsed0 + time.time() - t0, 1)}
            if cuda:
                rec["vram_gb"] = round(torch.cuda.max_memory_allocated() / 2 ** 30, 2)
            log(json.dumps(rec))
        off = (step + 1) % power_every == 0 and not on_ac()                  # FIX 4
        if (step + 1) % a.ckpt == 0 or step + 1 == a.steps or off:
            if enc_dev and not off:
                try:
                    dev_hist.append([step + 1, round(dev_loss(m, enc_dev), 4)])
                    log(json.dumps({"step": step + 1, "dev_loss": dev_hist[-1][1]}))
                except RuntimeError as e:                                    # e.g. out of memory: keep training
                    log(f"dev loss failed at step {step + 1}: {type(e).__name__}: {str(e)[:200]}")
            checkpoint(step + 1)
        if off:
            log("on battery: stopping (checkpoint written; resumable)")
            return 2, {"step": step + 1, "hist": hist}
    st = m.lora_state()
    st["__meta__"] = {"r": a.r, "alpha": 2 * a.r, "model": a.model}
    tmp = out / "lora.pt.tmp"                                                # FIX 1
    torch.save(st, tmp)
    os.replace(tmp, out / "lora.pt")
    n = max(1, min(25, len(hist)))
    info = dict(cfg, finished=K.now(), seconds_this_run=round(time.time() - t0, 1),
                seconds_total=round(elapsed0 + time.time() - t0, 1), resumes=resumes, steps_done=len(hist),
                loss_first25=sum(hist[:25]) / n, loss_last25=sum(hist[-25:]) / n,
                dev_loss=dev_hist[-1][1] if dev_hist else None, dev_hist=dev_hist,
                peak_vram_gb=round(torch.cuda.max_memory_allocated() / 2 ** 30, 2) if cuda else None,
                lora_sha256=hashlib.sha256((out / "lora.pt").read_bytes()).hexdigest())
    (out / "train_info.json").write_text(json.dumps(info, indent=1))
    log(json.dumps(info))
    return 0, info


def train(a):
    from src.qwen5 import Qwen3                                              # FIX 7: only the real run needs it
    out = K.LAB / a.out
    out.mkdir(parents=True, exist_ok=True)
    rows = json.loads((K.LAB / a.rows).read_text())
    dev = json.loads((K.LAB / a.dev).read_text()) if a.dev else []
    torch.manual_seed(a.seed)
    m = Qwen3(a.model, torch.bfloat16)
    m.add_lora(a.r, 2 * a.r, 0.05)
    m.train()
    enc = encode_rows(m, rows)
    enc_dev = encode_rows(m, dev)
    cfg = {"model": a.model, "r": a.r, "steps": a.steps, "batch": a.batch, "micro": a.micro, "lr": a.lr, "seed": a.seed,
           "rows": a.rows, "rows_sha256": K.sha_file(K.LAB / a.rows), "n_rows": len(rows), "dev": a.dev,
           "dev_sha256": K.sha_file(K.LAB / a.dev) if a.dev else None, "n_dev": len(dev), "warmup": WARMUP,
           "code_sha256": K.sha_file(Path(__file__))}
    cf = out / "train_cfg.json"                                              # FIX 6: keep the first start time
    prev = json.loads(cf.read_text()) if cf.exists() else {}
    info0 = dict(cfg, started=prev.get("started", K.now()),
                 restarts=prev.get("restarts", []) + ([K.now()] if prev else []))
    cf.write_text(json.dumps(info0, indent=1))
    code, _ = fit(m, enc, enc_dev, a, out, dict(cfg, started=info0["started"]))
    return code


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", default="Qwen3-4B")
    ap.add_argument("--rows", default="runs8/data/step_rows.json")
    ap.add_argument("--dev", default="runs8/data/step_rows_dev.json")
    ap.add_argument("--out", required=True)
    ap.add_argument("--r", type=int, default=32)
    ap.add_argument("--steps", type=int, default=1500)
    ap.add_argument("--batch", type=int, default=32)
    ap.add_argument("--micro", type=int, default=16)
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--ckpt", type=int, default=100)
    a = ap.parse_args(argv)
    if not K.on_ac():
        K.log("on battery: not starting")
        return 2
    return train(a)


if __name__ == "__main__":
    import sys
    sys.exit(main())
