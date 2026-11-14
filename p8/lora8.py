"""Phase 8: LoRA training with checkpoints (resumable) on top of the lab's pure-PyTorch Qwen3 runtime (src/qwen5.py).

Same recipe as src/qwen5.train_lora (LoRA r on q,k,v,o,gate,up,down; alpha 2r; dropout 0.05; AdamW; warm-up then
cosine; grad-clip 1.0; token-mean cross-entropy on the target tokens), plus: length-sorted micro-batches, a
checkpoint every --ckpt steps (adapter, optimiser, step, RNG), resume, a stop on battery, and a held-out loss.
  python -m p8.lora8 --model Qwen3-4B --rows runs8/data/step_rows.json --dev runs8/data/step_rows_dev.json \
        --steps 1500 --batch 32 --out artifacts/phase8/step-4B-r0
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import time
from pathlib import Path

import torch
import torch.nn.functional as F

from p8 import common as K
from src.qwen5 import Qwen3


def encode_rows(m, rows):
    return [(m.encode(e["prompt"]), m.encode(" " + e["target"] + "\n")) for e in rows]


def batch_loss(m, part, n_tok):
    L = max(len(a) + len(b) for a, b in part)
    ids = torch.full((len(part), L), m.pad, dtype=torch.long, device="cuda")
    lab = torch.full((len(part), L), -100, dtype=torch.long, device="cuda")
    att = torch.zeros((len(part), L), dtype=torch.bool, device="cuda")
    for i, (a, b) in enumerate(part):
        x = a + b
        ids[i, :len(x)] = torch.tensor(x, device="cuda")
        lab[i, len(a):len(x)] = torch.tensor(b, device="cuda")
        att[i, :len(x)] = True
    pos = torch.arange(L, device="cuda")[None].expand(len(part), L)
    causal = torch.ones(L, L, dtype=torch.bool, device="cuda").tril()
    mask = (causal[None] & att[:, None, :]) | torch.eye(L, dtype=torch.bool, device="cuda")[None]
    h = m.hidden(ids, pos, mask[:, None], ckpt=True)[:, :-1]
    tgt = lab[:, 1:]
    sel = tgt != -100
    return F.cross_entropy(m.logits(h[sel]).float(), tgt[sel], reduction="sum") / n_tok


@torch.no_grad()
def dev_loss(m, enc, micro=16, limit=512):
    m.eval()
    tot, n = 0.0, 0
    enc = sorted(enc[:limit], key=lambda ab: len(ab[0]) + len(ab[1]))
    for s0 in range(0, len(enc), micro):
        part = enc[s0:s0 + micro]
        k = sum(len(b) for _, b in part)
        tot += float(batch_loss(m, part, 1))
        n += k
    m.train()
    return tot / max(n, 1)


def train(a):
    out = K.LAB / a.out
    out.mkdir(parents=True, exist_ok=True)
    rows = json.loads((K.LAB / a.rows).read_text())
    dev = json.loads((K.LAB / a.dev).read_text()) if a.dev else []
    torch.manual_seed(a.seed)
    rng = random.Random(a.seed)
    m = Qwen3(a.model, torch.bfloat16)
    m.add_lora(a.r, 2 * a.r, 0.05)
    m.train()
    params = [p for p in m.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=a.lr, weight_decay=0.0)
    enc = encode_rows(m, rows)
    enc_dev = encode_rows(m, dev)
    step0, hist = 0, []
    ck = out / "ckpt.pt"
    if ck.exists():
        st = torch.load(ck, map_location="cuda", weights_only=False)
        for p, v in zip(params, st["params"]):
            p.data.copy_(v)
        opt.load_state_dict(st["opt"])
        step0, hist = st["step"], st["hist"]
        rng.setstate(st["rng"])
        K.log(f"resumed from step {step0}")
    info0 = {"model": a.model, "r": a.r, "steps": a.steps, "batch": a.batch, "lr": a.lr, "seed": a.seed, "rows": a.rows,
             "rows_sha256": K.sha_file(K.LAB / a.rows), "n_rows": len(rows), "started": K.now()}
    (out / "train_cfg.json").write_text(json.dumps(info0, indent=1))
    t0 = time.time()
    for step in range(step0, a.steps):
        lr_t = a.lr * min(1.0, (step + 1) / 20) * (0.5 * (1 + math.cos(math.pi * step / a.steps)))
        for g in opt.param_groups:
            g["lr"] = lr_t
        batch = sorted(rng.sample(enc, min(a.batch, len(enc))), key=lambda ab: len(ab[0]) + len(ab[1]))
        n_tok = sum(len(b) for _, b in batch)
        lv = 0.0
        for s0 in range(0, len(batch), a.micro):
            loss = batch_loss(m, batch[s0:s0 + a.micro], n_tok)
            loss.backward()
            lv += float(loss.detach())
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append(lv)
        if (step + 1) % 25 == 0:
            K.log(json.dumps({"step": step + 1, "loss_last25": round(sum(hist[-25:]) / 25, 4), "secs": round(time.time() - t0, 1),
                              "vram_gb": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2)}))
        if (step + 1) % a.ckpt == 0 or step + 1 == a.steps:
            torch.save({"params": [p.detach() for p in params], "opt": opt.state_dict(), "step": step + 1, "hist": hist,
                        "rng": rng.getstate()}, ck)
            if enc_dev:
                K.log(json.dumps({"step": step + 1, "dev_loss": round(dev_loss(m, enc_dev), 4)}))
            if not K.on_ac():
                K.log("on battery: stopping (checkpoint written; resumable)")
                return 2
    st = m.lora_state()
    st["__meta__"] = {"r": a.r, "alpha": 2 * a.r, "model": a.model}
    torch.save(st, out / "lora.pt")
    info = dict(info0, finished=K.now(), seconds_this_run=round(time.time() - t0, 1), loss_first25=sum(hist[:25]) / max(1, min(25, len(hist))),
                loss_last25=sum(hist[-25:]) / max(1, min(25, len(hist))), dev_loss=dev_loss(m, enc_dev) if enc_dev else None,
                peak_vram_gb=round(torch.cuda.max_memory_allocated() / 2 ** 30, 2),
                lora_sha256=hashlib.sha256((out / "lora.pt").read_bytes()).hexdigest())
    (out / "train_info.json").write_text(json.dumps(info, indent=1))
    K.log(json.dumps(info))
    return 0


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
