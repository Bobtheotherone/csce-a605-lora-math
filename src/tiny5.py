"""Phase 5 arm L1: a character-level transformer trained FROM SCRATCH only on certified artifacts (its whole
training corpus is the stored JSON file; nothing else).  Sample format:  "<law>|<hint>\n".
"""
from __future__ import annotations

import hashlib
import json
import math
import time
from pathlib import Path

import torch
import torch.nn as nn
import torch.nn.functional as F

CHARS = "\n |=*()xyzwuvabcdefg"
STOI = {c: i for i, c in enumerate(CHARS)}
LAB = Path(__file__).resolve().parents[1]


class Block(nn.Module):
    def __init__(self, d, h, ctx):
        super().__init__()
        self.ln1, self.ln2 = nn.LayerNorm(d), nn.LayerNorm(d)
        self.attn = nn.MultiheadAttention(d, h, batch_first=True)
        self.mlp = nn.Sequential(nn.Linear(d, 4 * d), nn.GELU(), nn.Linear(4 * d, d))
        self.register_buffer("mask", torch.triu(torch.ones(ctx, ctx, dtype=torch.bool), 1), persistent=False)

    def forward(self, x):
        T = x.shape[1]
        h = self.ln1(x)
        a, _ = self.attn(h, h, h, attn_mask=self.mask[:T, :T], need_weights=False)
        x = x + a
        return x + self.mlp(self.ln2(x))


class Tiny(nn.Module):
    def __init__(self, d=256, layers=6, heads=8, ctx=160):
        super().__init__()
        self.ctx = ctx
        self.emb = nn.Embedding(len(CHARS), d)
        self.pos = nn.Embedding(ctx, d)
        self.blocks = nn.ModuleList([Block(d, heads, ctx) for _ in range(layers)])
        self.ln = nn.LayerNorm(d)
        self.head = nn.Linear(d, len(CHARS), bias=False)

    def forward(self, idx):
        T = idx.shape[1]
        x = self.emb(idx) + self.pos(torch.arange(T, device=idx.device))
        for b in self.blocks:
            x = b(x)
        return self.head(self.ln(x))


def encode(s):
    return [STOI[c] for c in s if c in STOI]


def train(data_path: Path, out_dir: Path, steps=3000, batch=128, lr=1e-3, seed=0, d=256, layers=6, log=print):
    rows = json.loads(Path(data_path).read_text())
    texts = [f"{r['law']}|{r['hint']}\n" for r in rows]
    torch.manual_seed(seed)
    model = Tiny(d=d, layers=layers).cuda()
    ctx = model.ctx
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=0.01)
    enc = [encode(t)[:ctx + 1] for t in texts]
    g = torch.Generator().manual_seed(seed)
    t0 = time.time()
    hist = []
    for step in range(steps):
        for gr in opt.param_groups:
            gr["lr"] = lr * min(1.0, (step + 1) / 100) * 0.5 * (1 + math.cos(math.pi * step / steps))
        idx = torch.randint(0, len(enc), (batch,), generator=g).tolist()
        L = max(len(enc[i]) for i in idx)
        x = torch.zeros((batch, L - 1), dtype=torch.long)
        y = torch.full((batch, L - 1), -100, dtype=torch.long)
        for j, i in enumerate(idx):
            e = enc[i]
            x[j, :len(e) - 1] = torch.tensor(e[:-1])
            bar = e.index(STOI["|"]) if STOI["|"] in e else 0
            tgt = torch.tensor(e[1:])
            tgt[:bar] = -100                       # loss on the hint only (the law is the prompt)
            y[j, :len(e) - 1] = tgt
        x, y = x.cuda(), y.cuda()
        loss = F.cross_entropy(model(x).reshape(-1, len(CHARS)), y.reshape(-1), ignore_index=-100)
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        hist.append(float(loss))
        if (step + 1) % 500 == 0:
            log(json.dumps({"step": step + 1, "loss": round(sum(hist[-100:]) / 100, 4), "s": round(time.time() - t0)}))
    out_dir.mkdir(parents=True, exist_ok=True)
    torch.save({"state": model.state_dict(), "d": d, "layers": layers}, out_dir / "tiny.pt")
    sha = hashlib.sha256(Path(data_path).read_bytes()).hexdigest()
    info = {"steps": steps, "n_rows": len(rows), "data_sha256": sha, "params": sum(p.numel() for p in model.parameters()),
            "loss_last100": sum(hist[-100:]) / min(100, len(hist)), "seconds": round(time.time() - t0, 1)}
    (out_dir / "train_info.json").write_text(json.dumps(info, indent=1))
    log(json.dumps(info))
    return info


_CACHE = {}


def _load(path):
    if path not in _CACHE:
        ck = torch.load(LAB / path / "tiny.pt", map_location="cuda")
        m = Tiny(d=ck["d"], layers=ck["layers"]).cuda()
        m.load_state_dict(ck["state"])
        m.eval()
        _CACHE[path] = m
    return _CACHE[path]


@torch.no_grad()
def sample(model, prefix: str, n: int, T=1.0, max_new=60, seed=0):
    g = torch.Generator(device="cuda").manual_seed(seed)
    p = encode(prefix)[-(model.ctx - max_new):]
    x = torch.tensor([p] * n, device="cuda")
    out = [[] for _ in range(n)]
    done = torch.zeros(n, dtype=torch.bool, device="cuda")
    for _ in range(max_new):
        logits = model(x[:, -model.ctx:])[:, -1, :].float() / T
        nxt = torch.multinomial(logits.softmax(-1), 1, generator=g).squeeze(1)
        for i in range(n):
            if not done[i]:
                c = CHARS[int(nxt[i])]
                if c == "\n":
                    done[i] = True
                else:
                    out[i].append(c)
        if bool(done.all()):
            break
        x = torch.cat([x, nxt[:, None]], 1)
    return ["".join(o) for o in out]


def propose(spec, laws, k):
    from src.discover5 import parse_hint, _distinct
    from protected.phase5.terms5 import show_law
    model = _load(spec["path"])
    over = int(spec.get("oversample", 2))
    out, rates = {}, {}
    for key, law in laws.items():
        seed = int(hashlib.sha256((str(spec.get("seed", 0)) + key).encode()).hexdigest()[:8], 16)
        texts = sample(model, show_law(law) + "|", k * over, T=float(spec.get("temperature", 1.0)), seed=seed)
        hs = [parse_hint(t) for t in texts]
        rates[key] = sum(h is not None for h in hs) / max(1, len(hs))
        out[key] = _distinct(hs, k)
    return out, rates
