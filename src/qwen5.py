"""Phase 5 pure-PyTorch Qwen3 runtime: inference (shared-prefill sampling with a token mask) and LoRA SFT.

Why: since 2026-11-09 ~02:25 Windows Application Control blocks several native extensions in the lab venv (regex,
scipy's pythran module, z3), so `transformers`/`peft` no longer import.  torch, safetensors and tokenizers load, and
this module implements the Qwen3 decoder with them only (architecture as in the model's config.json:
RMSNorm, q/k RMSNorm per head, rotary embeddings theta 1e6 (rotate-half), grouped-query attention, SwiGLU MLP, tied
embeddings).  No system setting is changed and no blocked file is loaded.
Sampling: logits (+ token mask) / T, then top-p (HF TopP semantics), multinomial; prefill once per prompt and share
its KV cache among the prompt's n samples; sequences stop at a token containing a newline or at EOS.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import torch
import torch.nn as nn
import torch.nn.functional as F
import torch.utils.checkpoint
from safetensors.torch import load_file
from tokenizers import Tokenizer

import os

MODELS = Path(os.environ.get("MDLAB_MODELS", r"C:\Users\dimen\mdtools\models"))    # 2026-11-17: other machines set MDLAB_MODELS
ROCM = getattr(torch.version, "hip", None) is not None
if ROCM:
    # AMD ROCm (measured on gfx1151, torch 2.13.0+rocm10.0.0): the flash and memory-efficient kernels of
    # scaled_dot_product_attention fail with hipErrorInvalidValue; the math kernel is the one that works.
    torch.backends.cuda.enable_flash_sdp(False)
    torch.backends.cuda.enable_mem_efficient_sdp(False)
    torch.backends.cuda.enable_math_sdp(True)


# ------------------------------------------------------------------ model
class Lin(nn.Module):
    def __init__(self, w: torch.Tensor):
        super().__init__()
        self.weight = nn.Parameter(w, requires_grad=False)
        self.A = None
        self.B = None
        self.scale = 0.0
        self.drop = 0.0

    def add_lora(self, r: int, alpha: float, dropout: float = 0.05):
        out_f, in_f = self.weight.shape
        A = torch.empty(r, in_f, device=self.weight.device, dtype=torch.float32)
        nn.init.kaiming_uniform_(A, a=math.sqrt(5))
        self.A = nn.Parameter(A)
        self.B = nn.Parameter(torch.zeros(out_f, r, device=self.weight.device, dtype=torch.float32))
        self.scale = alpha / r
        self.drop = dropout

    def forward(self, x):
        y = F.linear(x, self.weight)
        if self.A is not None:
            h = F.dropout(x.float(), self.drop, self.training)
            y = y + (F.linear(F.linear(h, self.A), self.B) * self.scale).to(y.dtype)
        return y

    @torch.no_grad()
    def merge(self):
        if self.A is not None:
            self.weight.data += (self.B @ self.A * self.scale).to(self.weight.dtype)
            self.A = self.B = None


def rmsnorm(x, w, eps):
    dt = x.dtype
    h = x.float()
    h = h * torch.rsqrt(h.pow(2).mean(-1, keepdim=True) + eps)
    return w * h.to(dt)


def rotate_half(x):
    h = x.shape[-1] // 2
    return torch.cat((-x[..., h:], x[..., :h]), dim=-1)


class Layer(nn.Module):
    def __init__(self, cfg, W, i, dt):
        super().__init__()
        p = f"model.layers.{i}."
        g = lambda k: W[p + k].to("cuda", dt)
        self.q, self.k, self.v, self.o = (Lin(g(f"self_attn.{n}_proj.weight")) for n in "qkvo")
        self.gate, self.up, self.down = (Lin(g(f"mlp.{n}_proj.weight")) for n in ("gate", "up", "down"))
        self.qn = nn.Parameter(g("self_attn.q_norm.weight"), requires_grad=False)
        self.kn = nn.Parameter(g("self_attn.k_norm.weight"), requires_grad=False)
        self.ln1 = nn.Parameter(g("input_layernorm.weight"), requires_grad=False)
        self.ln2 = nn.Parameter(g("post_attention_layernorm.weight"), requires_grad=False)
        self.nh, self.nkv, self.hd, self.eps = cfg["num_attention_heads"], cfg["num_key_value_heads"], cfg["head_dim"], \
            cfg["rms_norm_eps"]

    def forward(self, x, cos, sin, mask, cache=None, cache_pos=None):
        B, T, _ = x.shape
        h = rmsnorm(x, self.ln1, self.eps)
        q = rmsnorm(self.q(h).view(B, T, self.nh, self.hd), self.qn, self.eps).transpose(1, 2)
        k = rmsnorm(self.k(h).view(B, T, self.nkv, self.hd), self.kn, self.eps).transpose(1, 2)
        v = self.v(h).view(B, T, self.nkv, self.hd).transpose(1, 2)
        q = q * cos + rotate_half(q) * sin
        k = k * cos + rotate_half(k) * sin
        if cache is not None:
            K, V = cache
            K[:, :, cache_pos:cache_pos + T] = k
            V[:, :, cache_pos:cache_pos + T] = v
            k, v = K[:, :, :cache_pos + T], V[:, :, :cache_pos + T]
        a = F.scaled_dot_product_attention(q, k, v, attn_mask=mask, enable_gqa=True)
        x = x + self.o(a.transpose(1, 2).reshape(B, T, self.nh * self.hd))
        h = rmsnorm(x, self.ln2, self.eps)
        return x + self.down(F.silu(self.gate(h)) * self.up(h))


class Qwen3(nn.Module):
    def __init__(self, name="Qwen3-4B", dtype=torch.float16):
        super().__init__()
        d = MODELS / name
        self.cfg = cfg = json.loads((d / "config.json").read_text())
        W = {}
        for f in sorted(d.glob("*.safetensors")):
            W.update(load_file(str(f), device="cpu"))
        self.dt = dtype
        self.emb = nn.Parameter(W["model.embed_tokens.weight"].to("cuda", dtype), requires_grad=False)
        self.layers = nn.ModuleList([Layer(cfg, W, i, dtype) for i in range(cfg["num_hidden_layers"])])
        self.norm = nn.Parameter(W["model.norm.weight"].to("cuda", dtype), requires_grad=False)
        self.lm = self.emb if cfg.get("tie_word_embeddings") else nn.Parameter(
            W["lm_head.weight"].to("cuda", dtype), requires_grad=False)
        del W
        torch.cuda.empty_cache()
        hd = cfg["head_dim"]
        self.inv_freq = 1.0 / (cfg["rope_theta"] ** (torch.arange(0, hd, 2, device="cuda").float() / hd))
        self.tok = Tokenizer.from_file(str(d / "tokenizer.json"))
        gc = json.loads((d / "generation_config.json").read_text())
        eos = gc["eos_token_id"]
        self.eos = eos if isinstance(eos, list) else [eos]
        self.pad = gc.get("pad_token_id", self.eos[-1])

    def rope(self, pos):                       # pos: [B, T] int
        f = pos.float()[..., None] * self.inv_freq      # [B, T, hd/2]
        e = torch.cat((f, f), dim=-1)
        return e.cos().to(self.dt)[:, None], e.sin().to(self.dt)[:, None]   # [B, 1, T, hd]

    def hidden(self, ids, pos, mask, caches=None, cache_pos=0, ckpt=False):
        x = F.embedding(ids, self.emb)
        cos, sin = self.rope(pos)
        for i, L in enumerate(self.layers):
            c = None if caches is None else caches[i]
            if ckpt and self.training:
                x = torch.utils.checkpoint.checkpoint(L, x, cos, sin, mask, use_reentrant=False)
            else:
                x = L(x, cos, sin, mask, c, cache_pos)
        return rmsnorm(x, self.norm, self.cfg["rms_norm_eps"])

    def logits(self, h):
        return F.linear(h, self.lm)

    def lora_modules(self):
        for L in self.layers:
            yield from (L.q, L.k, L.v, L.o, L.gate, L.up, L.down)

    def add_lora(self, r=32, alpha=64, dropout=0.05):
        for m in self.lora_modules():
            m.add_lora(r, alpha, dropout)

    def lora_state(self):
        return {f"{i}.{j}.{n}": getattr(m, n).detach().cpu() for i, L in enumerate(self.layers)
                for j, m in enumerate((L.q, L.k, L.v, L.o, L.gate, L.up, L.down)) for n in ("A", "B")}

    def load_lora(self, path: Path):
        st = torch.load(path, map_location="cuda")
        meta = st.pop("__meta__")
        for i, L in enumerate(self.layers):
            for j, m in enumerate((L.q, L.k, L.v, L.o, L.gate, L.up, L.down)):
                m.A = nn.Parameter(st[f"{i}.{j}.A"].float(), requires_grad=False)
                m.B = nn.Parameter(st[f"{i}.{j}.B"].float(), requires_grad=False)
                m.scale = meta["alpha"] / meta["r"]
                m.merge()

    def encode(self, s: str):
        return self.tok.encode(s, add_special_tokens=False).ids


_RT = {}


def load(name="Qwen3-4B", adapter=None):
    """fp16 weights, fp16 GEMM accumulation (phase-4 fastest mode), optional merged LoRA (cached)."""
    try:
        torch.backends.cuda.matmul.allow_fp16_accumulation = True
    except Exception:                                   # not every build has this switch (ROCm)
        pass
    key = (name, adapter)
    if key not in _RT:
        _RT.clear()
        torch.cuda.empty_cache()
        m = Qwen3(name, torch.float16)
        if adapter:
            m.load_lora(Path(adapter) / "lora.pt")
        m.eval()
        _RT[key] = m
    return _RT[key]


# ------------------------------------------------------------------ sampling
_MASKS = {}


def token_tables(m: Qwen3, alphabet: set):
    key = (id(m.tok), "".join(sorted(alphabet)))
    if key not in _MASKS:
        V = m.lm.shape[0]
        allow = torch.full((V,), float("-inf"), device="cuda")
        stop = []
        for i in range(m.tok.get_vocab_size()):
            s = m.tok.decode([i], skip_special_tokens=False)
            if "\n" in s:
                stop.append(i)
                if set(s.replace("\n", "").replace("\r", "")) <= alphabet:   # a line end, no foreign characters
                    allow[i] = 0.0
            elif s and set(s) <= alphabet:
                allow[i] = 0.0
        for e in m.eos:
            allow[e] = 0.0
            stop.append(e)
        _MASKS[key] = (allow, torch.tensor(sorted(set(stop)), device="cuda"))
    return _MASKS[key]


@torch.no_grad()
def generate(m: Qwen3, prompts, n, T=0.9, top_p=0.95, max_new=48, seed=0, alphabet=None, budget=40_000,
             max_prompts=None):
    """n samples per prompt; returns list (per prompt) of n decoded strings (first line only is meaningful)."""
    allow, stop = token_tables(m, alphabet or set())
    if alphabet is None:
        allow = torch.zeros_like(allow)
    # 2026-11-16 (runtime-review P1): with an alphabet mask, sort and sample over the allowed token columns only.  The
    # other tokens have probability exactly 0 (allow = -inf), so the distribution is the same; a step no longer sorts
    # the whole vocabulary for every sequence.
    cols = torch.nonzero(allow == 0.0).squeeze(1) if alphabet is not None else None
    enc = [m.encode(p) for p in prompts]
    # 09:10 (phase 6): work units = (prompt, number of samples); a prompt whose n samples exceed the token budget is
    # split into several units (each re-prefills the prompt), so any n fits in memory (n = 1024 ran out of memory).
    units = []
    for i, x in enumerate(enc):
        cap = max(1, budget // (len(x) + max_new))
        left = n
        while left > 0:
            units.append((i, min(cap, left)))
            left -= min(cap, left)
    results = [[] for _ in prompts]
    s = 0
    while s < len(units):
        e = s + 1
        while e < len(units) and (max_prompts is None or e - s < max_prompts) and \
                sum(c for _, c in units[s:e + 1]) * (max(len(enc[i]) for i, _ in units[s:e + 1]) + max_new) <= budget:
            e += 1
        cu = units[s:e]
        chunk = [enc[i] for i, _ in cu]
        counts = torch.tensor([c for _, c in cu], device="cuda")
        P, Lp = len(chunk), max(len(x) for x in chunk)
        ids = torch.full((P, Lp), m.pad, dtype=torch.long, device="cuda")
        att = torch.zeros((P, Lp), dtype=torch.bool, device="cuda")
        for i, x in enumerate(chunk):
            ids[i, Lp - len(x):] = torch.tensor(x, device="cuda")
            att[i, Lp - len(x):] = True
        pos = (att.long().cumsum(-1) - 1).clamp(min=0)
        causal = torch.ones(Lp, Lp, dtype=torch.bool, device="cuda").tril()
        mask = (causal[None] & att[:, None, :]) | torch.eye(Lp, dtype=torch.bool, device="cuda")[None]
        nkv, hd, Ltot = m.cfg["num_key_value_heads"], m.cfg["head_dim"], Lp + max_new
        caches = [(torch.empty(P, nkv, Ltot, hd, dtype=m.dt, device="cuda"),
                   torch.empty(P, nkv, Ltot, hd, dtype=m.dt, device="cuda")) for _ in m.layers]
        h = m.hidden(ids, pos, mask[:, None], caches, 0)
        logits = m.logits(h[:, -1]).float()
        B = int(counts.sum())
        caches = [(K.repeat_interleave(counts, 0), V.repeat_interleave(counts, 0)) for K, V in caches]
        keymask = torch.zeros((B, Ltot), dtype=torch.bool, device="cuda")
        keymask[:, :Lp] = att.repeat_interleave(counts, 0)
        logits = logits.repeat_interleave(counts, 0)
        last = pos[:, -1:].repeat_interleave(counts, 0)
        gen = torch.Generator(device="cuda").manual_seed(int(seed) * 1_000_003 + s)
        done = torch.zeros(B, dtype=torch.bool, device="cuda")
        toks = []
        for t in range(max_new):
            if cols is not None:
                cc = cols[cols < logits.shape[-1]]
                sc = logits[:, cc] / T
            else:
                sc = (logits + allow[: logits.shape[-1]]) / T
            if top_p < 1.0:
                sl, si = torch.sort(sc, descending=False)
                cp = sl.softmax(-1).cumsum(-1)
                rm = cp <= (1 - top_p)
                rm[..., -1:] = False
                sc = sc.masked_fill(rm.scatter(1, si, rm), float("-inf"))
            nxt = torch.multinomial(sc.softmax(-1), 1, generator=gen).squeeze(1)
            if cols is not None:
                nxt = cc[nxt]
            nxt = torch.where(done, torch.full_like(nxt, m.pad), nxt)
            toks.append(nxt)
            done |= torch.isin(nxt, stop)
            if bool(done.all()) or t == max_new - 1:
                break
            keymask[:, Lp + t] = True
            last = last + 1
            h = m.hidden(nxt[:, None], last, keymask[:, None, None, :Lp + t + 1], caches, Lp + t)
            logits = m.logits(h[:, -1]).float()
        tk = torch.stack(toks, 1).tolist()
        row = 0
        for (pi, c) in cu:
            for r in range(c):
                results[pi].append(m.tok.decode([x for x in tk[row + r] if x != m.pad], skip_special_tokens=True))
            row += c
        del caches, h, logits, keymask
        if torch.cuda.memory_reserved() > 0.70 * torch.cuda.get_device_properties(0).total_memory:
            torch.cuda.empty_cache()
        s = e
    return results


# ------------------------------------------------------------------ LoRA SFT
def train_lora(examples, out_dir: Path, name="Qwen3-4B", r=32, steps=300, lr=2e-4, batch=16, micro=4, seed=0,
               log=print):
    """Same recipe as src/train3.train_lora (phase 3/4): LoRA r on q,k,v,o,gate,up,down, alpha 2r, dropout 0.05,
    AdamW, 10-step warm-up then cosine, grad-clip 1.0, loss = token-mean cross-entropy on the target tokens only."""
    import random
    torch.manual_seed(seed)
    rng = random.Random(seed)
    m = Qwen3(name, torch.bfloat16)
    m.add_lora(r, 2 * r, 0.05)
    m.train()
    params = [p for p in m.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=0.0)
    enc = [(m.encode(e["prompt"]), m.encode(" " + e["target"] + "\n")) for e in examples]
    t0, hist = time.time(), []
    for step in range(steps):
        lr_t = lr * min(1.0, (step + 1) / 10) * (0.5 * (1 + math.cos(math.pi * step / steps)))
        for g in opt.param_groups:
            g["lr"] = lr_t
        rows = rng.sample(enc, min(batch, len(enc)))
        n_tok = sum(len(b) for _, b in rows)
        lv = 0.0
        for s0 in range(0, len(rows), micro):
            part = rows[s0:s0 + micro]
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
            loss = F.cross_entropy(m.logits(h[sel]).float(), tgt[sel], reduction="sum") / n_tok
            loss.backward()
            lv += float(loss.detach())
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append(lv)
        if (step + 1) % 25 == 0:
            log(json.dumps({"step": step + 1, "loss_last25": round(sum(hist[-25:]) / 25, 4),
                            "seconds": round(time.time() - t0, 1)}))
    out_dir.mkdir(parents=True, exist_ok=True)
    st = m.lora_state()
    st["__meta__"] = {"r": r, "alpha": 2 * r, "model": name}
    torch.save(st, out_dir / "lora.pt")
    info = {"steps": steps, "r": r, "n_examples": len(examples), "seconds": round(time.time() - t0, 1),
            "loss_first10": sum(hist[:10]) / max(1, min(10, len(hist))), "loss_last10": sum(hist[-10:]) / 10,
            "peak_vram_gb": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2)}
    del m, opt
    torch.cuda.empty_cache()
    log(json.dumps(info))
    return info
