"""Box run 11 (prepared 2026-11-22): the composition gate on Qwen3.5-27B.

It is gate P31 of research/PHASE8_COVERAGE_OBJECTIVE.md, in the form a quick box run can afford.  A "law" is a word
c over {0,1,2,3} (k = 24 letters); its two certified objects are the masks t with
    t_j xor t_{j-1} = J(c_{j-1}, c_j),   J(x,y) = floor(y/2) xor (x mod 2)(y mod 2)      (t1 = complement of t0).
The adapter sees 32 training words with both masks (64 certified rows) and is then scored on held-out words by
teacher forcing: q(t0|c) + q(t1|c) is the EXACT probability that one draw is a certified object (no generation, so
no decoding time).  A per-node ranker and retrieval score below 1e-6 here (p8.covfam controls, 2026-11-22); a model
that has learned to compose the certified pieces scores near 1.

Same stack as p8/strix_q35.py (the one known to work on the box): Unsloth FastLanguageModel, bf16, LoRA on the
seven projection matrices, no gradient checkpointing, attention forced to the math kernel; `--loader hf`
(transformers + peft) is for the rehearsal on the laptop.  The file is self-contained (standard library + torch).

  python -u -m p8.strix_fam --model ~/strix_lora/models/Qwen3.5-27B --name r11_fam0 --train-secs 150
  python -u -m p8.strix_fam --model ... --name r11_fam1 --init-adapter runs8/strix/r11_fam0/lora   (train on)
  python -u -m p8.strix_fam --model C:/Users/dimen/mdtools/models/Qwen3-0.6B --loader hf --name fam_rehearsal
Outputs: runs8/strix/<name>/summary.json, runs8/strix/<name>/lora/ (the adapter), and RESULT lines on the terminal.
Credit (A1): synthetic family, no law of the lab is touched.
"""
from __future__ import annotations

import os

os.environ.setdefault("HSA_OVERRIDE_GFX_VERSION", "11.5.1")
os.environ.setdefault("FLASH_ATTENTION_TRITON_AMD_ENABLE", "FALSE")
os.environ.setdefault("TORCH_BLAS_PREFER_HIPBLASLT", "0")

import argparse
import functools
import json
import math
import random
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
A = (0, 1, 2, 3)


def J(x: int, y: int) -> int:
    return (y // 2) ^ ((x % 2) * (y % 2))


def valid_pair(c):
    t = [0]
    for j in range(1, len(c)):
        t.append(t[-1] ^ J(c[j - 1], c[j]))
    t0 = tuple(t)
    return t0, tuple(1 - b for b in t0)


def words(n: int, seed: int, k: int, exclude=()):
    rng = random.Random(seed)
    out, seen = [], set(exclude)
    while len(out) < n:
        c = tuple(rng.choice(A) for _ in range(k))
        if c not in seen:
            seen.add(c)
            out.append(c)
    return out


def lr_at(step: int, steps: int, lr: float, warm: int) -> float:
    return lr * min(1.0, (step + 1) / max(1, warm)) * (0.5 * (1 + math.cos(math.pi * step / steps)))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--loader", default="unsloth", choices=["unsloth", "hf"])
    ap.add_argument("--name", required=True)
    ap.add_argument("--fmt", default="after", choices=["after", "alt"], help="after: the word, then the mask; alt: letter and bit alternate")
    ap.add_argument("--arm", default="uniform", choices=["uniform", "single", "eq"])
    ap.add_argument("--init-adapter", dest="init_adapter", default="", help="continue training this saved LoRA")
    ap.add_argument("--no-train", dest="no_train", action="store_true", help="score only (base model, or --init-adapter)")
    ap.add_argument("--r", type=int, default=32)
    ap.add_argument("--steps", type=int, default=40)
    ap.add_argument("--batch", type=int, default=8)
    ap.add_argument("--micro-tokens", dest="micro_tokens", type=int, default=320, help="padded positions per micro-batch")
    ap.add_argument("--lr", type=float, default=4e-4)
    ap.add_argument("--warmup", type=int, default=2)
    ap.add_argument("--train-secs", dest="train_secs", type=float, default=150.0)
    ap.add_argument("--round-steps", dest="round_steps", type=int, default=10, help="eq arm: steps between two scoring passes")
    ap.add_argument("--ntrain", type=int, default=32)
    ap.add_argument("--nheld", type=int, default=60)
    ap.add_argument("--k", type=int, default=24)
    ap.add_argument("--score-batch", dest="score_batch", type=int, default=4)
    ap.add_argument("--score-secs", dest="score_secs", type=float, default=90.0)
    ap.add_argument("--max-seq", dest="max_seq", type=int, default=256)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--draws", type=int, default=4)
    ap.add_argument("--rounds", type=int, default=1, help="training rounds in one process, each with a fresh schedule, "
                    "held-out words scored after each (the laptop's emulation of repeated quick runs)")
    ap.add_argument("--stop-after", dest="stop_after", type=int, default=0, help="stop a round after this many steps")
    a = ap.parse_args(argv)

    import torch
    import torch.nn.functional as F
    log = lambda *x: print(time.strftime("%H:%M:%S"), *x, flush=True)
    out = LAB / "runs8" / "strix" / a.name
    out.mkdir(parents=True, exist_ok=True)
    res = {"name": a.name, "args": vars(a), "torch": torch.__version__, "started": time.strftime("%Y-%m-%d %H:%M:%S")}
    TM7 = ["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"]

    # ---------------------------------------------------------------- load
    t0 = time.time()
    torch.manual_seed(a.seed)
    if a.loader == "unsloth":
        torch.set_num_threads(8)
        from torch.nn.attention import sdpa_kernel, SDPBackend
        _orig = F.scaled_dot_product_attention

        @functools.wraps(_orig)
        def _math_sdpa(*args, **kw):            # the other kernels fail with hipErrorInvalidValue on the box's GPU
            with sdpa_kernel(SDPBackend.MATH):
                return _orig(*args, **kw)
        F.scaled_dot_product_attention = _math_sdpa
        from unsloth import FastLanguageModel
        model, tok = FastLanguageModel.from_pretrained(model_name=a.model, max_seq_length=a.max_seq,
                                                       dtype=torch.bfloat16, load_in_4bit=False)
        tok = getattr(tok, "tokenizer", tok)
        model = FastLanguageModel.get_peft_model(
            model, r=a.r, lora_alpha=2 * a.r, lora_dropout=0.0, bias="none", use_gradient_checkpointing=False,
            random_state=a.seed, target_modules=TM7)
    else:
        from transformers import AutoModelForCausalLM, AutoTokenizer
        from peft import LoraConfig, get_peft_model
        tok = AutoTokenizer.from_pretrained(a.model)
        model = AutoModelForCausalLM.from_pretrained(a.model, torch_dtype=torch.bfloat16).to("cuda")
        model = get_peft_model(model, LoraConfig(r=a.r, lora_alpha=2 * a.r, lora_dropout=0.0, bias="none",
                                                 target_modules=TM7))
    res["load_secs"] = round(time.time() - t0, 1)
    res["weights_gib"] = round(torch.cuda.memory_allocated() / 2 ** 30, 2)
    log(f"loaded {a.model} in {res['load_secs']} s: {res['weights_gib']} GiB on the GPU")
    params = [p for p in model.parameters() if p.requires_grad]
    res["lora_params_m"] = round(sum(p.numel() for p in params) / 1e6, 1)
    dev = next(model.parameters()).device
    pad = tok.pad_token_id if tok.pad_token_id is not None else tok.eos_token_id
    enc_s = lambda s: tok(s, add_special_tokens=False)["input_ids"]
    if a.init_adapter:
        from safetensors.torch import load_file
        from peft import set_peft_model_state_dict
        r_ = set_peft_model_state_dict(model, load_file(str(Path(a.init_adapter) / "adapter_model.safetensors")))
        log(f"adapter loaded from {a.init_adapter}; unexpected keys {len(getattr(r_, 'unexpected_keys', []) or [])}")

    # ---------------------------------------------------------------- data
    train_w = words(a.ntrain, 0, a.k)
    held_w = words(a.nheld, 1, a.k, exclude=train_w)
    cache = {}

    def piece(text):
        if text not in cache:
            cache[text] = enc_s(text)
        return cache[text]

    def render(c, t):
        """(ids, labels, bit index of every position or -1).  Only the bit tokens carry a label."""
        ids, lab, bit = [], [], []

        def add(text, j):
            z = piece(text)
            ids.extend(z)
            lab.extend(z if j >= 0 else [-100] * len(z))
            bit.extend([j] * len(z))

        if a.fmt == "after":
            add("Word:" + "".join(f" {x}" for x in c) + "\nMask:", -1)
            for j, b in enumerate(t):
                add(f" {b}", j)
        else:
            add("Pairs:", -1)
            for j, (x, b) in enumerate(zip(c, t)):
                add(f" {x}", -1)
                add(f" {b}", j)
                add("\n", -1)
        return ids, lab, bit

    rows = [(c, t) for c in train_w for t in valid_pair(c)]
    if a.arm == "single":
        rows = [(c, valid_pair(c)[0]) for c in train_w]
    law_of = [train_w.index(c) for c, _ in rows]
    L_row = len(render(*rows[0])[0])
    res["rows"] = len(rows)
    res["tokens_per_row"] = L_row
    res["label_tokens_per_row"] = sum(1 for x in render(*rows[0])[1] if x != -100)
    log(f"rows {len(rows)} ({a.arm}, format {a.fmt}); {L_row} tokens per row, {res['label_tokens_per_row']} labelled; "
        f"LoRA parameters {res['lora_params_m']} M")

    def batch_tensors(part):
        L = max(len(x) for x, _, _ in part)
        ids = torch.full((len(part), L), pad, dtype=torch.long, device=dev)
        lab = torch.full((len(part), L), -100, dtype=torch.long, device=dev)
        att = torch.zeros((len(part), L), dtype=torch.long, device=dev)
        for i, (x, y, _) in enumerate(part):
            ids[i, :len(x)] = torch.tensor(x, device=dev)
            lab[i, :len(y)] = torch.tensor(y, device=dev)
            att[i, :len(x)] = 1
        return ids, lab, att

    def score(pairs, secs):
        """[(log q(t|c), bits j >= 1 predicted right under teacher forcing, k - 1)] for (c, t) pairs, until `secs`."""
        model.eval()
        outp, ts = [], time.time()
        with torch.no_grad():
            for s in range(0, len(pairs), a.score_batch):
                if secs and time.time() - ts > secs:
                    break
                part = [render(c, t) for c, t in pairs[s:s + a.score_batch]]
                ids, lab, att = batch_tensors(part)
                lp = model(input_ids=ids, attention_mask=att).logits[:, :-1].float().log_softmax(-1)
                tgt = lab[:, 1:]
                sel = tgt != -100
                tl = lp.gather(2, tgt.clamp(min=0)[:, :, None]).squeeze(2) * sel
                good = ((lp.argmax(-1) == tgt) | ~sel).cpu().tolist()
                for i, (x, y, bit) in enumerate(part):
                    okj = {}
                    for pos in range(1, len(x)):
                        j = bit[pos]
                        if j >= 1:
                            okj[j] = okj.get(j, True) and good[i][pos - 1]
                    outp.append((float(tl[i].sum()), sum(okj.values()), len(okj)))
                del lp, tl
        return outp

    def evaluate(ws, secs, tag):
        pairs = [(c, t) for c in ws for t in valid_pair(c)]
        sc = score(pairs, secs)
        n = len(sc) // 2
        if n == 0:
            return {"words": 0}
        mass, mx, both, cov, bits_ok, bits_n = [], 0, 0, 0.0, 0, 0
        for i in range(n):
            (l0, g0, k0), (l1, g1, k1) = sc[2 * i], sc[2 * i + 1]
            q0, q1 = math.exp(l0), math.exp(l1)
            mass.append(q0 + q1)
            mx += max(q0, q1) > 1 / 3
            both += (g0 == k0) and (g1 == k1)
            cov += (1 - (1 - q0) ** a.draws) + (1 - (1 - q1) ** a.draws)
            bits_ok += g0 + g1
            bits_n += k0 + k1
        e = {"words": n, "mean_valid_mass": round(sum(mass) / n, 5),
             "frac_valid_within_2": round(mx / n, 4),            # max valid mass > 1/3 puts a valid mask in the top two
             "frac_both_greedy": round(both / n, 4),             # after the first bit, greedy decoding gives each object
             "coverage_at_draws_of_2": round(cov / n, 4), "bit_accuracy": round(bits_ok / max(1, bits_n), 4)}
        log(f"{tag}: {json.dumps(e)}")
        return e

    # ---------------------------------------------------------------- train
    rng = random.Random(a.seed)
    micro = max(1, a.micro_tokens // L_row)
    res["rounds"] = []
    for rnd in range(0 if a.no_train else a.rounds):
        model.train()
        opt = torch.optim.AdamW(params, lr=a.lr, weight_decay=0.0)
        torch.cuda.reset_peak_memory_stats()
        hist, step_times, weights, wlog = [], [], None, []
        t_train = time.time()
        for step in range(a.steps):
            ts = time.time()
            if a.arm == "eq" and step % a.round_steps == 0:
                sc = score(rows, 0)
                Q = {}
                for i, (lq, _, _) in enumerate(sc):
                    Q[law_of[i]] = Q.get(law_of[i], 0.0) + math.exp(lq)
                weights = [a.draws * max(0.0, 1.0 - min(1.0, Q[law_of[i]])) ** (a.draws - 1) * math.exp(lq)
                           for i, (lq, _, _) in enumerate(sc)]
                tot = sum(weights)
                weights = [w / tot for w in weights] if tot > 0 else [1.0 / len(rows)] * len(rows)
                wlog.append({"step": step, "effective_rows": round(1.0 / sum(w * w for w in weights), 2),
                             "mean_Q_train": round(sum(Q.values()) / len(Q), 5)})
                model.train()
            if a.arm == "eq":
                idx = rng.choices(range(len(rows)), weights=weights, k=a.batch)
            else:
                idx = rng.sample(range(len(rows)), min(a.batch, len(rows)))
            batch = [render(*rows[i]) for i in idx]
            n_tok = sum(sum(1 for v in y if v != -100) for _, y, _ in batch)
            for g in opt.param_groups:
                g["lr"] = lr_at(step, a.steps, a.lr, a.warmup)
            opt.zero_grad(set_to_none=True)
            tot, s0 = 0.0, 0
            while s0 < len(batch):
                part = batch[s0:s0 + micro]
                s0 += len(part)
                ids, lab, att = batch_tensors(part)
                oom = False
                try:
                    logits = model(input_ids=ids, attention_mask=att).logits[:, :-1]
                    tgt = lab[:, 1:]
                    sel = tgt != -100
                    loss = F.cross_entropy(logits[sel].float(), tgt[sel], reduction="sum") / n_tok
                    loss.backward()
                    lv = float(loss.detach())
                    del logits, loss, tgt, sel
                except torch.OutOfMemoryError:
                    oom = True
                if oom:                           # clean up OUTSIDE the except block (run 10's lesson), then retry smaller
                    import gc
                    logits = loss = tgt = sel = None
                    del ids, lab, att
                    gc.collect()
                    torch.cuda.empty_cache()
                    if micro == 1:
                        raise RuntimeError("out of GPU memory even with one row per micro-batch")
                    micro = max(1, micro // 2)
                    s0 -= len(part)
                    log(f"out of GPU memory: micro-batch is now {micro} rows")
                    continue
                tot += lv
            if not math.isfinite(tot):
                log(f"non-finite loss at step {step + 1}: stopping")
                res["nonfinite_at"] = step + 1
                break
            torch.nn.utils.clip_grad_norm_(params, 1.0)
            opt.step()
            hist.append(tot)
            step_times.append(time.time() - ts)
            if step < 3 or (step + 1) % 10 == 0:
                log(f"step {step + 1}/{a.steps} loss per bit token {tot:.4f}  {step_times[-1]:.2f} s/step  "
                    f"peak {torch.cuda.max_memory_allocated() / 2 ** 30:.1f} GiB")
            if a.train_secs and time.time() - t_train > a.train_secs:
                log(f"time box of {a.train_secs} s reached after {step + 1} steps")
                break
            if a.stop_after and step + 1 >= a.stop_after:
                break
        dt = time.time() - t_train
        steady = step_times[2:] or step_times
        res["train"] = {"steps_done": len(hist), "secs": round(dt, 1),
                        "steady_secs_per_step": round(sum(steady) / max(1, len(steady)), 3),
                        "loss_first3": round(sum(hist[:3]) / max(1, len(hist[:3])), 4),
                        "loss_last3": round(sum(hist[-3:]) / max(1, len(hist[-3:])), 4),
                        "loss_curve": [round(x, 3) for x in hist], "eq_weights": wlog,
                        "peak_alloc_gib": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2)}
        log("train:", json.dumps({k: v for k, v in res["train"].items() if k not in ("loss_curve", "eq_weights")}))
        model.save_pretrained(str(out / "lora"))
        del opt
        for p in params:
            p.grad = None
        import gc
        gc.collect()
        torch.cuda.empty_cache()
        if a.rounds > 1:
            res["rounds"].append({"round": rnd + 1,
                                  "train": {k: v for k, v in res["train"].items() if k != "loss_curve"},
                                  "held": evaluate(held_w, a.score_secs, f"round {rnd + 1}: held-out words")})

    # ---------------------------------------------------------------- score
    res["held"] = res["rounds"][-1]["held"] if res["rounds"] else evaluate(held_w, a.score_secs, "held-out words")
    res["train_words"] = evaluate(train_w[:8], 30.0, "training words (first 8)")
    res["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
    (out / "summary.json").write_text(json.dumps(res, indent=1))
    h, tr = res["held"], res.get("train", {})
    print(f"RESULT {a.name}: steps {tr.get('steps_done', 0)} (loss {tr.get('loss_first3')} -> {tr.get('loss_last3')}); "
          f"held-out words {h.get('words')}: mean valid mass {h.get('mean_valid_mass')}, valid within 2 proposals "
          f"{h.get('frac_valid_within_2')}, both objects by greedy {h.get('frac_both_greedy')}, bit accuracy "
          f"{h.get('bit_accuracy')}; training words: valid mass {res['train_words'].get('mean_valid_mass')}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)
