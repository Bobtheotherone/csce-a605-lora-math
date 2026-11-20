"""The rewrite-system adapter on a Qwen3.5 model through Unsloth (2026-11-17, AMD Strix Halo box).

The lab's own runtime (src/qwen5.py) loads Qwen3 only.  Qwen3.5 is another architecture, so this module uses the
stack that is known to work on this GPU (the owner's train_qwen.py): Unsloth FastLanguageModel, native bf16, LoRA on
the seven projection matrices, no gradient checkpointing, and scaled_dot_product_attention forced to the math kernel.
Same task, same rows, same exact acceptance as p8.strix_bench: train on (law -> law of a complete rewrite system),
propose for held-out or given laws with the output alphabet enforced, check every proposal exactly on CPU workers.
  python -m p8.strix_q35 --model unsloth/Qwen3.5-2B --rows rowsL_facts_f0.json --train-secs 120 --ntest 200
  python -m p8.strix_q35 --model /home/user/strix_lora/models/Qwen3.5-27B --rows rowsL_facts_fall.json --laws open.json ...
"""
from __future__ import annotations

import os

# 2026-11-19 (box stack torch 2.14 + ROCm 10.1): the override 11.5.0 made hipBLASLt segfault and rocPRIM miss its
# kernel at the first generation step; 11.5.1 is the GPU's own model (gfx1151) and ran with hipBLASLt off (run 6).
os.environ.setdefault("HSA_OVERRIDE_GFX_VERSION", "11.5.1")
os.environ.setdefault("FLASH_ATTENTION_TRITON_AMD_ENABLE", "FALSE")
os.environ.setdefault("TORCH_BLAS_PREFER_HIPBLASLT", "0")

import argparse
import functools
import json
import math
import multiprocessing as mp
import random
import sys
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
TM = LAB / "runs8" / "tm"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", default="unsloth/Qwen3.5-2B")
    ap.add_argument("--rows", default="rowsL_facts_f0.json")
    ap.add_argument("--arm", default="facts", choices=["facts", "act", "trace"])
    ap.add_argument("--init-adapter", dest="init_adapter", default="", help="load this LoRA and continue TRAINING it")
    ap.add_argument("--micro-tokens", dest="micro_tokens", type=int, default=0,
                    help="micro-batches by a budget of padded positions (rows x longest row); 0 = by --micro rows")
    ap.add_argument("--max-row-tokens", dest="max_row_tokens", type=int, default=0, help="drop training rows longer than this")
    ap.add_argument("--cap", type=float, default=40.0, help="clause task: seconds per law for the checker (LoRA programs, then the symbolic arm)")
    ap.add_argument("--wall", type=float, default=55.0, help="clause task: hard wall-clock limit of one law's checker process")
    ap.add_argument("--train-only", dest="train_only", action="store_true", help="save the adapter and stop (no proposing)")
    ap.add_argument("--task", default="system", choices=["system", "repair", "clause"],
                    help="repair (2026-11-19, p8.repair9): the proposal is one more rule; accepted when the completion of law + rule ends")
    ap.add_argument("--rows-dir", dest="rows_dir", default="", help="folder of the rows file (default runs8/tm, or runs8/repair for --task repair)")
    ap.add_argument("--t-each", dest="t_each", type=float, default=1.0)
    ap.add_argument("--seed-secs", dest="seed_secs", type=float, default=0.0,
                    help="repair task: every LoRA rule seeds a CPU search of up to this many seconds (p8.repair9._check_seed)")
    ap.add_argument("--chain-secs", dest="chain_secs", type=float, default=0.0,
                    help="repair task: when the LoRA's rule leaves the completion open, apply the fixed repair classes to the new trace for up to this many CPU seconds")
    ap.add_argument("--max-seq", dest="max_seq", type=int, default=256, help="max_seq_length given to the loader (repair prompts are longer)")
    ap.add_argument("--r", type=int, default=32)
    ap.add_argument("--steps", type=int, default=120)
    ap.add_argument("--batch", type=int, default=16)
    ap.add_argument("--micro", type=int, default=8)
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--warmup", type=int, default=20, help="steps of linear warm-up (a quick run of about a dozen steps needs 2)")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--train-secs", dest="train_secs", type=float, default=0.0)
    ap.add_argument("--adapter", default="", help="load this saved LoRA and skip training")
    ap.add_argument("--laws", default="", help="json list of {id, law, obst}: propose for these; default: held-out test laws")
    ap.add_argument("--fold", type=int, default=0)
    ap.add_argument("--ntest", type=int, default=200)
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--k", type=int, default=2)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--max-new", dest="max_new", type=int, default=40)
    ap.add_argument("--gen-batch", dest="gen_batch", type=int, default=32)
    ap.add_argument("--gen-secs", dest="gen_secs", type=float, default=0.0, help="stop proposing after this many seconds")
    ap.add_argument("--workers", type=int, default=28)
    ap.add_argument("--name", required=True)
    a = ap.parse_args(argv)

    import torch
    torch.set_num_threads(8)
    import torch.nn.functional as F
    from torch.nn.attention import sdpa_kernel, SDPBackend
    _orig = F.scaled_dot_product_attention

    @functools.wraps(_orig)
    def _math_sdpa(*args, **kw):            # the other kernels fail with hipErrorInvalidValue on this GPU
        with sdpa_kernel(SDPBackend.MATH):
            return _orig(*args, **kw)
    F.scaled_dot_product_attention = _math_sdpa
    from unsloth import FastLanguageModel
    from transformers import LogitsProcessor, LogitsProcessorList
    from p8 import strix_check as C
    from p8.strix_bench import Monitor, test_laws
    from p8.lora8b import lr_at
    alphabet = C.ALPHABET
    if a.task == "clause":
        from p8 import clausebox as B
        make_prompt = lambda r: B.prompt(r["law"])
        check_fn = None                               # one checker process per law (B.solve via `p8.clausebox one`)
        rows_dir = LAB / (a.rows_dir or "runs8/clause")
        alphabet = B.DSL_CHARS
    elif a.task == "repair":
        from p8 import repair9 as R
        make_prompt = lambda r: R.prompt(a.arm, r["law"], r.get("derived") or [])
        check_fn = R.check_seed_text if a.seed_secs else (R.check_chain_text if a.chain_secs else R.check_text)
        rows_dir = LAB / (a.rows_dir or "runs8/repair")
    else:
        make_prompt = lambda r: C.prompt(a.arm, r["law"], r.get("obst") or [])
        check_fn = C.exact_text
        rows_dir = LAB / a.rows_dir if a.rows_dir else TM

    out = LAB / "runs8" / "strix" / a.name
    out.mkdir(parents=True, exist_ok=True)
    log = lambda *x: print(time.strftime("%H:%M:%S"), *x, flush=True)
    mon = Monitor()
    mon.start()
    res = {"name": a.name, "args": vars(a), "torch": torch.__version__, "started": time.strftime("%Y-%m-%d %H:%M:%S")}

    # ---------------------------------------------------------------- load
    mon.mark = "load"
    t0 = time.time()
    torch.manual_seed(a.seed)
    model, tok = FastLanguageModel.from_pretrained(model_name=a.model, max_seq_length=a.max_seq, dtype=torch.bfloat16, load_in_4bit=False)
    tok = getattr(tok, "tokenizer", tok)        # Qwen3.5 comes with a multimodal processor; the text tokenizer is inside
    res["load_secs"] = round(time.time() - t0, 1)
    res["weights_gib"] = round(torch.cuda.memory_allocated() / 2 ** 30, 2)
    log(f"loaded {a.model} in {res['load_secs']} s: {res['weights_gib']} GiB on the GPU; class {type(model).__name__}")
    model = FastLanguageModel.get_peft_model(
        model, r=a.r, lora_alpha=2 * a.r, lora_dropout=0.0, bias="none", use_gradient_checkpointing=False, random_state=a.seed,
        target_modules=["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"])
    params = [p for p in model.parameters() if p.requires_grad]
    res["lora_params_m"] = round(sum(p.numel() for p in params) / 1e6, 1)
    dev = next(model.parameters()).device
    pad = tok.pad_token_id if tok.pad_token_id is not None else tok.eos_token_id
    enc_s = lambda s: tok(s, add_special_tokens=False)["input_ids"]

    # ---------------------------------------------------------------- train
    if a.adapter:
        from safetensors.torch import load_file
        from peft import set_peft_model_state_dict
        r_ = set_peft_model_state_dict(model, load_file(str(Path(a.adapter) / "adapter_model.safetensors")))
        log(f"adapter loaded from {a.adapter}; unexpected keys {len(getattr(r_, 'unexpected_keys', []) or [])}")
        res["train"] = {"adapter": a.adapter}
    else:
        if a.init_adapter:                        # continue training an adapter of an earlier quick run
            from safetensors.torch import load_file
            from peft import set_peft_model_state_dict
            r_ = set_peft_model_state_dict(model, load_file(str(Path(a.init_adapter) / "adapter_model.safetensors")))
            log(f"training continues from {a.init_adapter}; unexpected keys {len(getattr(r_, 'unexpected_keys', []) or [])}")
        rows = json.loads((rows_dir / a.rows).read_text())
        enc = [(enc_s(e["prompt"]), enc_s(" " + e["target"] + "\n")) for e in rows]
        if a.max_row_tokens:                      # 2026-11-20 run 10: a 274-token row in a micro-batch of 4 ran out of memory
            n0 = len(enc)
            enc = [(x, y) for x, y in enc if len(x) + len(y) <= a.max_row_tokens]
            log(f"rows longer than {a.max_row_tokens} tokens dropped: {n0 - len(enc)}")
        lens = sorted(len(x) + len(y) for x, y in enc)
        res["rows"] = len(enc)
        res["tokens_per_row"] = {"mean": round(sum(lens) / len(lens), 1), "max": lens[-1],
                                 "target_mean": round(sum(len(y) for _, y in enc) / len(enc), 1)}
        log(f"rows {len(enc)}; tokens per row {res['tokens_per_row']}; LoRA parameters {res['lora_params_m']} M")
        mon.mark = "train"
        model.train()
        opt = torch.optim.AdamW(params, lr=a.lr, weight_decay=0.0)
        rng = random.Random(a.seed)
        torch.cuda.reset_peak_memory_stats()
        hist, step_times, tok_real, n_rows = [], [], 0, 0
        t_train = time.time()
        for step in range(a.steps):
            ts = time.time()
            batch = sorted(rng.sample(enc, min(a.batch, len(enc))), key=lambda ab: len(ab[0]) + len(ab[1]))
            n_tok = sum(len(b) for _, b in batch)
            for g in opt.param_groups:
                g["lr"] = lr_at(step, a.steps, a.lr, a.warmup)
            opt.zero_grad(set_to_none=True)
            tot = 0.0
            s0 = 0
            while s0 < len(batch):
                if a.micro_tokens:                # micro-batch by a budget of padded positions, not by a row count
                    e_ = s0 + 1
                    while e_ < len(batch) and (e_ + 1 - s0) * max(len(x) + len(y) for x, y in batch[s0:e_ + 1]) <= a.micro_tokens \
                            and e_ - s0 < a.micro:
                        e_ += 1
                    part = batch[s0:e_]
                else:
                    part = batch[s0:s0 + a.micro]
                s0 += len(part)
                L = max(len(x) + len(y) for x, y in part)
                ids = torch.full((len(part), L), pad, dtype=torch.long, device=dev)
                lab = torch.full((len(part), L), -100, dtype=torch.long, device=dev)
                att = torch.zeros((len(part), L), dtype=torch.long, device=dev)
                for i, (x, y) in enumerate(part):
                    z = x + y
                    ids[i, :len(z)] = torch.tensor(z, device=dev)
                    lab[i, len(x):len(z)] = torch.tensor(y, device=dev)
                    att[i, :len(z)] = 1
                oom = False
                try:
                    logits = model(input_ids=ids, attention_mask=att).logits[:, :-1]
                    tgt = lab[:, 1:]
                    sel = tgt != -100
                    loss = F.cross_entropy(logits[sel].float(), tgt[sel], reduction="sum") / n_tok
                    loss.backward()
                    lv = float(loss.detach())
                    del logits, loss, tgt, sel                # nothing of this micro-batch stays alive into the next
                except torch.OutOfMemoryError:
                    oom = True
                if oom:
                    # the clean-up happens OUTSIDE the except block: inside it the exception's frames still hold the
                    # activations of the failed forward pass, so emptying the cache there frees nothing (run 10)
                    import gc
                    logits = loss = tgt = sel = None
                    del ids, lab, att
                    gc.collect()
                    torch.cuda.empty_cache()
                    if (a.micro_tokens and a.micro_tokens <= 64) or (not a.micro_tokens and a.micro == 1):
                        raise RuntimeError("out of GPU memory even at the smallest micro-batch")
                    if a.micro_tokens:
                        a.micro_tokens = max(64, a.micro_tokens // 2)
                    else:
                        a.micro = max(1, a.micro // 2)
                    s0 -= len(part)                      # redo this part with the smaller micro-batch
                    log(f"out of GPU memory: micro-batch is now {a.micro_tokens or a.micro} {'positions' if a.micro_tokens else 'rows'}; "
                        f"{torch.cuda.memory_allocated() / 2 ** 30:.1f} GiB allocated after the clean-up")
                    continue
                tot += lv
                tok_real += int(att.sum())
            if not math.isfinite(tot):
                log(f"non-finite loss at step {step + 1}: stopping")
                res["nonfinite_at"] = step + 1
                break
            torch.nn.utils.clip_grad_norm_(params, 1.0)
            opt.step()
            n_rows += len(batch)
            hist.append(tot)
            step_times.append(time.time() - ts)
            if step < 3 or (step + 1) % 10 == 0:
                log(f"step {step + 1}/{a.steps} loss {tot:.4f}  {step_times[-1]:.2f} s/step  peak {torch.cuda.max_memory_allocated() / 2 ** 30:.1f} GiB")
            if a.train_secs and time.time() - t_train > a.train_secs:
                log(f"time box of {a.train_secs} s reached after {step + 1} steps")
                break
        torch.cuda.synchronize()
        dt = time.time() - t_train
        steady = step_times[2:] or step_times
        res["train"] = {"steps_done": len(hist), "secs": round(dt, 1), "first_step_secs": round(step_times[0], 2),
                        "steady_secs_per_step": round(sum(steady) / len(steady), 3), "rows_per_sec": round(n_rows / dt, 2),
                        "tokens_per_sec": round(tok_real / dt), "loss_first3": round(sum(hist[:3]) / len(hist[:3]), 4),
                        "loss_last3": round(sum(hist[-3:]) / len(hist[-3:]), 4), "loss_curve": [round(x, 3) for x in hist],
                        "peak_alloc_gib": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2),
                        "peak_reserved_gib": round(torch.cuda.max_memory_reserved() / 2 ** 30, 2), "hw": mon.summary("train")}
        log("train:", json.dumps({k: v for k, v in res["train"].items() if k != "loss_curve"}))
        model.save_pretrained(str(out / "lora"))                                    # the adapter is on disk before any proposal
        res["adapter_mb"] = round(sum(f.stat().st_size for f in (out / "lora").glob("*")) / 2 ** 20, 1)
        # 2026-11-19: free the optimizer state and the gradients before generating (run 5 ran out of GPU memory here)
        del opt
        for p in params:
            p.grad = None
        import gc
        gc.collect()
        torch.cuda.empty_cache()
        log(f"after training: {torch.cuda.memory_allocated() / 2 ** 30:.1f} GiB allocated on the GPU")
        if a.train_only:
            res["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
            mon.stop_flag = True
            (out / "summary.json").write_text(json.dumps(res, indent=1))
            print("SUMMARY " + json.dumps({"name": a.name, "train": {k: v for k, v in res["train"].items() if k != "loss_curve" and k != "hw"},
                                           "adapter": str(out / "lora")}), flush=True)
            return 0

    # ---------------------------------------------------------------- propose (GPU) and check exactly (CPU workers)
    if a.laws:
        tests = json.loads(Path(a.laws).read_text())
        tests = tests[a.offset:a.offset + a.ntest] if a.ntest else tests[a.offset:]
    elif a.task == "repair":
        tests = json.loads((rows_dir / f"test_syn_f{a.fold}.json").read_text())
        tests = tests[a.offset:a.offset + a.ntest] if a.ntest else tests[a.offset:]
    else:
        tests = test_laws(a.fold, 100000, a.ntest)
    FastLanguageModel.for_inference(model)
    V = len(tok)
    VM = max(V, model.get_input_embeddings().weight.shape[0])     # the model's table is larger than the tokenizer
    allow = torch.full((VM,), float("-inf"), device=dev)
    stops = []
    t0 = time.time()
    for i, s in enumerate(tok.batch_decode([[j] for j in range(V)], skip_special_tokens=False)):
        if "\n" in s:
            if set(s.replace("\n", "").replace("\r", "")) <= alphabet:
                allow[i] = 0.0
                stops.append(i)
        elif s and set(s) <= alphabet:
            allow[i] = 0.0
    eos = [e for e in ([tok.eos_token_id] if isinstance(tok.eos_token_id, int) else list(tok.eos_token_id or [])) if e is not None]
    for e in eos:
        allow[e] = 0.0
    log(f"alphabet mask: {int((allow == 0).sum())} of {V} tokens allowed, {len(stops)} line ends ({time.time() - t0:.1f} s)")

    class Mask(LogitsProcessor):
        def __call__(self, input_ids, scores):
            return scores + allow[: scores.shape[-1]].to(scores.dtype)

    mon.mark = "generate"
    tok.padding_side = "left"
    if a.task == "clause":
        import subprocess
        from concurrent.futures import ThreadPoolExecutor

        def clause_job(r, xs):
            """one law: the LoRA's programs, then the symbolic arm, in a separate process with a hard wall clock"""
            t1 = time.time()
            try:
                cp = subprocess.run([sys.executable, "-m", "p8.clausebox", "one", "--id", r["id"], "--law", r["law"],
                                     "--progs", json.dumps([x for x in dict.fromkeys(xs) if x]), "--cap", str(a.cap)],
                                    capture_output=True, text=True, timeout=a.wall, cwd=str(LAB))
                line = next((l for l in cp.stdout.splitlines() if l.startswith("REC ")), None)
                if line:
                    return json.loads(line[4:])
                return {"id": r["id"], "law": r["law"], "accepted": False, "error": (cp.stderr or "")[-300:], "secs": round(time.time() - t1, 1)}
            except subprocess.TimeoutExpired:
                return {"id": r["id"], "law": r["law"], "accepted": False, "killed": True, "secs": round(time.time() - t1, 1)}
        pool = ThreadPoolExecutor(a.workers)
    else:
        pool = mp.get_context("spawn").Pool(a.workers)
    pending, props = [], {}
    plog = (out / "proposals.jsonl").open("w")            # every proposal is on disk before its check is asked for
    torch.cuda.reset_peak_memory_stats()
    t_gen = time.time()
    order = list(range(len(tests)))                       # file order, so that a time box keeps the first laws
    new_tokens = 0
    with torch.no_grad():
        for c0 in range(0, len(order), a.gen_batch):
            part = [tests[i] for i in order[c0:c0 + a.gen_batch]]
            if c0 and (c0 // a.gen_batch) % 5 == 0:
                done_now = sum(1 for p in pending if (p.done() if hasattr(p, "done") else p.ready()))
                log(f"proposed for {c0} of {len(order)} laws in {time.time() - t_gen:.0f} s; exact checks finished for {done_now} of {len(pending)}")
            enc_p = tok([make_prompt(r) for r in part], return_tensors="pt", padding=True, add_special_tokens=False).to(dev)
            torch.manual_seed(a.seed * 100003 + c0)
            gen = model.generate(**enc_p, do_sample=True, temperature=a.T, top_p=0.95, max_new_tokens=a.max_new,
                                 num_return_sequences=a.k, logits_processor=LogitsProcessorList([Mask()]),
                                 eos_token_id=stops + eos, pad_token_id=pad, use_cache=True)
            new = gen[:, enc_p["input_ids"].shape[1]:]
            new_tokens += int((new != pad).sum())
            texts = tok.batch_decode(new, skip_special_tokens=True)
            for i, r in enumerate(part):
                xs = [t.split("\n")[0].strip() for t in texts[i * a.k:(i + 1) * a.k]]
                props[r["id"]] = xs
                plog.write(json.dumps({"id": r["id"], "proposals": xs}) + "\n")
            plog.flush()
            for i, r in enumerate(part):
                xs = props[r["id"]]
                if a.task == "clause":
                    pending.append(pool.submit(clause_job, r, xs))
                    continue
                extra =((a.t_each,) + ((a.seed_secs,) if a.seed_secs else ((a.chain_secs,) if a.chain_secs else ()))) if a.task == "repair" else ()
                jobs = [((r["id"], n), x, r["law"]) + extra for n, x in enumerate(dict.fromkeys(xs)) if x]
                pending.append(pool.map_async(check_fn, jobs))
            if a.gen_secs and time.time() - t_gen > a.gen_secs:
                log(f"time box of {a.gen_secs} s reached after {len(props)} laws")
                break
    torch.cuda.synchronize()
    plog.close()
    gen_secs = time.time() - t_gen
    mon.mark = "check"
    if a.task == "clause":
        recs = [p.result() for p in pending]
        pool.shutdown()
        wins = [x for x in recs if x.get("accepted")]
        by = {}
        for x in wins:
            k_ = x["by"].split(":")[0]
            by[k_] = by.get(k_, 0) + 1
        res["propose"] = {"laws": len(recs), "k": a.k, "gen_secs": round(gen_secs, 1), "laws_per_sec": round(len(recs) / max(gen_secs, 1e-9), 2),
                          "new_tokens_per_sec": round(new_tokens / max(gen_secs, 1e-9)),
                          "gen_peak_alloc_gib": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2),
                          "accepted": len(wins), "by": by, "killed": sum(1 for x in recs if x.get("killed")),
                          "lora_parsed": sum(x.get("lora_parsed", 0) for x in recs), "lora_checked": sum(x.get("lora_checked", 0) for x in recs),
                          "check_secs": round(sum(x.get("secs", 0) for x in recs), 1), "hw": mon.summary("generate")}
        res["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
        mon.stop_flag = True
        (out / "proposals.json").write_text(json.dumps(props))
        (out / "checks.jsonl").write_text("".join(json.dumps(x) + "\n" for x in recs))
        (out / "wins.json").write_text(json.dumps(wins, indent=0))
        (out / "summary.json").write_text(json.dumps(res, indent=1))
        log("propose:", json.dumps({k: v for k, v in res["propose"].items() if k != "hw"}))
        print("SUMMARY " + json.dumps({"name": a.name, "load_secs": res["load_secs"], "accepted": len(wins), "by": by, "laws": len(recs)}), flush=True)
        return 0
    results, systems_of, check_cpu = {}, {}, 0.0
    for p in pending:
        for tup in p.get():
            key, how, secs = tup[0], tup[1], tup[-1]
            results[key] = how
            if len(tup) == 4 and how:
                systems_of[key] = tup[2]                    # the completed system of law + proposal (a certified artifact)
            check_cpu += secs
    pool.close()
    done = [r for r in tests if r["id"] in props]
    wins, accepted = [], []
    for r in done:
        first = True
        for n, x in enumerate(dict.fromkeys(props[r["id"]])):
            if results.get((r["id"], n)):
                w = {"id": r["id"], "law": r["law"], "winner": x, "how": results[(r["id"], n)], "rules": systems_of.get((r["id"], n))}
                accepted.append(w)
                if first:
                    wins.append(w)
                    first = False
    (out / "accepted.json").write_text(json.dumps(accepted))    # every accepted proposal with its system: input of the Level-3 check
    settled = {w["id"] for w in wins}
    res["propose"] = {"laws": len(done), "k": a.k, "gen_secs": round(gen_secs, 1), "laws_per_sec": round(len(done) / max(gen_secs, 1e-9), 2),
                      "new_tokens_per_sec": round(new_tokens / max(gen_secs, 1e-9)), "gen_peak_alloc_gib": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2),
                      "checks": len(results), "check_cpu_secs": round(check_cpu, 1), "settled": len(settled),
                      "settled_share": round(len(settled) / max(1, len(done)), 3),
                      "targets_settled": len({r.get("G") for r in done if r["id"] in settled and r.get("G")}),
                      "hw": mon.summary("generate")}
    res["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
    mon.stop_flag = True
    (out / "proposals.json").write_text(json.dumps(props))
    (out / "wins.json").write_text(json.dumps(wins, indent=0))
    (out / "summary.json").write_text(json.dumps(res, indent=1))
    log("propose:", json.dumps(res["propose"]))
    for w in wins[:12]:
        log("  settled", w["id"], "|", w["law"], "<=", w["winner"], f"[{w['how']}]")
    print("SUMMARY " + json.dumps({"name": a.name, "load_secs": res["load_secs"], "weights_gib": res["weights_gib"],
                                   "train": {k: v for k, v in res["train"].items() if k in ("steps_done", "secs", "tokens_per_sec", "loss_last3", "peak_alloc_gib")},
                                   "settled": len(settled), "laws": len(done)}), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)
