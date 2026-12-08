"""Routing smoke test (2026-11-22, AMD box, about 4.5 minutes): the LoRA ORDERS the symbolic mask search.

The system under test is the hedged, prior-ordered search derived on 2026-11-22: the discoverer is the phase-6
symbolic arm of the clause channel (every mask clause of the law, exact checker); the LoRA is called once per law and
only decides the ORDER in which the masks are checked (cell k = one mask, p_k = the adapter's probability of that mask
program's text given the law).  Nothing the adapter says is accepted without the exact checker.

Measured per law, on the 16 laws of run 10 slice 0 (9 with a symbolic mask model on record, 7 without):
  default order   position and seconds of the first accepted mask in the symbolic arm's own order (size ascending)
  LoRA order      the same, masks sorted by the adapter's probability (highest first), plus the seconds of the call
  pays            call + 2 * LoRA-order seconds < default seconds   (the system with half of the budget on each arm)
The two orders of one law are checked at the same moment on separate CPU workers, each in its own process.
  python -m p8.route_smoke run --model M --adapter runs8/strix/r10_train1/lora --name r12_route
  python -m p8.route_smoke run --dry --n 3 --cap 4 --deadline 40 --name dry      (no GPU: plumbing test)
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
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

T0 = time.time()
LAB = Path(__file__).resolve().parents[1]
MB = 20000
# run 10 slice 0 (runs8/clause/targets.json, entries 0..15); third field: 1 = a symbolic mask model is on record
# (budget probe of 2026-11-20 or run 10 on the box), 0 = run 10 accepted nothing for it at 35 s
LAWS = [
    ("hunt:H2560", "x = y*((y*(x*(y*x)))*((x*z)*y))", 1),
    ("hunt:H1066", "x = y*((x*(y*y))*(((x*z)*y)*y))", 1),
    ("hunt:H1803", "x = (y*(((y*y)*(y*(z*(x*y))))*x))*y", 1),
    ("hunt:H3521", "x = y*(y*(x*(((y*x)*y)*((y*z)*y))))", 1),
    ("hunt:H2308", "x = (y*((((x*y)*x)*(y*(z*y)))*x))*y", 1),
    ("hunt:H0488", "x = (((y*(((x*y)*y)*z))*x)*(y*y))*y", 1),
    ("hunt:H0455", "x = (y*(((y*z)*(y*(y*(w*y))))*x))*y", 1),
    ("open_all:O0798", "x = ((y*x)*((y*y)*((x*x)*(z*x))))*y", 1),
    ("open_all:O1593", "x = y*(x*(y*((z*x)*((x*(w*y))*y))))", 1),
    ("open_all:O0172", "x = ((((y*z)*y)*x)*(y*w))*(y*(x*z))", 0),
    ("open_all:O1554", "x = y*(x*(y*((((y*z)*(w*z))*x)*y)))", 0),
    ("open_all:O1509", "x = y*(x*((z*y)*(((w*(z*w))*x)*y)))", 0),
    ("open_all:O0354", "x = (((y*x)*((x*x)*((z*w)*z)))*y)*y", 0),
    ("open_all:O0178", "x = ((((y*z)*y)*y)*x)*((x*y)*y)", 0),
    ("open_all:O0810", "x = ((y*x)*(y*((x*z)*(z*(w*w)))))*z", 0),
    ("open_all:O0229", "x = (((y*((x*y)*z))*x)*y)*(x*y)", 0),
]


def log(*x):
    print(time.strftime("%H:%M:%S"), f"[{time.time() - T0:5.0f} s]", *x, flush=True)


def candidates(law_text: str) -> list:
    """the symbolic arm's mask cells in its own order: per usable orientation, every mask (size ascending)"""
    from protected.phase5.terms5 import dual, parse_law, show_law
    from protected.phase6 import clausedsl6 as D
    from p8 import variants as V
    L = parse_law(law_text)
    out = []
    for o, LL in (("law", L), ("dual", dual(L))):
        if not D.x_ok(LL):
            continue
        ms = [list(m) for m in V.all_masks(LL)]
        out.append({"o": o, "law": show_law(LL), "masks": ms,
                    "texts": [V.text(LL, [V.base_clause(LL, tuple(m))]) for m in ms] if not out else None})
    return out


def cmd_job(a):
    """one law, one order of mask cells, in this process: the exact checker until the first accept or the cap"""
    from protected.phase5.terms5 import parse_law
    from p8 import variants as V
    sp = json.loads(Path(a.spec).read_text())
    t0 = time.time()
    s = V.Search(parse_law(sp["law"]), MB, 2)
    rec = {"accepted": False, "timeout": False}
    for o, m in sp["order"]:
        if time.time() - t0 > sp["cap"]:
            rec["timeout"] = True
            break
        LL = s.orient[o]
        prog = [V.base_clause(LL, tuple(m))]
        ok, _ = s.check(o, prog)
        if ok:
            rec.update(accepted=True, o=o, mask=list(m), program=V.text(LL, prog))
            break
    rec.update(calls=s.calls, secs=round(time.time() - t0, 2))
    print("REC " + json.dumps(rec), flush=True)
    return 0


def run_job(out: Path, tag: str, law: str, order: list, cap: float) -> dict:
    f = out / f"spec_{tag}.json"
    f.write_text(json.dumps({"law": law, "order": order, "cap": cap}))
    t = time.time()
    try:
        cp = subprocess.run([sys.executable, "-m", "p8.route_smoke", "job", "--spec", str(f)], capture_output=True,
                            text=True, timeout=cap + 6, cwd=str(LAB))
        for line in cp.stdout.splitlines():
            if line.startswith("REC "):
                return json.loads(line[4:])
        return {"accepted": False, "error": (cp.stderr or "")[-300:], "secs": round(time.time() - t, 1)}
    except subprocess.TimeoutExpired:
        return {"accepted": False, "killed": True, "secs": round(time.time() - t, 1)}


def cmd_run(a):
    out = LAB / "runs8" / "strix" / a.name
    out.mkdir(parents=True, exist_ok=True)
    laws = [{"id": i, "law": s, "known": k, "tag": i.replace(":", "_")} for i, s, k in LAWS[:a.n]]
    pool = ThreadPoolExecutor(a.workers)
    for r in laws:
        r["cand"] = candidates(r["law"])
        r["default"] = [[c["o"], m] for c in r["cand"] for m in c["masks"]]
        r["f0"] = pool.submit(run_job, out, r["tag"] + "_d0", r["law"], r["default"], a.cap)   # runs while the model loads
    log(f"{len(laws)} laws; mask cells per law (first orientation): {[len(r['cand'][0]['masks']) for r in laws]}")

    # ---------------------------------------------------------------- the adapter
    if a.dry:
        score = lambda prompt, texts: [-float(len(t)) for t in texts]
    else:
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
        free, total = torch.cuda.mem_get_info()
        used = (total - free) / 2 ** 30
        log(f"GPU memory already in use: {used:.1f} GiB")
        if used > 6:
            log("GPU is busy: NOT starting")
            os._exit(1)
        from unsloth import FastLanguageModel
        t = time.time()
        model, tok = FastLanguageModel.from_pretrained(model_name=a.model, max_seq_length=256, dtype=torch.bfloat16, load_in_4bit=False)
        tok = getattr(tok, "tokenizer", tok)
        log(f"loaded {a.model} in {time.time() - t:.1f} s")
        model = FastLanguageModel.get_peft_model(
            model, r=32, lora_alpha=64, lora_dropout=0.0, bias="none", use_gradient_checkpointing=False, random_state=0,
            target_modules=["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"])
        from safetensors.torch import load_file
        from peft import set_peft_model_state_dict
        r_ = set_peft_model_state_dict(model, load_file(str(Path(a.adapter) / "adapter_model.safetensors")))
        log(f"adapter loaded from {a.adapter}; unexpected keys {len(getattr(r_, 'unexpected_keys', []) or [])}")
        model.eval()
        dev = next(model.parameters()).device
        pad = tok.pad_token_id if tok.pad_token_id is not None else tok.eos_token_id
        enc_s = lambda s: tok(s, add_special_tokens=False)["input_ids"]
        state = {"bs": a.batch}

        def score(prompt, texts):
            """log-probability of each program text given the prompt, tokenised exactly as the training rows were"""
            x = enc_s(prompt)
            ys = [enc_s(" " + t + "\n") for t in texts]
            idx = sorted(range(len(ys)), key=lambda i: len(ys[i]))
            res = [0.0] * len(ys)
            s0 = 0
            while s0 < len(idx):
                part = idx[s0:s0 + state["bs"]]
                L = len(x) + max(len(ys[i]) for i in part)
                ids = torch.full((len(part), L), pad, dtype=torch.long, device=dev)
                att = torch.zeros((len(part), L), dtype=torch.long, device=dev)
                for j, i in enumerate(part):
                    z = x + ys[i]
                    ids[j, :len(z)] = torch.tensor(z, device=dev)
                    att[j, :len(z)] = 1
                try:
                    with torch.no_grad():
                        lg = model(input_ids=ids, attention_mask=att).logits
                        for j, i in enumerate(part):
                            y = torch.tensor(ys[i], device=dev)
                            lp = F.log_softmax(lg[j, len(x) - 1:len(x) - 1 + len(y)].float(), dim=-1)
                            res[i] = float(lp.gather(1, y[:, None]).sum())
                    del lg
                except RuntimeError as e:
                    if "out of memory" not in str(e).lower() or state["bs"] <= 2:
                        raise
                    torch.cuda.empty_cache()
                    state["bs"] //= 2
                    log(f"out of GPU memory: scoring batch now {state['bs']}")
                    continue
                s0 += len(part)
            return res

    # ---------------------------------------------------------------- route
    from p8.clausebox import prompt as make_prompt
    for r in laws:
        r["d0"] = r["f0"].result()
    todo = [r for r in laws if r["known"] or r["d0"].get("accepted")] + \
           [r for r in laws if not (r["known"] or r["d0"].get("accepted")) and (r["d0"].get("timeout") or r["d0"].get("killed"))]
    log(f"default order during the load: accepted {sum(bool(r['d0'].get('accepted')) for r in laws)} of {len(laws)}; "
        f"to route: {len(todo)} (laws whose masks were all checked and rejected are skipped)")
    for r in todo:
        el = time.time() - T0
        if el > a.deadline - 30:
            log(f"time: routing stops before {r['id']}")
            break
        c0 = r["cand"][0]
        t = time.time()
        try:
            lp = score(make_prompt(c0["law"]), c0["texts"])
        except Exception as e:                    # the table of what was measured is still printed
            log(f"scoring failed at {r['id']}: {repr(e)[:300]}")
            break
        r["call_secs"] = round(time.time() - t, 1)
        k = sorted(range(len(lp)), key=lambda i: -lp[i])
        mx = max(lp)
        z = sum(math.exp(v - mx) for v in lp)
        r["p"] = [math.exp(v - mx) / z for v in lp]
        r["rank_of"] = {i: n + 1 for n, i in enumerate(k)}
        order = [[c0["o"], c0["masks"][i]] for i in k] + [[c["o"], m] for c in r["cand"][1:] for m in c["masks"]]
        cap = max(5.0, min(a.cap, a.deadline - 4 - (time.time() - T0)))
        r["fl"] = pool.submit(run_job, out, r["tag"] + "_lora", r["law"], order, cap)
        r["fd"] = pool.submit(run_job, out, r["tag"] + "_d1", r["law"], r["default"], cap)     # same moment, same cap
        log(f"{r['id']}: {len(lp)} cells scored in {r['call_secs']} s; top cell p = {max(r['p']):.3f}")

    # ---------------------------------------------------------------- table
    rows, summ = [], {"scored": 0, "both": 0, "lift2": 0, "pays": 0, "new": 0, "lost": 0}
    for r in laws:
        row = {"id": r["id"], "known": r["known"], "cells": len(r["cand"][0]["masks"]), "default_load": r["d0"]}
        if "fl" in r:
            lo, d1 = r["fl"].result(), r["fd"].result()
            row.update(lora=lo, default=d1, call_secs=r["call_secs"])
            summ["scored"] += 1
            ans = d1 if d1.get("accepted") else (r["d0"] if r["d0"].get("accepted") else None)
            if ans and ans["o"] == r["cand"][0]["o"]:
                i = r["cand"][0]["masks"].index(ans["mask"])
                row.update(answer_rank=r["rank_of"][i], answer_p=round(r["p"][i], 4), answer_default_pos=ans["calls"])
            if lo.get("accepted") and d1.get("accepted"):
                summ["both"] += 1
                row["lift_calls"] = round(d1["calls"] / max(1, lo["calls"]), 2)
                row["system_secs"] = round(r["call_secs"] + 2 * min(lo["secs"], d1["secs"]), 1)
                row["pays"] = row["system_secs"] < d1["secs"]
                summ["lift2"] += row["lift_calls"] >= 2
                summ["pays"] += row["pays"]
            elif lo.get("accepted"):
                summ["new"] += 1
            elif d1.get("accepted"):
                summ["lost"] += 1
        rows.append(row)
        f = lambda x: "-" if x is None else (f"pos {x['calls']} in {x['secs']} s" if x.get("accepted") else
                                             ("killed" if x.get("killed") else f"none ({x.get('calls')} checked, {'time' if x.get('timeout') else 'all'})"))
        print(f"ROUTE {r['id']:15s} cells {row['cells']:3d} | default {f(row.get('default') or r['d0'])} | LoRA order {f(row.get('lora'))}"
              f" | call {row.get('call_secs', '-')} s | answer rank {row.get('answer_rank', '-')} p {row.get('answer_p', '-')}"
              f" | lift {row.get('lift_calls', '-')} | pays {row.get('pays', '-')}", flush=True)
    ranks = sorted(x["answer_rank"] / x["cells"] for x in rows if "answer_rank" in x)
    summ["median_answer_rank_fraction"] = round(ranks[len(ranks) // 2], 3) if ranks else None
    print(f"RESULT route smoke: routed {summ['scored']} laws; accepted in both orders {summ['both']}; "
          f"LoRA order at least 2x fewer checks on {summ['lift2']}; pays for its call on {summ['pays']}; "
          f"accepted ONLY in the LoRA order {summ['new']}; ONLY in the default order {summ['lost']}; "
          f"median rank of the accepted mask under the LoRA = {summ['median_answer_rank_fraction']} of the cells "
          f"(0.5 = no information)", flush=True)
    (out / "summary.json").write_text(json.dumps({"args": vars(a), "summary": summ, "rows": rows,
                                                  "finished": time.strftime("%Y-%m-%d %H:%M:%S")}, indent=1))
    log("done")
    sys.stdout.flush()
    os._exit(0)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "job"])
    ap.add_argument("--spec", default="")
    ap.add_argument("--model", default="/home/user/strix_lora/models/Qwen3.5-27B")
    ap.add_argument("--adapter", default="")
    ap.add_argument("--name", default="r12_route")
    ap.add_argument("--n", type=int, default=16)
    ap.add_argument("--cap", type=float, default=25.0, help="seconds of exact checking per law and order")
    ap.add_argument("--deadline", type=float, default=262.0, help="seconds after start by which the table is printed")
    ap.add_argument("--batch", type=int, default=16)
    ap.add_argument("--workers", type=int, default=26)
    ap.add_argument("--dry", action="store_true", help="no model: order by text length (plumbing test)")
    a = ap.parse_args(argv)
    return globals()["cmd_" + a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
