"""Phase-3 training of generative proposers on CERTIFIED artifacts of the TRAINING classes only (SG, CSG, MON, BAND, QG).

Examples (prompt from src.discover3.prompt on the public view of a training task; target = one canonical law):
  observe  a corpus law of the task's class outside POOL3 (frozen corpus K of protected.phase3, certified there)
  imply    "H -> Q" for menu items H (EQ) of the task with K |= H -> Q, kept only if the pointwise implication is
           certified valid in the class (non-vacuous, irreducible) and lies outside POOL3
  teacher  D1-style distillation: outputs of the statistical generator (C-stat) on training tasks that are certified
           valid (non-vacuous, irreducible) and nontrivial in the class (a certified symbolic teacher -> LLM student)
Systems:
  single LoRA (rank r) on all classes pooled;  routed adapter bank (D11.1): one rank-r adapter per training class
  + nearest-centroid router on base-model prompt features (temperature fitted by cross-entropy = l_route);
  shuffle=True permutes targets across examples (label-shuffled control).
    python -m src.train3 <cfg.json>      -> runs3/<id>/{spec.json, train_info.json, adapter/ or bank/<class>/, router.json}
"""
from __future__ import annotations

import json
import math
import random
import sys
import time
from pathlib import Path

import numpy as np
import torch

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3.algebra3 import TRAIN3  # noqa: E402
from protected.phase3.run3 import checker  # noqa: E402
from protected.phase3.tasks3 import corpus, implies_mask, load_train3, pool_keys, public_view  # noqa: E402

from src.discover3 import _stat, prompt, prompt_features  # noqa: E402

MODELS = Path(r"C:\Users\dimen\mdtools\models")
TARGETS = ["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"]
CACHE = LAB / "cache" / "phase3"


def _certified_in(law, c, ck):
    v = ck.valid(law, c)
    return v["valid"] and v["nonvacuous"] and not v["reduces_to"]


def build_examples(kinds=("observe", "imply"), teacher_k: int = 0, seed: int = 0) -> list:
    key = f"sft3-{'-'.join(kinds)}-t{teacher_k}-s{seed}.json"
    p = CACHE / key
    if p.exists():
        return json.loads(p.read_text())
    rng = random.Random(seed)
    ck = checker()
    pk = pool_keys()
    cp = corpus()
    obs = {c: [L.show(l) for l in cp[c] if L.show(l) not in pk] or [L.show(l) for l in cp[c]] for c in TRAIN3}
    tasks = load_train3()
    ex = []
    for t in tasks:
        c = t["class"]
        pv = public_view(t)
        if "observe" in kinds:
            ex.append({"class": c, "kind": "observe", "prompt": prompt(pv, "observe"), "target": rng.choice(obs[c])})
        if "imply" in kinds:
            Q = L.parse_canonical(t["Q"])
            imp = implies_mask(t)
            outs = []
            if Q[0] == "EQ":
                for j, hk in enumerate(t["menu"]):
                    H = L.parse_canonical(hk)
                    if not imp[j] or H[0] != "EQ":
                        continue
                    law = L.canonical(("IMP", H[1], Q[1]))
                    if law is not None and L.show(law) not in pk and _certified_in(law, c, ck):
                        outs.append(L.show(law))
            for o in outs[:2]:
                ex.append({"class": c, "kind": "imply", "prompt": prompt(pv, "imply"), "target": o})
    if teacher_k:
        props = _stat({"seed": seed + 17}, [public_view(t) for t in tasks], teacher_k)
        byid = {t["id"]: t for t in tasks}
        seen = set()
        for pr in props:
            t = byid[pr["task_id"]]
            c = t["class"]
            law = L.parse_canonical(pr["text"])
            if law is None or (c, pr["text"]) in seen:
                continue
            seen.add((c, pr["text"]))
            if _certified_in(law, c, ck) and ck.nontrivial(law)["nontrivial"]:
                ex.append({"class": c, "kind": "observe", "prompt": prompt(public_view(t), "observe"),
                           "target": pr["text"], "teacher": True})
    p.write_text(json.dumps(ex))
    return ex


# ------------------------------------------------------------------ LoRA SFT
def _batch(tok, rows):
    ids, labs = [], []
    for r in rows:
        a = tok.encode(r["prompt"], add_special_tokens=False)
        b = tok.encode(" " + r["target"] + "\n", add_special_tokens=False)
        ids.append(a + b)
        labs.append([-100] * len(a) + b)
    m = max(len(x) for x in ids)
    pad = tok.pad_token_id
    x = torch.full((len(ids), m), pad, dtype=torch.long)
    y = torch.full((len(ids), m), -100, dtype=torch.long)
    att = torch.zeros((len(ids), m), dtype=torch.long)
    for i, (a, b) in enumerate(zip(ids, labs)):
        x[i, :len(a)] = torch.tensor(a)
        y[i, :len(b)] = torch.tensor(b)
        att[i, :len(a)] = 1
    return x.cuda(), y.cuda(), att.cuda()


def train_lora(examples, model_name, r, steps, out_dir: Path, lr=2e-4, batch=16, seed=0, log=print,
               micro: int = 0) -> dict:
    """LoRA SFT.  micro > 0 (phase 4): the batch is processed in micro-batches and the LM head is applied only to the
    target positions (the same token-mean cross-entropy as the full-logit loss, without materialising full-vocabulary
    fp32 logits over the prompt: Qwen3-4B at batch 16 spilled into shared memory otherwise)."""
    from peft import LoraConfig, get_peft_model
    from transformers import AutoModelForCausalLM, AutoTokenizer
    torch.manual_seed(seed)
    rng = random.Random(seed)
    tok = AutoTokenizer.from_pretrained(MODELS / model_name)
    model = AutoModelForCausalLM.from_pretrained(MODELS / model_name, dtype=torch.bfloat16).cuda()
    model.gradient_checkpointing_enable()
    model.enable_input_require_grads()
    model = get_peft_model(model, LoraConfig(r=r, lora_alpha=2 * r, lora_dropout=0.05, target_modules=TARGETS,
                                             task_type="CAUSAL_LM"))
    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=0.0)
    model.train()
    causal = model.base_model.model                              # LoRA-injected causal LM: backbone + head
    t0, hist = time.time(), []
    for step in range(steps):
        lr_t = lr * min(1.0, (step + 1) / 10) * (0.5 * (1 + math.cos(math.pi * step / steps)))
        for g in opt.param_groups:
            g["lr"] = lr_t
        x, y, att = _batch(tok, rng.sample(examples, min(batch, len(examples))))
        if micro:
            n_tok = int((y[:, 1:] != -100).sum())
            lv = 0.0
            for s0 in range(0, x.shape[0], micro):
                xs, ys, ats = x[s0:s0 + micro], y[s0:s0 + micro], att[s0:s0 + micro]
                h = causal.model(input_ids=xs, attention_mask=ats).last_hidden_state[:, :-1]
                lab = ys[:, 1:]
                sel = lab != -100
                part = torch.nn.functional.cross_entropy(causal.lm_head(h[sel]).float(), lab[sel],
                                                         reduction="sum") / n_tok
                part.backward()
                lv += float(part.detach())
            hist.append(lv)
        else:
            out = model(input_ids=x, attention_mask=att, labels=y)
            out.loss.backward()
            hist.append(float(out.loss))
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        if (step + 1) % 50 == 0:
            log(json.dumps({"step": step + 1, "loss_last50": round(float(np.mean(hist[-50:])), 4),
                            "seconds": round(time.time() - t0, 1)}))
    out_dir.mkdir(parents=True, exist_ok=True)
    model.save_pretrained(str(out_dir))
    info = {"steps": steps, "r": r, "n_examples": len(examples), "seconds": round(time.time() - t0, 1),
            "loss_first10": float(np.mean(hist[:10])), "loss_last10": float(np.mean(hist[-10:])),
            "peak_vram_gb": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2)}
    del model, opt
    torch.cuda.empty_cache()
    log(json.dumps(info))
    return info


def fit_router(model_name, examples, out_path: Path, n_per_class=200, seed=0) -> dict:
    """nearest-centroid router on base-model prompt features; temperature by cross-entropy (l_route)."""
    from transformers import AutoModelForCausalLM, AutoTokenizer
    rng = random.Random(seed)
    tok = AutoTokenizer.from_pretrained(MODELS / model_name)
    tok.padding_side = "left"
    model = AutoModelForCausalLM.from_pretrained(MODELS / model_name, dtype=torch.bfloat16).cuda().eval()
    by = {}
    for e in examples:
        by.setdefault(e["class"], []).append(e["prompt"])
    names = sorted(by)
    feats, labels = [], []
    for i, c in enumerate(names):
        ps = rng.sample(by[c], min(n_per_class, len(by[c])))
        feats.append(prompt_features(model, tok, ps))
        labels += [i] * len(ps)
    F = np.concatenate(feats)
    y = np.array(labels)
    half = np.arange(len(y)) % 2 == 0                               # fit centroids on half, temperature on the rest
    C = np.stack([F[half & (y == i)].mean(0) for i in range(len(names))])
    C = C / np.linalg.norm(C, axis=1, keepdims=True)
    best = None
    for tau in [1, 2, 5, 10, 20, 50, 100, 200, 500]:
        lg = tau * F[~half] @ C.T
        lg = lg - lg.max(1, keepdims=True)
        ce = float(-(lg[np.arange((~half).sum()), y[~half]] - np.log(np.exp(lg).sum(1))).mean())
        if best is None or ce < best[1]:
            best = (tau, ce)
    acc = float(((F[~half] @ C.T).argmax(1) == y[~half]).mean())
    C = np.stack([F[y == i].mean(0) for i in range(len(names))])
    C = C / np.linalg.norm(C, axis=1, keepdims=True)
    router = {"centroids": {c: C[i].tolist() for i, c in enumerate(names)}, "tau": best[0],
              "l_route_heldout": best[1], "acc_heldout": acc}
    out_path.write_text(json.dumps(router))
    del model
    torch.cuda.empty_cache()
    return {k: v for k, v in router.items() if k != "centroids"}


def main(cfg_path):
    cfg = json.loads(Path(cfg_path).read_text(encoding="utf-8-sig"))
    rid = cfg["id"]
    out = LAB / "runs3" / rid
    out.mkdir(parents=True, exist_ok=True)
    ex = build_examples(tuple(cfg.get("kinds", ["observe", "imply"])), cfg.get("teacher_k", 0), cfg.get("data_seed", 0))
    if cfg.get("shuffle"):
        rng = random.Random(cfg.get("seed", 0) + 99)
        tg = [e["target"] for e in ex]
        rng.shuffle(tg)
        ex = [{**e, "target": t} for e, t in zip(ex, tg)]
    info = {"n_examples": len(ex), "by_kind": {k: sum(1 for e in ex if e["kind"] == k) for k in ("observe", "imply")},
            "teacher": sum(1 for e in ex if e.get("teacher"))}
    spec = {"id": rid, "type": "llm", "model": cfg["model"], "prompt_version": "p3v1",
            "kinds": cfg.get("gen_kinds", ["observe", "imply"]), "temperature": cfg.get("temperature", 0.9),
            "top_p": 0.95, "max_new_tokens": 40, "seed": cfg.get("gen_seed", 0)}
    if cfg.get("control"):
        spec["control"] = cfg["control"]
    if cfg["system"] == "single":
        info["train"] = train_lora(ex, cfg["model"], cfg["r"], cfg["steps"], out / "adapter", cfg.get("lr", 2e-4),
                                   cfg.get("batch", 16), cfg.get("seed", 0), micro=cfg.get("micro_batch", 0))
        spec["adapter"] = f"runs3/{rid}/adapter"
    else:
        tot = len(ex)
        info["train"] = {}
        adapters = {}
        for c in TRAIN3:
            exc = [e for e in ex if e["class"] == c]
            st = max(20, round(cfg["steps"] * len(exc) / tot))
            info["train"][c] = train_lora(exc, cfg["model"], cfg["r"], st, out / "bank" / c, cfg.get("lr", 2e-4),
                                          cfg.get("batch", 16), cfg.get("seed", 0), micro=cfg.get("micro_batch", 0))
            adapters[c] = f"runs3/{rid}/bank/{c}"
        info["router"] = fit_router(cfg["model"], ex, out / "router.json")
        spec["bank"] = {"adapters": adapters, "router": f"runs3/{rid}/router.json", "top": cfg.get("top", 2)}
    (out / "spec.json").write_text(json.dumps(spec, indent=1))
    (out / "train_info.json").write_text(json.dumps(info, indent=1))
    print(json.dumps(info, indent=1))
    return spec


if __name__ == "__main__":
    main(sys.argv[1])
