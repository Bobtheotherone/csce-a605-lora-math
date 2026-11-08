"""RL from verifier rewards on the TRAINING classes only (group-baseline REINFORCE, G samples per prompt).

Starting from a single-LoRA spec, each step samples B training-task prompts (kinds as in the spec), draws G
completions per prompt, certifies each parsed law in the task's (training) class with the frozen checker and uses
    reward = 1.0 certified (ii)-(iv) | 0.3 valid & nontrivial but not novel | 0.1 parsed but invalid | -0.1 unparsed
(pool laws count as 'parsed but invalid': they cannot be discoveries); advantage = reward - mean over the G samples.
Loss = - sum_t adv * log p(token_t) / (G * B), LoRA parameters only.  Never touches held-out classes.
    python -m src.rl3 <cfg.json>   cfg: {"id", "init": "runs3/<id>/spec.json", "steps", "B", "G", "lr", "seed"}
"""
from __future__ import annotations

import json
import random
import sys
import time
from pathlib import Path

import numpy as np
import torch

LAB = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LAB))

from protected.phase3 import laws3 as L  # noqa: E402
from protected.phase3.run3 import checker  # noqa: E402
from protected.phase3.tasks3 import load_train3, pool_keys, public_view  # noqa: E402

from src.discover3 import prompt, repair_text  # noqa: E402

MODELS = Path(r"C:\Users\dimen\mdtools\models")


def reward(text, cls, ck, pk, cache):
    s = repair_text(text)
    if s is None:
        return -0.1
    if s in pk:
        return 0.1
    k = (cls, s)
    if k not in cache:
        r = ck.certify(L.parse_canonical(s), cls)
        cache[k] = 1.0 if r["status"] == "certified" else (0.3 if r["status"] == "not_novel" else 0.1)
    return cache[k]


def main(cfg_path):
    from peft import PeftModel
    from transformers import AutoModelForCausalLM, AutoTokenizer
    cfg = json.loads(Path(cfg_path).read_text(encoding="utf-8-sig"))
    init = json.loads((LAB / cfg["init"]).read_text())
    rng = random.Random(cfg.get("seed", 0))
    torch.manual_seed(cfg.get("seed", 0))
    tok = AutoTokenizer.from_pretrained(MODELS / init["model"])
    tok.padding_side = "left"
    base = AutoModelForCausalLM.from_pretrained(MODELS / init["model"], dtype=torch.bfloat16).cuda()
    model = PeftModel.from_pretrained(base, str(LAB / init["adapter"]), is_trainable=True)
    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=cfg.get("lr", 1e-5))
    tasks = [public_view(t) for t in load_train3()]
    ck, pk, cache = checker(), pool_keys(), {}
    kinds = init.get("kinds", ["observe"])
    B, G = cfg.get("B", 8), cfg.get("G", 16)
    hist, t0 = [], time.time()
    for step in range(cfg["steps"]):
        batch = rng.sample(tasks, B)
        prompts = [prompt(t, rng.choice(kinds)) for t in batch]
        model.eval()
        enc = tok(prompts, return_tensors="pt", padding=True).to("cuda")
        with torch.no_grad():
            g = model.generate(**enc, do_sample=True, temperature=1.0, top_p=1.0, top_k=None, max_new_tokens=40,
                               num_return_sequences=G, pad_token_id=tok.pad_token_id, stop_strings=["\n"],
                               tokenizer=tok)
        P = enc["input_ids"].shape[1]
        texts = tok.batch_decode(g[:, P:], skip_special_tokens=True)
        r = np.array([reward(x, batch[i // G]["class"], ck, pk, cache) for i, x in enumerate(texts)]).reshape(B, G)
        adv = torch.tensor((r - r.mean(1, keepdims=True)).reshape(-1), dtype=torch.float32, device="cuda")
        model.train()
        att = (g != tok.pad_token_id).long()
        att[:, :P] = enc["attention_mask"].repeat_interleave(G, 0)
        causal = model.base_model.model                      # LoRA-injected causal LM: backbone + head
        loss_val = 0.0
        mb = int(cfg.get("micro_batch", 16))
        for s0 in range(0, g.shape[0], mb):                  # micro-batches; head applied to generated positions only
            gs, ats = g[s0:s0 + mb], att[s0:s0 + mb]
            h = causal.model(input_ids=gs, attention_mask=ats).last_hidden_state[:, P - 1:-1]
            logits = causal.lm_head(h).float()
            lp = torch.log_softmax(logits, -1).gather(-1, gs[:, P:].unsqueeze(-1)).squeeze(-1)
            mask = ats[:, P:].float()
            part = -(adv[s0:s0 + mb, None] * lp * mask).sum() / (B * G)
            part.backward()
            loss_val += float(part)
            del h, logits, lp
        loss = torch.tensor(loss_val)
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        opt.zero_grad(set_to_none=True)
        hist.append({"step": step, "mean_reward": float(r.mean()), "certified": int((r == 1.0).sum()),
                     "loss": float(loss), "seconds": round(time.time() - t0, 1)})
        print(json.dumps(hist[-1]), flush=True)
    out = LAB / "runs3" / cfg["id"]
    model.save_pretrained(str(out / "adapter"))
    spec = {**init, "id": cfg["id"], "adapter": f"runs3/{cfg['id']}/adapter"}
    spec.pop("control", None)
    (out / "spec.json").write_text(json.dumps(spec, indent=1))
    (out / "train_info.json").write_text(json.dumps({"rl": hist, "cfg": cfg}, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
