"""Model loading and option scoring.  An item is scored by ONE forward pass: the prompt ends with "Answer:"
and the score of option k is the next-token logit of the letter " <k>" at the last prompt position
(right padding + gather of the last real position, so padding never changes a row; length bucketing)."""
from __future__ import annotations

from pathlib import Path

import torch

from .prompts import LETTERS

MODELS = Path(r"C:\Users\dimen\mdtools\models")


def load(name: str = "Qwen3-0.6B", adapter: str | None = None, device: str = "cuda", trainable: bool = False,
         merge: bool = True, base_adapter: str | None = None, dtype: str = "bf16"):
    """merge=True folds the adapter into the weights for fast scoring (bf16 rounding of W + sBA);
    merge=False keeps the exact unmerged algebra (needed for exact-retention measurements, T11.7).
    base_adapter: an earlier adapter merged into the base FIRST (theta_0 of a continual-learning step).
    dtype: 'bf16' (default) or 'fp32' (exact-retention measurements without bf16 rounding)."""
    from transformers import AutoModelForCausalLM, AutoTokenizer
    tok = AutoTokenizer.from_pretrained(MODELS / name)
    dt = torch.float32 if dtype == "fp32" else torch.bfloat16
    model = AutoModelForCausalLM.from_pretrained(MODELS / name, dtype=dt).to(device)
    if base_adapter:
        from peft import PeftModel
        model = PeftModel.from_pretrained(model, base_adapter).merge_and_unload()
    if adapter:
        from peft import PeftModel
        model = PeftModel.from_pretrained(model, adapter, is_trainable=trainable)
        if merge and not trainable:
            model = model.merge_and_unload()
    model.eval()
    return model, tok


def parts(model):
    """(backbone, lm_head) for a plain or PEFT-wrapped causal LM (LoRA layers live inside the backbone)."""
    causal = model
    if hasattr(model, "get_base_model"):
        causal = model.get_base_model()
    return causal.model, causal.lm_head


def letter_ids(tok, n: int = 26) -> list:
    ids = [tok.encode(" " + L, add_special_tokens=False) for L in LETTERS[:n]]
    assert all(len(i) == 1 for i in ids), "letter options must be single tokens"
    return [i[0] for i in ids]


def encode(tok, prompts: list) -> list:
    return [tok.encode(p, add_special_tokens=False) for p in prompts]


def option_logits(model, tok, ids_list: list, n_opts: int, batch_rows: list, device: str = "cuda"):
    """forward one batch (indices batch_rows into ids_list); returns float32 [B, n_opts] letter logits
    (with grad if enabled)."""
    backbone, head = parts(model)
    lids = torch.tensor(letter_ids(tok, n_opts), device=device)
    lens = [len(ids_list[i]) for i in batch_rows]
    L = max(lens)
    pad = tok.pad_token_id if tok.pad_token_id is not None else 0
    x = torch.full((len(batch_rows), L), pad, dtype=torch.long)
    m = torch.zeros((len(batch_rows), L), dtype=torch.long)
    for r, i in enumerate(batch_rows):
        x[r, :lens[r]] = torch.tensor(ids_list[i])
        m[r, :lens[r]] = 1
    x, m = x.to(device), m.to(device)
    h = backbone(input_ids=x, attention_mask=m).last_hidden_state
    last = h[torch.arange(len(batch_rows), device=device), torch.tensor(lens, device=device) - 1]
    W = head.weight[lids]
    return last.float() @ W.float().T


@torch.no_grad()
def score_all(model, tok, prompts: list, n_opts: int, max_tokens_per_batch: int = 48000, device: str = "cuda"):
    """letter logits for every prompt, float32 numpy [N, n_opts]; length-bucketed batches."""
    import numpy as np
    if next(model.parameters()).dtype == torch.float32:
        max_tokens_per_batch = min(max_tokens_per_batch, 8000)      # fp32: avoid allocator blow-up / WDDM paging
    ids_list = encode(tok, prompts)
    order = sorted(range(len(ids_list)), key=lambda i: len(ids_list[i]))
    out = np.zeros((len(prompts), n_opts), dtype=np.float32)
    i = 0
    while i < len(order):
        j = i
        while j < len(order) and (j - i + 1) * len(ids_list[order[j]]) <= max_tokens_per_batch:
            j += 1
        j = max(j, i + 1)
        rows = order[i:j]
        out[rows] = option_logits(model, tok, ids_list, n_opts, rows, device).cpu().numpy()
        i = j
    return out
