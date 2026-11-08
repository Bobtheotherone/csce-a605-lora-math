"""Tests for the mutable research code: off-switch == incumbent (bit-for-bit), batch == single equivalence,
canonical-order restoration, symbolic search sanity."""
from __future__ import annotations

import random

import numpy as np
import pytest

from protected.data import load_fde, load_repair, public_view
from src import evaluate as E
from src import symbolic
from src.prompts import DEFAULT_REPAIR, fde_prompt, repair_prompt


@pytest.fixture(scope="module")
def tasks():
    return load_repair("search", "B")[:40]


def test_prompt_off_switch_bit_for_bit(tasks):
    for t in tasks:
        p0, o0 = repair_prompt(t)
        p1, o1 = repair_prompt(t, dict(DEFAULT_REPAIR))
        p2, o2 = repair_prompt(public_view(t))
        assert p0 == p1 == p2 and o0 == o1 == o2 == list(range(len(t["candidates"])))


def test_shuffle_restores_canonical_order(tasks):
    for t in tasks:
        p, order = repair_prompt(t, {"shuffle": True, "shuffle_seed": 3})
        assert sorted(order) == list(range(len(t["candidates"])))
        raw = np.arange(22, dtype=np.float32)          # fake logit = display position
        s = np.full(len(t["candidates"]), np.nan)
        for k, j in enumerate(order):
            s[j] = raw[k]
        for j in range(len(t["candidates"])):
            assert s[j] == order.index(j)


def test_hybrid_off_is_identity(tasks):
    s = np.random.default_rng(0).normal(size=len(tasks[0]["candidates"]))
    assert np.array_equal(E.combine(tasks[0], s, None), s)
    assert np.array_equal(E.combine(tasks[0], s, {}), s)


def test_train_switches_off(tasks):
    from src.train import DEFAULTS, train_labels
    for t in tasks:
        assert train_labels(t, dict(DEFAULTS)) == t["valid"]
        fake = train_labels(t, {**DEFAULTS, "label_shuffle": True})
        assert len(fake) == len(t["valid"]) and fake == train_labels(t, {**DEFAULTS, "label_shuffle": True})
    for k in ["label_shuffle", "t64_mask", "shuffle_aug", "base_adapter", "retention_probe", "nullspace"]:
        assert not DEFAULTS[k]
    assert DEFAULTS["cf_weight"] == 0 and DEFAULTS["ret_weight"] == 0 and DEFAULTS.get("ar_weight", 0) == 0


def test_t64_prior_matches_theorem(tasks):
    for t in tasks:
        pr = E.t64_prior(t)
        assert all(pr[j] == 1 for j in t["valid"])          # every certified repair survives T6.4 pruning


def test_count_keyset_off_switch(tasks):
    """key_set v1 (default) is the accepted K1 model bit-for-bit; v2 only adds keys."""
    from src.countmodel import CountModel, keys
    tr = load_repair("search", "A")[:300]
    a, b = CountModel(0.5).fit(tr), CountModel(0.5, key_set="v1").fit(tr)
    for t in tasks:
        assert np.array_equal(a.score(t), b.score(t))
        for H in t["candidates"]:
            assert keys(t, H) == keys(t, H, "v1") and keys(t, H, "v2")[:len(keys(t, H))] == keys(t, H)


def test_stack_scores_need_no_labels(tasks):
    """the gate scorer for K2 gives identical scores on public views (labels stripped) and on full tasks."""
    cfg = {"type": "stack", "key_set": "v2", "reg": 1e-3, "k": 5, "fit_folds": ["A"]}
    full = E.score_for_gate(cfg, tasks[:20], "repair")
    pub = E.score_for_gate(cfg, [public_view(t) for t in tasks[:20]], "repair")
    assert all(np.array_equal(x, y) for x, y in zip(full, pub))


def test_countermodel_memory_is_sound():
    """T6.4 + T5.7: a stored realised countermodel never refutes a certified repair (checked on whole fold B)."""
    from src.cmmemory import Memory
    mem = Memory().add(load_repair("search", "A"))
    for t in load_repair("search", "B"):
        ref = mem.refuted(t)
        assert not any(ref[j] for j in t["valid"]), t["id"]


def test_memory_off_switch_is_k2(tasks):
    cfg = {"type": "stack", "key_set": "v2", "reg": 1e-3, "k": 5, "fit_folds": ["A"]}
    a = E.score_for_gate(cfg, tasks[:15], "repair")
    b = E.score_for_gate({**cfg, "memory": False}, tasks[:15], "repair")
    assert all(np.array_equal(x, y) for x, y in zip(a, b))


def test_fde_prompt_public_only():
    r = load_fde("search", "B")[0]
    assert fde_prompt(r) == fde_prompt(public_view(r))


def test_symbolic_fit_and_bound():
    rng = np.random.default_rng(0)
    X = {"a": rng.uniform(0, 2, 400), "b": rng.uniform(0, 2, 400)}
    y = X["a"] + X["b"]
    r = symbolic.gp(X, y, mode="fit", lam=1e-3, pop=200, gens=60, seed=1, time_cap=20)
    assert r["raw"] < 0.05
    r = symbolic.gp(X, y, mode="bound", lam=1e-3, pop=200, gens=40, seed=2, time_cap=20)
    f = symbolic.ev(r["tree"], X)
    assert np.all(y <= f + 1e-9)


# ------------------------------------------------------------------ GPU tests
torch = pytest.importorskip("torch")
gpu = pytest.mark.skipif(not torch.cuda.is_available(), reason="needs CUDA")


@gpu
def test_batch_equals_single_and_fresh_lora_equals_base(tasks):
    from peft import LoraConfig, get_peft_model
    from src import lm
    model, tok = lm.load("Qwen3-0.6B")
    prompts = [repair_prompt(t)[0] for t in tasks[:6]]
    batch = lm.score_all(model, tok, prompts, 22)
    single = np.stack([lm.score_all(model, tok, [p], 22)[0] for p in prompts])
    assert np.max(np.abs(batch - single)) < 0.15
    assert np.array_equal(batch.argmax(1), single.argmax(1))
    # a freshly initialised LoRA (B = 0) is the off-switch: identical scores, bit-for-bit
    pm = get_peft_model(model, LoraConfig(r=8, lora_alpha=16, target_modules=["q_proj", "down_proj"],
                                          task_type="CAUSAL_LM"))
    pm.eval()
    again = lm.score_all(pm, tok, prompts, 22)
    assert np.array_equal(again, batch)
