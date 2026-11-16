"""runtime-review: CPU-only tests of the sampling path (src/qwen5.py as called by p8/arm8.py).

No model is loaded and torch.cuda is never touched: the tokenizer comes from the `tokenizers` library, and the REAL
src.qwen5.generate / token_tables run on CPU with a tiny fake model through runs8/agents/runtime-review/rr_lib.py
(a proxy that maps device='cuda' to 'cpu').
  python -m pytest tests8/test_runtime_review.py -q
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import pytest

LAB = Path(__file__).resolve().parents[1]
HERE = LAB / "runs8" / "agents" / "runtime-review"
_spec = importlib.util.spec_from_file_location("rr_lib", HERE / "rr_lib.py")
RR = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(RR)

from protected.phase5.terms5 import parse_law          # noqa: E402
from p8 import steps8 as S                              # noqa: E402

K, CHUNK, BUDGET, MAX_NEW = 32, 24, 40000, 72           # arm8 defaults


def _ok(text):
    try:
        parse_law(text)
        return True
    except Exception:
        return False


@pytest.fixture(scope="module")
def tok():
    from tokenizers import Tokenizer
    return Tokenizer.from_file(str(RR.MODELS / "Qwen3-4B" / "tokenizer.json"))


@pytest.fixture(scope="module")
def table(tok):
    return RR.cpu_table(tok, S.ALPHABET, RR.EOS)


@pytest.fixture(scope="module")
def q5():
    torch = pytest.importorskip("torch")
    qwen5, px = RR.cpu_qwen5()
    yield qwen5, px, torch
    RR.restore(qwen5)


# ------------------------------------------------------------------ (1) the token mask
def test_mask_basic_facts(tok, table):
    allowed, stop, strs = table
    stopset = set(stop)
    ids = {s: tok.encode(s, add_special_tokens=False).ids for s in (" x", " (", " ((", " =", "\n", ")\n", "))\n")}
    for s, i in ids.items():
        assert len(i) == 1 and i[0] in allowed, s            # single tokens, all allowed
    for s in ("\n", ")\n", "))\n"):
        assert ids[s][0] in stopset                           # a newline-carrying token stops the sample
    for e in RR.EOS:
        assert e in allowed and e in stopset
    for i in allowed - set(RR.EOS):
        assert set(strs[i].replace("\n", "").replace("\r", "")) <= S.ALPHABET
    # no allowed stop token carries text after its first newline: split("\n")[0] loses nothing
    for i in allowed & stopset - set(RR.EOS):
        assert not strs[i].replace("\r", "").split("\n", 1)[1].strip(), repr(strs[i])
    # the first generated token may be a space-prefixed token, and arm8's post-processing gives a parsable text
    assert _ok(" x = y\n".strip().split("\n")[0]) and _ok(" (x*y)*z = x\n".strip().split("\n")[0])


def test_mask_counts_agree_with_the_stored_analysis(table):
    allowed, stop, strs = table
    a = json.loads((HERE / "analysis.json").read_text(encoding="utf-8"))["mask"]
    assert len(allowed) == a["allowed_total"] and len(stop) == a["stop_total"]
    import re
    plain = [i for i in allowed if i not in set(stop)]
    assert sum(1 for i in plain if re.search(r"[a-z]{2}", strs[i])) == a["allowed_plain_multi_letter"]


def test_mask_allows_tokens_that_can_never_parse(table):
    """Finding F2: the mask is a character filter.  Multi-letter tokens and '**', '==', '()' are allowed although any
    text that contains one of them is rejected by parse_law."""
    allowed, stop, strs = table
    by_text = {strs[i]: i for i in allowed}
    for s in ("bad", "**", "==", "()", ")("):
        assert s in by_text, s
    assert not _ok("x y = x") and not _ok("xy = x") and not _ok("x ** y = x") and not _ok("x == y") and not _ok("x*() = y")
    assert not _ok("bad = x") and not _ok("x*(y)(z) = x")
    import re
    plain = [i for i in allowed if i not in set(stop)]
    multi = [i for i in plain if re.search(r"[a-z]{2}", strs[i])]
    assert len(multi) > len(plain) / 2                        # most allowed plain tokens are multi-letter


def test_real_token_tables_equals_the_cpu_copy(tok, table, q5):
    qwen5, px, torch = q5

    class M:
        pass
    m = M()
    m.tok, m.lm, m.eos = tok, torch.zeros(151936, 1), list(RR.EOS)
    allow, stop_t = qwen5.token_tables(m, S.ALPHABET)
    allowed, stop, _ = table
    assert set((allow == 0).nonzero().squeeze(1).tolist()) == allowed
    assert stop_t.tolist() == stop
    assert bool(torch.isinf(allow[tok.get_vocab_size():]).all())      # ids above the tokenizer's range stay masked


def test_training_targets_are_inside_the_mask(tok, table):
    allowed, stop, strs = table
    stopset = set(stop)
    rows = json.loads((LAB / "runs8" / "data" / "step_rows_dev.json").read_text())
    longest = 0
    for r in rows:
        ip = tok.encode(r["prompt"], add_special_tokens=False).ids
        it = tok.encode(" " + r["target"] + "\n", add_special_tokens=False).ids
        assert all(x in allowed for x in it), r["target"]
        assert it[-1] in stopset and not any(x in stopset for x in it[:-1]), r["target"]
        assert strs[it[0]].startswith(" ")
        assert tok.encode(r["prompt"] + " " + r["target"] + "\n", add_special_tokens=False).ids == ip + it
        longest = max(longest, len(it))
    assert longest <= MAX_NEW


# ------------------------------------------------------------------ (2) the sampling loop, real generate() on CPU
VOCAB = ["<|pad|>", "<|eos|>", "A", "B", " x", " =", " y", "\n", " z", "Q", " w", " u", ")\n"]
PADI, EOSI, TA, TB, TX, TEQ, TY, TNL, TZ, TQ, TW, TU, TPNL = range(13)


def _markov(torch, nxt_map):
    def f(h):
        lg = torch.full((h.shape[0], len(VOCAB)), -30.0)
        for i, t in enumerate(h[:, 0].long().tolist()):
            lg[i, nxt_map.get(t, TNL)] = 30.0
        lg[:, TQ] = 50.0                                      # 'Q' is outside the alphabet: the mask must remove it
        return lg
    return f


def test_generate_stop_padding_and_decoding(q5):
    qwen5, px, torch = q5
    m = RR.FakeModel(VOCAB, [EOSI, PADI], PADI, _markov(torch, {TA: TX, TX: TEQ, TEQ: TY, TY: TNL, TB: TZ, TZ: TPNL}))
    n = 5
    out = qwen5.generate(m, [(TB, TB, TA), (TB,)], n, T=1.0, top_p=0.95, max_new=MAX_NEW, seed=7, alphabet=S.ALPHABET,
                         budget=BUDGET)
    assert out[0] == [" x = y\n"] * n                          # stops at the newline token
    assert out[1] == [" z)\n"] * n                             # ')\n' stops; the pads that follow are not decoded
    assert [x.strip().split("\n")[0] for x in out[0] + out[1]] == ["x = y"] * n + ["z)"] * n
    # one prefill of the 2 prompts (left-padded to 3) and 3 single-token steps for the 2n sequences, then it stops
    assert [c["shape"] for c in m.calls] == [(2, 3)] + [(2 * n, 1)] * 3
    assert [c["cache_pos"] for c in m.calls] == [0, 3, 4, 5]
    assert m.calls[0]["cache"] == (2, 1, 3 + MAX_NEW, 2)       # the KV cache is sized prompt + max_new per sequence


def test_generate_runs_to_max_new_without_a_stop(q5):
    qwen5, px, torch = q5
    m = RR.FakeModel(VOCAB, [EOSI, PADI], PADI, _markov(torch, {TA: TX, TX: TX}))
    out = qwen5.generate(m, [(TA,)], 3, T=1.0, top_p=0.95, max_new=6, seed=0, alphabet=S.ALPHABET, budget=BUDGET)
    assert out[0] == [" x" * 6] * 3
    assert len(m.calls) == 6                                   # prefill + 5 steps: the last token needs no forward pass


def test_generate_top_p_is_the_smallest_top_set_reaching_p(q5):
    qwen5, px, torch = q5
    cols = [TX, TY, TZ, TW, TU]
    dist = {TA: [0.5, 0.3, 0.16, 0.03, 0.01],                  # tail 0.01 + 0.03 <= 0.05: both removed
            TB: [0.5, 0.3, 0.14, 0.04, 0.02]}                  # 0.02 removed; 0.04 kept (0.02 + 0.04 > 0.05)

    def f(h):
        lg = torch.full((h.shape[0], len(VOCAB)), -60.0)
        for i, t in enumerate(h[:, 0].long().tolist()):
            lg[i, cols] = torch.tensor(dist[t]).log()
        return lg
    m = RR.FakeModel(VOCAB, [EOSI, PADI], PADI, f)
    n = 4000
    out = qwen5.generate(m, [(TA,), (TB,)], n, T=1.0, top_p=0.95, max_new=1, seed=3, alphabet=S.ALPHABET, budget=10 ** 9)
    ca = {s: out[0].count(s) for s in set(out[0])}
    cb = {s: out[1].count(s) for s in set(out[1])}
    assert set(ca) == {" x", " y", " z"}
    assert set(cb) == {" x", " y", " z", " w"}
    assert abs(ca[" z"] / n - 0.16 / 0.96) < 0.03 and abs(cb[" w"] / n - 0.04 / 0.98) < 0.015
    out1 = qwen5.generate(m, [(TA,)], n, T=1.0, top_p=1.0, max_new=1, seed=3, alphabet=S.ALPHABET, budget=10 ** 9)
    assert " u" in out1[0] and " w" in out1[0]                 # without top-p the tail is sampled


def test_restricting_to_allowed_columns_gives_the_same_distribution(q5):
    """backs the proposed patch P1: sampling over the allowed columns only is the same distribution as masking the
    full vocabulary with -inf and applying top-p afterwards."""
    qwen5, px, torch = q5
    g = torch.Generator().manual_seed(0)
    Bn, V, T, top_p = 16, 400, 1.0, 0.95
    logits = torch.randn(Bn, V, generator=g) * 4
    idx = torch.randperm(V, generator=g)[:37].sort().values
    allow = torch.full((V,), float("-inf"))
    allow[idx] = 0.0

    def topp(sc):
        sl, si = torch.sort(sc, descending=False)
        cp = sl.softmax(-1).cumsum(-1)
        rm = cp <= (1 - top_p)
        rm[..., -1:] = False
        return sc.masked_fill(rm.scatter(1, si, rm), float("-inf")).softmax(-1)
    full = topp((logits + allow) / T)
    small = topp(logits[:, idx] / T)
    assert torch.allclose(full[:, idx], small, atol=1e-6)
    assert float(full.sum(-1).min()) > 0.999 and float((full[:, allow != 0]).abs().max()) == 0.0


# ------------------------------------------------------------------ (2) units and memory, (3) seeds
def test_units_keep_every_group_inside_the_budget():
    for lens in ([47] * 24, [72] * 24, [166] * 24, list(range(47, 167, 5))):
        units, groups = RR.units_and_groups(lens, K, MAX_NEW, BUDGET)
        assert sum(c for _, c in units) == K * len(lens)
        for g in RR.group_stats(lens, units, groups, MAX_NEW):
            assert g["positions"] <= BUDGET
    units, groups = RR.units_and_groups([100], 1024, MAX_NEW, BUDGET)        # one prompt, many samples: split
    assert [c for _, c in units] == [232, 232, 232, 232, 96] and len(groups) == 5


def test_kv_cache_bytes_per_token_and_fit():
    for name in ("Qwen3-4B", "Qwen3-8B"):
        c = json.loads((RR.MODELS / name / "config.json").read_text())
        per_tok = c["num_hidden_layers"] * 2 * c["num_key_value_heads"] * c["head_dim"] * 2
        assert per_tok == 147456
    assert abs(BUDGET * 147456 / 2 ** 30 - 5.49) < 0.01                    # KV cache at the token budget, GiB
    assert CHUNK * K * (72 + MAX_NEW) * 147456 / 2 ** 30 > 15              # a whole chunk as one batch would not fit


def _arm8_round(qwen5, m, prompts, seed_of_chunk):
    outs = []
    for s0 in range(0, len(prompts), CHUNK):
        outs.append(qwen5.generate(m, prompts[s0:s0 + CHUNK], K, T=1.0, top_p=0.95, max_new=MAX_NEW,
                                   seed=seed_of_chunk(s0 // CHUNK), alphabet=S.ALPHABET, budget=BUDGET))
    return outs


def test_chunks_of_one_round_share_generator_seeds(q5):
    """Finding F3: arm8 passes seed = a.seed * 1000 + rnd to every chunk and generate() restarts its unit offset at 0,
    so every chunk of a round uses the same generator seeds; with equal next-token distributions the second chunk
    repeats the first chunk's samples exactly."""
    qwen5, px, torch = q5
    cols, w = [TX, TY, TZ, TW, TU, TNL], [0.15, 0.15, 0.15, 0.15, 0.15, 0.25]

    def f(h):
        lg = torch.full((h.shape[0], len(VOCAB)), -60.0)
        lg[:, cols] = torch.tensor(w).log()
        return lg
    m = RR.FakeModel(VOCAB, [EOSI, PADI], PADI, f)
    prompts = [(TA,) * 60] * (2 * CHUNK)
    a_seed, rnd = 0, 0
    del px.seeds[:]
    cur = _arm8_round(qwen5, m, prompts, lambda ci: a_seed * 1000 + rnd)
    seeds = list(px.seeds)
    half = len(seeds) // 2
    assert seeds[:half] == seeds[half:] == [0, 9, 18]          # 3 groups per chunk, the same seeds in both chunks
    assert cur[0] == cur[1]                                    # identical samples for the 24 prompts of each chunk
    assert len({tuple(x) for x in cur[0]}) > 1                 # (within a chunk the prompts do differ)
    # the grouping of the real code equals the pure-Python copy used for the memory table
    units, groups = RR.units_and_groups([60] * CHUNK, K, MAX_NEW, BUDGET)
    assert [s for s, _ in groups] == [0, 9, 18]
    pre = [c["shape"][0] for c in m.calls if c["cache_pos"] == 0][:3]
    assert pre == [e - s for s, e in groups]
    # proposed patch: the chunk index enters the seed
    del px.seeds[:]
    new = _arm8_round(qwen5, m, prompts, lambda ci: (a_seed * 1000 + rnd) * 1000 + ci)
    seeds = list(px.seeds)
    assert len(set(seeds)) == len(seeds) == 6
    assert new[0] != new[1]


# ------------------------------------------------------------------ (4) merging into fp16
def test_fp16_merge_error_shrinks_with_the_size_of_the_update():
    import numpy as np
    rng = np.random.default_rng(0)
    out_f, in_f, r, scale = 256, 320, 32, 2.0
    W16 = rng.normal(0, 0.02, (out_f, in_f)).astype(np.float16)
    A = rng.uniform(-1, 1, (r, in_f)) / np.sqrt(in_f)
    rel = {}
    for sb in (1e-4, 1e-2):
        dW = scale * (rng.normal(0, sb, (out_f, r)) @ A)
        M16 = W16 + dW.astype(np.float32).astype(np.float16)
        assert M16.dtype == np.float16
        err = M16.astype(np.float64) - (W16.astype(np.float64) + dW)
        rel[sb] = np.linalg.norm(err) / np.linalg.norm(dW)
        assert np.abs(err).max() <= np.spacing(np.abs(M16)).max()          # at most one fp16 step per weight
    assert rel[1e-4] > 0.03 and rel[1e-2] < 0.01 and rel[1e-4] > 20 * rel[1e-2]
