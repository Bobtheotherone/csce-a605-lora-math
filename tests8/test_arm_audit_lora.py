"""arm-audit: the checkpoint / resume logic of p8.lora8b.fit on CPU with a tiny module (no GPU, no model load).
The tiny module is built from src.qwen5.Lin and uses Qwen3's own add_lora / lora_state, so lora.pt has the format
that src.qwen5.Qwen3.load_lora reads.  Results: runs8/agents/arm-audit/test_results_lora.json.
"""
import argparse
import json
import time
from pathlib import Path

import pytest

torch = pytest.importorskip("torch")
import torch.nn as nn                      # noqa: E402
import torch.nn.functional as F            # noqa: E402

import src.qwen5 as Q                      # noqa: E402   (a CPU import; nothing is loaded)
from p8 import lora8b as L                 # noqa: E402

LAB = Path(__file__).resolve().parents[1]
OUT = LAB / "runs8" / "agents" / "arm-audit"
RUNS = OUT / "test_runs" / ("lora_" + time.strftime("%H%M%S"))
RESULTS = OUT / "test_results_lora.json"
NAMES = ("q", "k", "v", "o", "gate", "up", "down")


def record(key, value):
    d = json.loads(RESULTS.read_text()) if RESULTS.exists() else {}
    d[key] = value
    d["written"] = time.strftime("%Y-%m-%d %H:%M:%S")
    RESULTS.parent.mkdir(parents=True, exist_ok=True)
    RESULTS.write_text(json.dumps(d, indent=1))


class TinyLayer(nn.Module):
    def __init__(self, d, g):
        super().__init__()
        mk = lambda o, i: Q.Lin(torch.randn(o, i, generator=g) * 0.3)
        self.q, self.k, self.v, self.o = mk(d, d), mk(d, d), mk(d, d), mk(d, d)
        self.gate, self.up, self.down = mk(2 * d, d), mk(2 * d, d), mk(d, 2 * d)

    def forward(self, x):
        h = x + self.o(torch.tanh(self.q(x)) + 0.1 * self.k(x) + 0.1 * self.v(x))
        return h + self.down(F.silu(self.gate(h)) * self.up(h))


class Tiny(nn.Module):
    pad = 0
    add_lora, lora_modules, lora_state = Q.Qwen3.add_lora, Q.Qwen3.lora_modules, Q.Qwen3.lora_state

    def __init__(self, V=23, d=12, layers=2):
        super().__init__()
        g = torch.Generator().manual_seed(100)
        self.emb = nn.Parameter(torch.randn(V, d, generator=g), requires_grad=False)
        self.layers = nn.ModuleList([TinyLayer(d, g) for _ in range(layers)])

    def hidden(self, ids, pos, mask, caches=None, cache_pos=0, ckpt=False):
        x = F.embedding(ids, self.emb)
        w = mask[:, 0].float()                                  # [B, L, L]: causal and padding mask
        x = (w @ x) / w.sum(-1, keepdim=True)                   # each position sees the mean of what it may attend
        for layer in self.layers:
            x = layer(x)
        return x

    def logits(self, h):
        return F.linear(h, self.emb)

    def encode(self, s):
        return [1 + (ord(c) % 22) for c in s]


def make(seed=0, lora=True):
    torch.manual_seed(seed)
    m = Tiny()
    if lora:
        m.add_lora(4, 8, 0.2)
    m.train()
    return m


def rows(n=24):
    return [{"prompt": f"Law: x = {'xy'[i % 2]}*{chr(97 + i % 7)}\nDerived:", "target": f"x*{chr(97 + i % 5)} = " + "xyz"[i % 3]}
            for i in range(n)]


def ns(**kw):
    d = dict(steps=12, batch=6, micro=4, lr=5e-3, seed=0, ckpt=4, r=4, model="tiny")
    d.update(kw)
    return argparse.Namespace(**d)


def cfg(a):
    return {"model": a.model, "r": a.r, "steps": a.steps, "batch": a.batch, "lr": a.lr, "seed": a.seed,
            "rows_sha256": "test", "n_rows": 24}


class Power:
    """stands for K.on_ac: on AC except at the n-th call (None: always on AC)."""

    def __init__(self, off_at=None):
        self.n, self.off_at = 0, off_at

    def __call__(self):
        self.n += 1
        return self.n != self.off_at


def run_fit(out, a=None, power=None, **kw):
    a = a or ns()
    out.mkdir(parents=True, exist_ok=True)
    m = make()
    enc = L.encode_rows(m, rows())
    logs = []
    code, info = L.fit(m, enc, enc[:8], a, out, cfg(a), on_ac=power or Power(), power_every=1, log=logs.append, **kw)
    return code, info, m, logs


def lora_equal(p1, p2):
    a, b = torch.load(p1, map_location="cpu"), torch.load(p2, map_location="cpu")
    ka = sorted(k for k in a if k != "__meta__")
    return ka == sorted(k for k in b if k != "__meta__") and all(torch.equal(a[k], b[k]) for k in ka)


def test_lr_schedule():
    lr, steps = 2e-4, 1500
    import math
    for s in (0, 1, 19, 20, 500, 1499):                          # the formula of p8/lora8.py, unchanged
        assert L.lr_at(s, steps, lr) == lr * min(1.0, (s + 1) / 20) * (0.5 * (1 + math.cos(math.pi * s / steps)))
    assert L.lr_at(0, steps, lr) == pytest.approx(lr / 20)
    seq = [L.lr_at(s, steps, lr) for s in range(steps)]
    assert max(seq) == pytest.approx(lr, rel=1e-3) and seq[-1] < lr * 1e-5
    assert all(seq[i] >= seq[i + 1] for i in range(20, steps - 1))   # decreasing after the warm-up
    record("lr_schedule", {"lr_step_1": seq[0], "lr_peak": max(seq), "argmax_step": seq.index(max(seq)) + 1, "lr_last": seq[-1]})


def test_resume_is_bit_identical_and_counts_steps():
    code, info, m, _ = run_fit(RUNS / "A")                       # 12 steps without interruption
    assert code == 0 and info["steps_done"] == 12 and info["resumes"] == 0
    # the same run, stopped "on battery" after step 6 (not a checkpoint step: ckpt = 4), then started again
    code, part, _, logs = run_fit(RUNS / "B", power=Power(off_at=6))
    assert code == 2 and part["step"] == 6
    st = torch.load(RUNS / "B" / "ckpt.pt", map_location="cpu", weights_only=False)
    assert st["step"] == 6 and len(st["hist"]) == 6 and not (RUNS / "B" / "lora.pt").exists()
    assert {int(s["step"]) for s in st["opt"]["state"].values()} == {6}        # optimiser step count
    assert set(st) >= {"params", "opt", "step", "hist", "rng", "torch_rng", "cfg", "elapsed", "dev_hist"}
    code, info_b, mb, logs = run_fit(RUNS / "B")
    assert code == 0 and info_b["steps_done"] == 12 and info_b["resumes"] == 1 and "resumed from step 6" in logs
    assert lora_equal(RUNS / "A" / "lora.pt", RUNS / "B" / "lora.pt")          # bit-identical adapter
    ha = torch.load(RUNS / "A" / "ckpt.pt", map_location="cpu", weights_only=False)
    hb = torch.load(RUNS / "B" / "ckpt.pt", map_location="cpu", weights_only=False)
    assert ha["hist"] == hb["hist"] and ha["step"] == hb["step"] == 12 and ha["rng"] == hb["rng"]
    assert {int(s["step"]) for s in hb["opt"]["state"].values()} == {12}
    assert all(torch.equal(x, y) for x, y in zip(ha["params"], hb["params"]))
    assert info["dev_hist"] == info_b["dev_hist"] and [s for s, _ in info_b["dev_hist"]] == [4, 8, 12]
    # what p8/lora8.py does (the torch RNG state is not restored): the resumed run is a different run
    code, _, _, _ = run_fit(RUNS / "C", power=Power(off_at=6))
    code, info_c, _, _ = run_fit(RUNS / "C", restore_torch_rng=False)
    same = lora_equal(RUNS / "A" / "lora.pt", RUNS / "C" / "lora.pt")
    record("resume", {"bit_identical_with_rng_restore": True, "bit_identical_without_rng_restore": same,
                      "loss_first": ha["hist"][0], "loss_last": ha["hist"][-1], "dev_hist": info_b["dev_hist"],
                      "loss_last_without_restore": info_c["loss_last25"], "loss_last_with_restore": info_b["loss_last25"]})
    assert not same, "without the torch RNG state the dropout masks should differ after a resume"


def test_resume_refuses_other_settings():
    code, _, _, _ = run_fit(RUNS / "D", power=Power(off_at=5))
    assert code == 2
    with pytest.raises(ValueError):
        run_fit(RUNS / "D", a=ns(steps=20))                       # another --steps would bend the cosine schedule
    with pytest.raises(ValueError):
        run_fit(RUNS / "D", a=ns(lr=1e-3))
    code, info, _, _ = run_fit(RUNS / "D")
    assert code == 0 and info["steps_done"] == 12
    code, info2, _, _ = run_fit(RUNS / "D")                       # starting a finished run again: no step, same adapter
    assert code == 0 and info2["steps_done"] == 12 and info2["lora_sha256"] == info["lora_sha256"]


def test_lora_pt_format_and_merge():
    code, info, m, _ = run_fit(RUNS / "E")
    st = torch.load(RUNS / "E" / "lora.pt", map_location="cpu")  # weights_only (the default), as Qwen3.load_lora
    meta = st.pop("__meta__")
    assert meta == {"r": 4, "alpha": 8, "model": "tiny"}
    assert set(st) == {f"{i}.{j}.{n}" for i in range(2) for j in range(7) for n in ("A", "B")}
    assert all(v.dtype == torch.float32 and v.device.type == "cpu" and bool(torch.isfinite(v).all()) for v in st.values())
    assert any(float(st[f"{i}.{j}.B"].abs().sum()) > 0 for i in range(2) for j in range(7))      # it learned something
    fresh = make(lora=False)                                      # the steps of Qwen3.load_lora, on CPU
    for i, layer in enumerate(fresh.layers):
        for j, name in enumerate(NAMES):
            mod = getattr(layer, name)
            mod.A = nn.Parameter(st[f"{i}.{j}.A"].float(), requires_grad=False)
            mod.B = nn.Parameter(st[f"{i}.{j}.B"].float(), requires_grad=False)
            mod.scale = meta["alpha"] / meta["r"]
            mod.merge()
            assert mod.A is None
    fresh.eval(), m.eval()
    enc = L.encode_rows(m, rows())
    d_merged, d_trained = L.dev_loss(fresh, enc), L.dev_loss(m, enc)
    assert d_merged == pytest.approx(d_trained, rel=1e-4)
    assert info["lora_sha256"] and json.loads((RUNS / "E" / "train_info.json").read_text())["steps_done"] == 12
    record("lora_pt", {"keys": len(st), "dev_loss_trained": d_trained, "dev_loss_merged": d_merged})


def test_dev_loss_routine():
    m = make()
    with torch.no_grad():                                         # B = 0 at the start: give the adapter an effect
        for mod in m.lora_modules():
            mod.B.normal_(0, 0.05)
    enc = L.encode_rows(m, rows())
    state = torch.get_rng_state()
    a, b = L.dev_loss(m, enc, micro=1), L.dev_loss(m, enc, micro=16)
    assert torch.equal(state, torch.get_rng_state())              # it draws no random number (dropout is off)
    assert m.training                                             # and gives the model back in train mode
    assert a == pytest.approx(b, rel=1e-5)                        # padding does not change the loss
    tot = sum(float(L.batch_loss(m.eval(), [e], 1)) for e in enc)   # token mean = total / number of target tokens
    assert a == pytest.approx(tot / sum(len(t) for _, t in enc), rel=1e-5)
    assert L.dev_loss(m, enc, limit=8) == pytest.approx(L.dev_loss(m, enc[:8]), rel=1e-6)
    m.eval()
    L.dev_loss(m, enc)
    assert not m.training                                         # FIX 8: the mode is restored, not forced to train
    record("dev_loss", {"micro_1": a, "micro_16": b})


def test_non_finite_loss_keeps_the_last_checkpoint():
    out = RUNS / "F"
    out.mkdir(parents=True, exist_ok=True)
    a = ns(steps=8)
    m = make()
    enc = L.encode_rows(m, rows())

    class Poison(Power):
        def __call__(self):
            self.n += 1
            if self.n == 4:
                m.emb.data.fill_(float("nan"))                    # after the update of step 4
            return True
    code, info = L.fit(m, enc, [], a, out, cfg(a), on_ac=Poison(), power_every=1, log=lambda *x: None)
    assert code == 3
    st = torch.load(out / "ckpt.pt", map_location="cpu", weights_only=False)
    assert st["step"] == 4 and all(bool(torch.isfinite(p).all()) for p in st["params"]) and not (out / "lora.pt").exists()
    record("non_finite", {"exit_code": code, "checkpoint_step": st["step"]})
