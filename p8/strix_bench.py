"""Short, bounded runs of the rewrite-system adapter on another machine (2026-11-17: the AMD Strix Halo box).

One run = train a LoRA on the exact-checked rows of p8.tm9 (lean rows: law -> law of a complete rewrite system), then
let it propose systems for held-out laws and check every proposal EXACTLY (p8.kb9, no prover) on the CPU cores.
GPU: training and generation.  CPU: the exact checks, in a pool of worker processes.  Everything is timed and the
hardware is sampled once a second (GPU busy %, memory, power, temperature; CPU load).
The data are development data only: instances of exact systems from held-out families.  The frozen open list is not
on this machine and is not needed.
  python -m p8.strix_bench --model Qwen3-0.6B --steps 120 --batch 16 --micro 16 --k 2 --ntest 921 --workers 28
"""
from __future__ import annotations

import argparse
import json
import math
import multiprocessing as mp
import os
import random
import sys
import threading
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
TM = LAB / "runs8" / "tm"


class Monitor(threading.Thread):
    """samples the GPU (sysfs of amdgpu) and the CPU load once a second"""

    def __init__(self):
        super().__init__(daemon=True)
        self.rows, self.stop_flag, self.mark = [], False, "start"
        self.dev = next((d for d in Path("/sys/class/drm").glob("card*/device") if (d / "mem_info_vram_total").exists()), None)

    def read(self, p):
        try:
            return int(Path(p).read_text().strip())
        except Exception:
            return None

    def run(self):
        while not self.stop_flag:
            r = {"t": time.time(), "phase": self.mark}
            if self.dev:
                r["busy"] = self.read(self.dev / "gpu_busy_percent")
                r["vram"] = self.read(self.dev / "mem_info_vram_used")
                r["gtt"] = self.read(self.dev / "mem_info_gtt_used")
                for h in (self.dev / "hwmon").glob("hwmon*"):
                    r["temp"] = self.read(h / "temp1_input")
                    r["power"] = self.read(h / "power1_average") or self.read(h / "power1_input")
            try:
                r["load"] = os.getloadavg()[0]
                r["avail"] = int(next(x for x in Path("/proc/meminfo").read_text().splitlines() if x.startswith("MemAvailable")).split()[1])
            except Exception:
                pass
            self.rows.append(r)
            time.sleep(1.0)

    def summary(self, phase):
        rs = [r for r in self.rows if r["phase"] == phase]
        if not rs:
            return {}
        f = lambda k, g, s=1.0: (round(g([r[k] for r in rs if r.get(k) is not None]) / s, 1) if any(r.get(k) is not None for r in rs) else None)
        mean = lambda xs: sum(xs) / len(xs)
        return {"samples": len(rs), "gpu_busy_mean": f("busy", mean), "gpu_busy_max": f("busy", max),
                "vram_max_gib": f("vram", max, 2 ** 30), "gtt_max_gib": f("gtt", max, 2 ** 30),
                "power_mean_w": f("power", mean, 1e6), "power_max_w": f("power", max, 1e6), "temp_max_c": f("temp", max, 1000),
                "cpu_load_max": f("load", max), "ram_avail_min_gib": f("avail", min, 2 ** 20)}


def batch_loss(m, part, n_tok, ckpt):
    import torch
    import torch.nn.functional as F
    dev = next(m.parameters()).device
    L = max(len(a) + len(b) for a, b in part)
    ids = torch.full((len(part), L), m.pad, dtype=torch.long, device=dev)
    lab = torch.full((len(part), L), -100, dtype=torch.long, device=dev)
    att = torch.zeros((len(part), L), dtype=torch.bool, device=dev)
    for i, (a, b) in enumerate(part):
        x = a + b
        ids[i, :len(x)] = torch.tensor(x, device=dev)
        lab[i, len(a):len(x)] = torch.tensor(b, device=dev)
        att[i, :len(x)] = True
    pos = torch.arange(L, device=dev)[None].expand(len(part), L)
    causal = torch.ones(L, L, dtype=torch.bool, device=dev).tril()
    mask = (causal[None] & att[:, None, :]) | torch.eye(L, dtype=torch.bool, device=dev)[None]
    h = m.hidden(ids, pos, mask[:, None], ckpt=ckpt)[:, :-1]
    tgt = lab[:, 1:]
    sel = tgt != -100
    return F.cross_entropy(m.logits(h[sel]).float(), tgt[sel], reduction="sum") / n_tok, int(att.sum()), len(part) * L


def test_laws(fold: int, cap: int, limit: int) -> list:
    """the same held-out laws, in the same order, as p8.tm9.load_tasks"""
    te = [r for r in json.loads((TM / "tasks.json").read_text())["tasks"] if r["fold"] == fold and not r["ledger"]]
    random.Random(f"test|{fold}").shuffle(te)
    n, out = {}, []
    for r in te:
        if n.get(r["G"], 0) < cap:
            n[r["G"]] = n.get(r["G"], 0) + 1
            out.append(r)
    return out[:limit] if limit else out


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", default="Qwen3-0.6B")
    ap.add_argument("--arm", default="facts", choices=["facts", "act"])
    ap.add_argument("--fold", type=int, default=0)
    ap.add_argument("--r", type=int, default=32)
    ap.add_argument("--steps", type=int, default=120)
    ap.add_argument("--batch", type=int, default=16)
    ap.add_argument("--micro", type=int, default=16)
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--ckpt", action="store_true", help="gradient checkpointing (saves memory, costs time)")
    ap.add_argument("--train-secs", dest="train_secs", type=float, default=0.0, help="stop training after this many seconds")
    ap.add_argument("--k", type=int, default=2)
    ap.add_argument("--T", type=float, default=1.0)
    ap.add_argument("--max-new", dest="max_new", type=int, default=48)
    ap.add_argument("--gen-batch", dest="gen_batch", type=int, default=24)
    ap.add_argument("--budget", type=int, default=30000, help="tokens per generation chunk")
    ap.add_argument("--ntest", type=int, default=921)
    ap.add_argument("--cap-test", dest="cap_test", type=int, default=100000)
    ap.add_argument("--workers", type=int, default=28)
    ap.add_argument("--name", default="")
    a = ap.parse_args(argv)

    import torch
    from src import qwen5
    from p8 import strix_check as C
    from p8.lora8b import encode_rows, lr_at

    name = a.name or f"{a.model}_{a.arm}_b{a.batch}_s{a.steps}_seed{a.seed}"
    out = LAB / "runs8" / "strix" / name
    out.mkdir(parents=True, exist_ok=True)
    mon = Monitor()
    mon.start()
    log = lambda *x: print(time.strftime("%H:%M:%S"), *x, flush=True)
    res = {"name": name, "args": vars(a), "torch": torch.__version__, "device": torch.cuda.get_device_name(0),
           "hip": getattr(torch.version, "hip", None), "started": time.strftime("%Y-%m-%d %H:%M:%S")}

    # ---------------------------------------------------------------- load
    mon.mark = "load"
    t0 = time.time()
    torch.manual_seed(a.seed)
    m = qwen5.Qwen3(a.model, torch.bfloat16)
    m.add_lora(a.r, 2 * a.r, 0.05)
    m.train()
    torch.cuda.synchronize()
    res["load_secs"] = round(time.time() - t0, 1)
    res["weights_gib"] = round(torch.cuda.memory_allocated() / 2 ** 30, 2)
    params = [p for p in m.parameters() if p.requires_grad]
    res["lora_params_m"] = round(sum(p.numel() for p in params) / 1e6, 2)
    log(f"loaded {a.model} in {res['load_secs']} s: {res['weights_gib']} GiB on the GPU, {res['lora_params_m']} M LoRA parameters")

    rows = json.loads((TM / f"rowsL_{a.arm}_f{a.fold}.json").read_text())
    enc = encode_rows(m, rows)
    lens = sorted(len(x) + len(y) for x, y in enc)
    res["rows"] = len(enc)
    res["tokens_per_row"] = {"mean": round(sum(lens) / len(lens), 1), "median": lens[len(lens) // 2], "max": lens[-1],
                             "target_mean": round(sum(len(y) for _, y in enc) / len(enc), 1)}
    log(f"rows {len(enc)}; tokens per row: {res['tokens_per_row']}")

    # ---------------------------------------------------------------- train
    mon.mark = "train"
    opt = torch.optim.AdamW(params, lr=a.lr, weight_decay=0.0)
    rng = random.Random(a.seed)
    torch.cuda.reset_peak_memory_stats()
    hist, tok_real, tok_padded, n_rows = [], 0, 0, 0
    step_times = []
    t_train = time.time()
    for step in range(a.steps):
        ts = time.time()
        batch = sorted(rng.sample(enc, min(a.batch, len(enc))), key=lambda ab: len(ab[0]) + len(ab[1]))
        n_tok = sum(len(b) for _, b in batch)
        for g in opt.param_groups:
            g["lr"] = lr_at(step, a.steps, a.lr)
        opt.zero_grad(set_to_none=True)
        tot = 0.0
        for s0 in range(0, len(batch), a.micro):
            loss, real, padded = batch_loss(m, batch[s0:s0 + a.micro], n_tok, a.ckpt)
            loss.backward()
            tot += float(loss)
            tok_real += real
            tok_padded += padded
        if not math.isfinite(tot):
            log(f"non-finite loss at step {step + 1}: stopping")
            res["nonfinite_at"] = step + 1
            break
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        n_rows += len(batch)
        hist.append(tot)
        step_times.append(time.time() - ts)
        if (step + 1) % 20 == 0 or step == 0:
            log(f"step {step + 1}/{a.steps} loss {tot:.4f}  {step_times[-1]:.2f} s/step  peak {torch.cuda.max_memory_allocated() / 2 ** 30:.1f} GiB")
        if a.train_secs and time.time() - t_train > a.train_secs:
            log(f"time box of {a.train_secs} s reached after {step + 1} steps")
            break
    torch.cuda.synchronize()
    dt = time.time() - t_train
    steady = step_times[2:] or step_times
    res["train"] = {"steps_done": len(hist), "secs": round(dt, 1), "first_step_secs": round(step_times[0], 2) if step_times else None,
                    "steady_secs_per_step": round(sum(steady) / len(steady), 3),
                    "rows_per_sec": round(n_rows / dt, 1), "tokens_per_sec": round(tok_real / dt), "padded_tokens_per_sec": round(tok_padded / dt),
                    "loss_first5": round(sum(hist[:5]) / max(1, len(hist[:5])), 4), "loss_last5": round(sum(hist[-5:]) / max(1, len(hist[-5:])), 4),
                    "peak_alloc_gib": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2),
                    "peak_reserved_gib": round(torch.cuda.max_memory_reserved() / 2 ** 30, 2), "hw": mon.summary("train")}
    log("train:", json.dumps(res["train"]))
    torch.save({k: v for k, v in m.lora_state().items()}, out / "lora_state.pt")          # checkpoint written
    res["checkpoint_mb"] = round((out / "lora_state.pt").stat().st_size / 2 ** 20, 1)

    # ---------------------------------------------------------------- propose (GPU) and check exactly (CPU pool)
    tests = test_laws(a.fold, a.cap_test, a.ntest)
    m.eval()
    mon.mark = "generate"
    pool = mp.get_context("spawn").Pool(a.workers)
    pending, results = [], {}
    t_gen = time.time()
    prompts = [C.prompt(a.arm, r["law"], r["obst"]) for r in tests]
    props = {}
    torch.cuda.reset_peak_memory_stats()
    with torch.no_grad():
        for c0 in range(0, len(tests), a.gen_batch):
            outs = qwen5.generate(m, prompts[c0:c0 + a.gen_batch], a.k, T=a.T, top_p=0.95, max_new=a.max_new, seed=a.seed * 100 + 3,
                                  alphabet=C.ALPHABET, budget=a.budget)
            for r, o in zip(tests[c0:c0 + a.gen_batch], outs):
                xs = [x.strip().split("\n")[0].strip() for x in o]
                props[r["id"]] = xs
                jobs = [((r["id"], n), x, r["law"]) for n, x in enumerate(dict.fromkeys(xs)) if x]
                pending.append(pool.map_async(C.exact_text, jobs))             # the CPU checks start while the GPU goes on
    torch.cuda.synchronize()
    gen_secs = time.time() - t_gen
    mon.mark = "check"
    check_cpu = 0.0
    for p in pending:
        for key, how, secs in p.get():
            results[key] = how
            check_cpu += secs
    pool.close()
    wall = time.time() - t_gen
    settled = {tid for (tid, n), how in results.items() if how}
    by = {}
    for r in tests:
        b = by.setdefault(r["steps"], [0, 0])
        b[0] += 1
        b[1] += r["id"] in settled
    res["propose"] = {"laws": len(tests), "k": a.k, "gen_secs": round(gen_secs, 1), "gen_laws_per_sec": round(len(tests) / gen_secs, 1),
                      "gen_peak_alloc_gib": round(torch.cuda.max_memory_allocated() / 2 ** 30, 2),
                      "checks": len(results), "check_cpu_secs": round(check_cpu, 1), "gen_plus_check_wall_secs": round(wall, 1),
                      "settled": len(settled), "settled_share": round(len(settled) / max(1, len(tests)), 3),
                      "targets_settled": len({r["G"] for r in tests if r["id"] in settled}), "targets": len({r["G"] for r in tests}),
                      "by_steps": {str(k): v for k, v in sorted(by.items())}, "hw_generate": mon.summary("generate"), "hw_check": mon.summary("check")}
    total = res["load_secs"] + res["train"]["secs"] + wall
    res["total_secs"] = round(total, 1)
    res["settled_per_1000s_train_gen_check"] = round(1000 * len(settled) / max(1e-9, res["train"]["secs"] + gen_secs + check_cpu), 1)
    res["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
    mon.stop_flag = True
    (out / "proposals.json").write_text(json.dumps(props))
    (out / "summary.json").write_text(json.dumps(res, indent=1))
    log("propose:", json.dumps(res["propose"]))
    print("SUMMARY " + json.dumps({k: res[k] for k in ("name", "load_secs", "weights_gib", "total_secs", "settled_per_1000s_train_gen_check")}), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main() or 0)
