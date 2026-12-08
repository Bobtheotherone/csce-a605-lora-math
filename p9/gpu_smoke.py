"""p9.gpu_smoke: what the lab's own runtime (src/qwen5.py: pure PyTorch Qwen3, LoRA SFT, shared-prefill sampling)
does on the UAA workstation's GPU.  Development material only: the prompts are archive laws (non-open), nothing is
checked or kept as a proposal.

  python -m p9.gpu_smoke --models Qwen3-0.6B,Qwen3-8B [--train-steps 20] [--samples 256] [--out runs9/gpu/smoke.json]

Per model: load seconds and memory; sampling throughput on the clause prompt (8 laws x --samples samples, token mask
of the clause DSL); LoRA SFT step time (r 32, all seven projections, the lab's recipe) at two micro-batch sizes.
"""
from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

import torch

LAB = Path(__file__).resolve().parents[1]


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def gb(x):
    return round(x / 2 ** 30, 2)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--models", default="Qwen3-0.6B")
    ap.add_argument("--train-steps", dest="train_steps", type=int, default=20)
    ap.add_argument("--samples", type=int, default=256)
    ap.add_argument("--budget", type=int, default=400_000)
    ap.add_argument("--out", default="runs9/gpu/smoke.json")
    a = ap.parse_args(argv)
    from src import qwen5 as Q
    from p8.clausebox import DSL_CHARS, prompt
    rows = json.loads((LAB / "runs8" / "clause" / "rows_clause.json").read_text())
    laws = sorted({r["law"] for r in rows})[:8]
    out = {"started": now(), "gpu": torch.cuda.get_device_name(0), "torch": torch.__version__, "rows": len(rows),
           "models": {}}
    for name in a.models.split(","):
        rec = {}
        torch.cuda.empty_cache()
        torch.cuda.reset_peak_memory_stats()
        t0 = time.time()
        m = Q.load(name)
        rec["load_s"] = round(time.time() - t0, 1)
        rec["weights_gb"] = gb(torch.cuda.memory_allocated())
        ps = [prompt(l) for l in laws]
        for n in (32, a.samples):
            torch.cuda.reset_peak_memory_stats()
            t0 = time.time()
            res = Q.generate(m, ps, n, T=1.0, top_p=0.95, max_new=96, seed=0, alphabet=DSL_CHARS, budget=a.budget)
            dt = time.time() - t0
            flat = [s for r in res for s in r]
            rec[f"gen_n{n}"] = {"seconds": round(dt, 2), "samples": len(flat), "samples_per_s": round(len(flat) / dt, 1),
                                "peak_gb": gb(torch.cuda.max_memory_allocated()),
                                "distinct_first_lines": len({s.split(chr(10))[0].strip() for s in flat})}
        rec["example_output"] = res[0][0][:160]
        Q._RT.clear()
        del m
        torch.cuda.empty_cache()
        for micro in (4, 16):
            torch.cuda.reset_peak_memory_stats()
            logs = []
            t0 = time.time()
            info = Q.train_lora(rows, LAB / "runs9" / "gpu" / f"smoke_{name}_m{micro}", name=name, r=32,
                                steps=a.train_steps, batch=16, micro=micro, seed=0, log=logs.append)
            rec[f"train_micro{micro}"] = {"steps": a.train_steps, "total_s": round(time.time() - t0, 1),
                                           "s_per_step": round(info["seconds"] / a.train_steps, 3),
                                           "loss_first10": round(info["loss_first10"], 4),
                                           "loss_last10": round(info["loss_last10"], 4),
                                           "peak_gb": info["peak_vram_gb"]}
            torch.cuda.empty_cache()
        out["models"][name] = rec
        print(name, json.dumps(rec), flush=True)
    out["finished"] = now()
    p = LAB / a.out
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(out, indent=1))
    print("wrote", a.out)


if __name__ == "__main__":
    main()
