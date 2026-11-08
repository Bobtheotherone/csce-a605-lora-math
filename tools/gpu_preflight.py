"""GPU preflight: refuse to start GPU work while the GPU is power-capped (read-only w.r.t. system settings).

Runs ~20 s of bf16 matmuls while sampling nvidia-smi, then checks the steady-state power draw and SM clock against
thresholds (defaults: power >= 60% of the enforced power limit, SM clock >= 1500 MHz). Writes
runs3/analysis/gpu_preflight_<YYYYmmdd-HHMM>.json and exits 0 (OK) or 1 (CAPPED).  Phase 3 ran entire hours at
P5 / ~33 W / memory 810 MHz without noticing; chains should call this first and stop on a non-zero exit.

    python -m tools.gpu_preflight [--seconds 20] [--min-power-frac 0.6] [--min-sm-mhz 1500]"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import threading
import time
from pathlib import Path

LAB = Path(__file__).resolve().parents[1]
Q = "pstate,clocks.sm,clocks.mem,clocks.max.mem,power.draw,enforced.power.limit,utilization.gpu,temperature.gpu"


def query():
    out = subprocess.run(["nvidia-smi", f"--query-gpu={Q}", "--format=csv,noheader,nounits"], capture_output=True,
                         text=True).stdout.strip().split(",")
    k = [x.strip() for x in Q.split(",")]
    v = [x.strip() for x in out]
    d = dict(zip(k, v))
    for f in ("clocks.sm", "clocks.mem", "clocks.max.mem", "utilization.gpu", "temperature.gpu"):
        d[f] = int(float(d[f]))
    for f in ("power.draw", "enforced.power.limit"):
        d[f] = float(d[f])
    return d


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--seconds", type=float, default=20)
    ap.add_argument("--min-power-frac", type=float, default=0.6)
    ap.add_argument("--min-sm-mhz", type=int, default=1500)
    a = ap.parse_args(argv)
    import torch
    samples, stop = [], threading.Event()

    def sampler():
        while not stop.is_set():
            samples.append(query())
            time.sleep(1.5)
    n = 8192
    x = torch.randn(n, n, device="cuda", dtype=torch.bfloat16)
    y = torch.randn(n, n, device="cuda", dtype=torch.bfloat16)
    x @ y
    torch.cuda.synchronize()
    th = threading.Thread(target=sampler, daemon=True)
    th.start()
    t0, iters = time.time(), 0
    while time.time() - t0 < a.seconds:
        for _ in range(10):
            x @ y
        torch.cuda.synchronize()
        iters += 10
    dt = time.time() - t0
    stop.set()
    th.join(timeout=5)
    steady = [s for s in samples if s["utilization.gpu"] >= 90][1:] or samples
    power = sorted(s["power.draw"] for s in steady)[len(steady) // 2]
    sm = sorted(s["clocks.sm"] for s in steady)[len(steady) // 2]
    limit = steady[0]["enforced.power.limit"]
    ok = power >= a.min_power_frac * limit and sm >= a.min_sm_mhz
    res = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "ok": bool(ok), "median_power_w": power, "power_limit_w": limit,
           "median_sm_mhz": sm, "tflops_bf16": round(iters * 2 * n ** 3 / dt / 1e12, 1),
           "pstates": sorted({s["pstate"] for s in steady}), "max_temp_c": max(s["temperature.gpu"] for s in samples),
           "thresholds": {"min_power_frac": a.min_power_frac, "min_sm_mhz": a.min_sm_mhz}, "samples": samples}
    out = LAB / "runs3" / "analysis" / f"gpu_preflight_{time.strftime('%Y%m%d-%H%M')}.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(res, indent=1))
    print(json.dumps({k: v for k, v in res.items() if k != "samples"}, indent=1))
    print("GPU OK" if ok else "GPU CAPPED: check the laptop power mode (G-Helper Turbo on AC), the Windows power mode "
          "(Best performance) and NVIDIA 'Prefer maximum performance'; do not start GPU work")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
