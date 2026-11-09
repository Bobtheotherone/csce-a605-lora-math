---
name: gpu-laptop
description: "The lab GPU (ASUS Zephyrus G16, RTX 5090 Laptop 175 W) — power-cap history, preflight tool, and the measured GeForce half-rate FP32-accumulate facts; never mod drivers/firmware."
metadata:
  node_type: memory
  type: project
  originSessionId: f5ce81ed-2ce6-42cd-abe2-11f701434e24
  modified: 2026-11-09T02:22:08.404Z
---

Machine: ASUS ROG Zephyrus G16 GU605CX, RTX 5090 Laptop GPU (175 W TGP), G-Helper (Turbo on AC, Silent on battery).
During phase 3 (2026-11-08 morning) the GPU sat at P5 / ~33 W / memory 810 MHz; fixed 12:28 by the user's own
settings (Windows Best performance, NVIDIA prefer max performance). Full power: 174 W, ~2.1 GHz, bf16 GEMM ~84 TFLOP/s.

GeForce "half speed": tensor-core GEMMs with FP32 accumulation run at half rate (bf16 82, fp16 84 TFLOP/s); fp16 with
FP16 accumulation (`torch.backends.cuda.matmul.allow_fp16_accumulation`) gives 132 TFLOP/s (1.6x, power-limited) but
only 5–12% end to end on Qwen3-0.6B (lab NOTEBOOK 12:30–12:40, runs3/analysis/accumulate_modes_qwen06b.json).

**Why:** the user once asked to apply a GitHub "fix" to unlock workstation speed; that would mean patched drivers or
firmware flashing — a prohibited system modification with brick risk.

Second cap episode (2026-11-08 ~13:05): cause was the PC sleeping after 15 min idle; the user fixed it. Windows WDDM
silently spills GPU memory beyond 24 GB into shared system memory (no OOM, 10–100x slowdown): check the
"GPU Process Memory(*)\Shared Usage" counter; 4B SFT needs micro-batching (LM head on target positions only).
Sustained load reaches 87–88 C with "SW thermal slowdown" (clocks 0.5–2 GHz).

**How to apply:** before any GPU work run `python -m tools.gpu_preflight` (exit 1 = capped → ask the user to check power
settings; never change system settings yourself). Offer fp16 accumulation only as an opt-in code-level choice with its
precision trade-off. Related: [[phase3-plan]], [[burst-loop-lab]].
