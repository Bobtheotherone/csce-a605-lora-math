---
name: phase3-plan
description: "Phase 3 (serendipitous discovery deep loop, then paper v2) is governed by lab/PHASE3_PLAN.md — pre-registered definitions, controls, P1–P3 criteria; re-read it after every compaction."
metadata:
  node_type: memory
  type: project
  originSessionId: f5ce81ed-2ce6-42cd-abe2-11f701434e24
  modified: 2026-11-08T21:27:46.178Z
---

From 2026-11-08 ~04:20 the user (away; laptop dedicated) asked for PHASE 3: serendipitous discovery as a
pre-registered, falsifiable claim (5 criteria: unrequested, valid ⊨_n + Lean Tier A, nontrivial, novel vs frozen
corpus + fact list, useful with LCB on fresh downstream tasks), with controls (random, untrained LLM, statistical
generator, shuffled-label system, matched single LoRAs T11.3, brute-force miner), decided as P1/P2/P3
(SUPPORT/FALSIFY/INCONCLUSIVE), then a ≥100-page paper v2 in `paper_v2/` built from lab JSON.

**Why:** the user wants discovery beyond recombination, with rigor raised, not lowered (they rejected an earlier
unregistered "serendipity engine" idea as lowering rigor).

**How to apply:** after any compaction re-read `lab/PHASE3_PLAN.md` first (its Progress checklist says where work
stands), then `work/blueprint.md`, `lora_discovery_specification.md`, `lab/state.json`, the NOTEBOOK tail. Never move
a bar after the phase-3 freeze; never generate/read sealed data; never touch `mathematical_discovery_final.pdf` or
`latex/`; no installs after the loop starts; don't ask the user questions (log conservative choices). See
[[burst-loop-lab]], [[paper-main-guide]].

**Status (2026-11-08 12:40): phase 3 COMPLETE.** P1–P3 reported failed (decide3 INCONCLUSIVE: 2 gate queries both
FAIL, fresh pairs unused; (v) unattainable by power analysis). Report `lab/SESSION_REPORT_PHASE3.md`; paper v2 at
`paper_v2/mathematical_discovery_v2.pdf` (136 pp), plan/rules `paper_v2/PAPER_V2_PLAN.md` (offline Tectonic font rules:
math needs ≥ \small, \texttt only normal/\footnotesize, no booktabs/array). GPU was power-capped (P5 ~33 W) all phase 3;
fixed 12:28 by the user's power settings (ASUS Zephyrus G16, G-Helper Turbo on AC, Windows Best performance, NVIDIA
prefer max performance) → 175 W, ~84 TFLOP/s. Before any GPU work run `python -m tools.gpu_preflight` (exit 1 = capped;
never change system settings yourself — ask the user).
