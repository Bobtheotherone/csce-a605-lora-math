---
name: phase4-plan
description: "Phase 4 (2026-11-08 12:45–17:30): push for one useful serendipitous LoRA discovery with a lemma-usefulness test; governed by lab/PHASE4_PLAN.md — re-read it after every compaction. Status: gate 2/8 used, both FAIL; D4/Y4 INCONCLUSIVE."
metadata:
  node_type: memory
  type: project
  originSessionId: f5ce81ed-2ce6-42cd-abe2-11f701434e24
  modified: 2026-11-09T02:22:00.314Z
---

User (12:45, after the GPU fix): push hard for at least one useful, serendipitous discovery by the LoRA proposer;
strongest model and fastest inference the machine supports; scale the experiment; the agent must vet legitimacy and
novelty and say how useful it is; continue the burst loop.

**Why:** phase 3's usefulness criterion was unattainable by construction (power analysis), so phase 4 pre-registers a
lemma-reuse usefulness test (fraction of fresh class theorems newly derivable by a frozen sound engine) — phase-3 bars
stay frozen.

**Status 17:30:** layer frozen (MANIFEST4, 13:14). Free split: 4B LoRA systems find 4 useful reserved LOOP laws (all
two-variable, identity-forcing antecedent, ~5 % explained; Lean-provable for all loops = elementary rediscoveries).
Gate queries 1 (S-4B-r32-L-o2) and 2 (B-4B-uni-L) FAIL; likely W-select has <= 2 LOOP clusters (then no LOOP-only
system can pass: Pr <= 0.87). D4/Y4 INCONCLUSIVE (pair 1 never run). W1/W2/T1/T2 still unused. Options left for the
user: remaining 6 gate queries, Qwen3-8B (download needs explicit OK), or a new pre-registered design.

**How to apply:** after compaction re-read `lab/PHASE4_PLAN.md` (Progress), SESSION_REPORT_PHASE4.md, NOTEBOOK tail.
Run `python -m tools.gpu_preflight` before GPU chains. Phase-4 generation uses src/discover3._generate_fast (shared
prefill; token-budget chunks; watch for WDDM shared-memory spill). Never call a law "new to mathematics" without a
literature/Mathlib check. Related: [[phase3-plan]], [[gpu-laptop]], [[burst-loop-lab]].
