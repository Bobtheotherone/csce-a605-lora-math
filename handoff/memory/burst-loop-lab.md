---
name: burst-loop-lab
description: "Autonomous burst-loop research lab (LoRA verified discovery, paraconsistent FDE, symbolic discovery) on the user's RTX 5090 Laptop GPU; where state lives and the rules it follows."
metadata:
  node_type: memory
  type: project
  originSessionId: f5ce81ed-2ce6-42cd-abe2-11f701434e24
  modified: 2026-11-08T11:25:28.096Z
---

From 2026-11-07 the user pre-authorised an autonomous "Burst Loop" research session on their GPU (RTX 5090 Laptop, 24 GB, sm_120). Environment: venv `C:\Users\dimen\mdtools\venv-lab` (torch 2.14.1+cu130, transformers 5.22, peft 0.21); models in `C:\Users\dimen\mdtools\models\` (Qwen3-0.6B, Qwen3-1.7B). Lab repo: `lab/` in the session workspace (git, branch agent/<session-id>).

**Why:** the user wants AlphaProof/FunSearch-style symbolic discovery, real LoRA LLM tests of the paper's learning mechanism, paraconsistent (Belnap–Dunn FDE) fine-tuning, and anything that unblocks progress — run under the burst-loop protocol (search/select/sealed splits, gated select queries, NOTEBOOK.md, state.json, bursts ≤60 s compute).

**How to apply:** never ask permission inside the loop; after compaction re-read `lab/state.json`, `lab/NOTEBOOK.md` (tail), `lab/PAPER_DIGEST.md`, and the running handoff `lab/SESSION_REPORT.md` (+ `CANDIDATE.json`/`FALLBACK.json`); never touch the sealed test; select split only via `lab/protected/gate.py` (gate promotes on PASS before confirm — pass the previous incumbent as a control arm in `protected.confirm`); no installs/downloads once the loop has started; leave the user's other processes (e.g. `D:\envs\audiogen` dry trials) alone; commit with `git -c user.name=... -c user.email=...` (no global identity, no remote). Guide: [[paper-main-guide]].
