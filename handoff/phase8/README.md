# Handoff package: LoRA-made serendipitous discovery in David's framework

Packed 2026-11-13 16:01:09 (system clock).

## Read in this order (about 30 minutes)

1. `PROMPT.md`: your task, in the user's words.
2. `INVARIANTS.md`: the few rules that hold whatever you build (Part A), and the verified facts you should not have
   to rediscover (Part B).
3. `HANDOFF.md`: the history, the lessons, the open leads, what exists on this machine, and how to use it.
4. `framework/`: David's framework (`lora_discovery_specification.md`, `blueprint.md`, the paper).

Everything else is reference.

## Contents

| path | what it is |
|---|---|
| `PROMPT.md`, `INVARIANTS.md`, `HANDOFF.md` | the brief |
| `framework/` | the paper (`mathematical_discovery_final.pdf`), the implementation specification with the design invariants I1–I8, `blueprint.md` (every statement of the paper, one line each), `theorem_verification.json` (status of each statement), `mathematical_audit.md`, the paper's own Lean proofs (`paper_proofs/`), and the lab's digest of the paper |
| `history/` | the lab's charter (`frontier_charter.md`, version 3 with all amendments), the research report "Routes to legitimate serendipitous discovery", the session reports of phases 1–6, the phase-7 memos, plans and pre-registrations, and the full lab notebook |
| `proofs/` | the lab's Lean files: phase-6 clause-model proofs and phase-7 retention mathematics |
| `data/` | the frozen open list, the ALPS law texts, the clause LoRA's training rows, the hunt's raw proposals with provenance and checker results, the ladder results, and the retention-study tables |
| `tools_snapshot/` | copies of the key code files, for reading without unpacking the repository |
| `lab_repo.bundle` | the lab's git repository with its full history; restore with `git clone lab_repo.bundle lab` |
| `INVARIANT_CHECKS.txt` | output of `lab/tools/check_invariants.py` at packing time |
| `MANIFEST.sha256` | sha256 of every file in the package |

## Deliberately not included

These are excluded because they are large, re-downloadable, or contain answers:
- the 333 MB clause adapter (`lab/artifacts/phase7/L2c-8B`, sha256 249B388D…);
- model weights;
- the ALPS and ETP clones;
- the Vampire binaries;
- the quarantined Trace-Tree clone and its index.

`HANDOFF.md` §6 says where they are on this machine and which versions to re-fetch elsewhere (after the user's OK).
