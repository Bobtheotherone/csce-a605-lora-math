# Can a LoRA find math it was never trained on?

The mathematics track of *LoRA-Based Knowledge Adaptation and Generalization*, a team project by David Rathbun and
Radames Mercado-Barbosa for CSCE A605 Advanced Artificial Intelligence, University of Alaska Anchorage, Fall 2026.

This repository is the lab behind that track: the code, the runs, the Lean proofs and the lab notebook, from
November 8 to December 3, 2026. The report is in [`final_deliverables/`](final_deliverables/).

## The question

Can a LoRA adapter find mathematics it was never trained on or given? The test domain is Austin laws from the ALPS
benchmark: equations in one binary operation (magma laws) with no nontrivial finite model but with an infinite one.
Showing that a law is Austin has a *finite half* (every finite model is trivial) and an *infinite half* (an explicit
infinite model).

Every candidate goes through the same three steps:

```
proposer (a LoRA or a symbolic rule)  ->  exact checker (accept or reject)  ->  Lean 4 kernel (verify)
```

Every LoRA run was compared with a control at the same budget: the untrained model, a fixed rule, or random proposals.

## Results

Laws accepted by the Lean 4.35.0 kernel on December 1, 2026 ([`runs9/discovery/VERIFIED.md`](runs9/discovery/VERIFIED.md)):

|                        | ALPS hard tier | ALPS open list | Total |
|------------------------|---------------:|---------------:|------:|
| Finite half verified   |          3,621 |            150 | 3,771 |
| Infinite half verified |          1,475 |            512 | 1,987 |
| Both halves verified   |          1,304 |             45 | 1,349 |

- All 1,349 came from the symbolic proposers. LoRA-only discoveries: 0.
- For 41 of the 45 open-list laws a search of the public record found nothing; for the other 4 the infinite half
  follows from a public result. None is claimed as new until that search is repeated on the day of any claim.
- The LoRA (Qwen3 0.6B to 8B and Qwen3.5-27B) never settled an open law. The 27B adapter settled 19 of 30 practice
  laws and 0 of 866 open ones. Its one advantage: in the leanest rewrite-system setup it settled 1.3 to 1.5 times as
  many laws per second as the best fixed rule; in a standard setup the fixed rule was ahead.
- Trained on what the symbolic search found, the LoRA mostly copied it: distinct proposals per law fell from 207 to 14.3.
- Gaps: 43 of the 2,030 model files did not compile, 406 of the 4,027 hard-tier finite halves were not proved, and the
  six open order-five law pairs connected to the Equational Theories Project are still open.

## Timeline

| Dates           | What ran                                                         | Outcome                                          |
|-----------------|------------------------------------------------------------------|--------------------------------------------------|
| Nov 5           | Logic and arithmetic pilots (before this repository)             | 13/32 to 31/32, back to 13/32 with shuffled rules |
| Nov 6 to 8      | Paraconsistent logic                                             | probes 0/45 to 45/45; kept as a rule             |
| Nov 9 to 20     | LoRA on Austin laws, up to 27B                                   | no LoRA-only discoveries                         |
| Nov 18          | Qwen3.5-27B run on David's machine                               | 19 of 30 practice laws, 0 of 866 open            |
| Nov 19          | Win criterion agreed with the professor and David                | a win need not come from the LoRA alone          |
| Nov 30 to Dec 1 | Four Qwen3-8B adapters on a UAA workstation                      | none beat its control                            |
| Dec 1           | LoRA requirement dropped; checker-accepted results moved to Lean | 1,349 laws with both halves verified             |
| Dec 1 to 3      | Six order-five pairs with SAT, SMT and first-order provers       | all six still open                               |

## Where things are

| Path | What it holds |
|---|---|
| [`NOTEBOOK.md`](NOTEBOOK.md) | The lab notebook: every run, prediction and result, timed from the system clock. Start here. |
| [`runs9/discovery/`](runs9/discovery/) | The verified laws: `VERIFIED.md` (the 1,349), `DISCOVERY.md` (open-list candidates and their evidence), the Lean model files and proofs |
| `p9/`, `runs9/` | Phase 9, Nov 30 to Dec 3: workstation adapters, symbolic proposers, Lean verification, the order-five search |
| `p8/`, `runs8/`, `tests8/`, `proofs/phase8/` | Phase 8, Nov 13 to 29: LoRA proposers on Austin laws (hints, rewrite systems, repairs, clause forms), finite-collapse derivations and their Lean proofs |
| `proofs/` | Lean 4 files, by phase |
| `src/`, `protected/`, `bursts/`, `runs/`, `tests/` | Phases 1 and 2 (Nov 8): prompts, scoring, LoRA training, the burst runner and the protected evaluation gate ([`docs/README_lab_phase1-2.md`](docs/README_lab_phase1-2.md)); `src/qwen5.py` is the PyTorch Qwen runtime used throughout |
| `runs3/` to `runs6/`, `specs3/` to `specs6/`, `cfg3/` | Phases 3 to 6 (Nov 8 to 9) |
| `PHASE*_PLAN.md`, `SESSION_REPORT*.md`, `RUNBOOK_PHASE7.md`, `frontier.md` | Plans and session reports |
| `handoff/` | Snapshots of the lab's state; `handoff/phase8/INVARIANTS.md` holds the rules followed from Nov 13 on |
| `research/` | Design notes, literature notes and reviews |
| `paper_v2_src/`, `paper_tools/` | An earlier internal write-up (Nov 8 to 9) and the scripts that computed its numbers |
| `tools/` | Lab utilities |
| [`final_deliverables/`](final_deliverables/) | The final report |

## Running the code

The code ran on a Windows 11 laptop (Python 3.13, RTX 5090 laptop GPU), on a Linux workstation at UAA with a 96 GB GPU,
and on two cloud VMs. Main packages on the laptop: torch 2.14.1 (CUDA 13), transformers 5.22.2, peft 0.21.2, z3-solver 5.3.3.0, numpy,
scipy, sympy and networkx. Lean files were checked with Lean 4.35.0 (`lean +leanprover/lean4:v4.35.0 <file>` for files
without imports; files that import Mathlib need a Mathlib project). Modules run from the repository root, for example
`python -m p9.verified`, which wrote `runs9/discovery/VERIFIED.md`.

Not included:

- model weights (Qwen3 0.6B to 8B, Qwen3.5-27B) and the trained adapters;
- raw solver output, run logs and scratch files (about 87,000 files, 1.9 GB), which stay on the lab machines;
- `external/`: third-party tools and benchmark data, such as ALPS and the Vampire prover. Following the lab's own rule,
  the ALPS answer folders and the Trace-Tree data were never read, and they are not here either.

Absolute paths in scripts point at the original machines. Host addresses and account names were replaced by
placeholders (`<box>`, `<vm1-ip>`, `<vm2-ip>`, `<user>`).

## How this was made

The code, runs and notes in this repository were produced by Claude Code agents (Anthropic) working under Radames
Mercado-Barbosa's direction, and every commit is authored "Claude (lab agent)". The commits after November 22 add the
work that had not been committed yet and this README; the 129 commits before them are unchanged.

## References

1. E. Xie, W. Ye, and A. Zhang. ALPS: Measuring valid creativity in large language models with mathematical
   construction. arXiv:2608.15979, 2026.
2. M. Bolan, J. Breitner, J. Brox, et al. The Equational Theories Project: Advancing collaborative mathematical research
   at scale. arXiv:2512.07087, 2025.
3. E. J. Hu, Y. Shen, P. Wallis, Z. Allen-Zhu, Y. Li, S. Wang, L. Wang, and W. Chen. LoRA: Low-rank adaptation of large
   language models. arXiv:2106.09685, 2021.
4. L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. In *Automated Deduction – CADE 28*, 2021.
5. A. K. Austin. A note on models of identities. *Proceedings of the American Mathematical Society*, 16, 1965.
