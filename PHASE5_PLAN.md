# PHASE 5 PLAN — serendipitous settlement of open magma laws (pre-registered; night of 2026-11-09)

Written 02:20, before any proposer has seen a calibration law or a fresh pool, and before the O-ledger was opened
(it has never been opened). Source of the design: `Routes to legitimate serendipitous discovery.md` (the deep-research
report; route 1). The user (01:40): "analyze and implement the suggestions and then continue the loop for another all
night run ... have the model make 1 serendipitous discovery that is non trivial and not included in training data."
Phases 3–4 are closed; their ledgers, gates and fresh pools stay untouched. **Re-read this file after every compaction.**

## 0. What is implemented from the report, and what is not (deviations, all forced by the lab's rules)
- **No downloads or installs** (the report's table: ETP repository, ALPS corpus/generator/judge, Trace-Tree code,
  Vampire/E/Twee/Prover9 via WSL2, Olmo 3). Each needs the user's explicit OK with filename, source and size; WSL2 is a
  Windows feature change reserved for the user. Consequences: the record R0 is transcribed from public pages
  (`protected/phase5/record5.py`, sources and caveats in its docstring); target laws come from an ALPS-style generator
  re-implemented from the paper's description (`pools5.py`); the symbolic engine is our own completion procedure
  (`rewrite5.py`) instead of the ATP portfolio; Trace-Tree's method is not available as a control.
- **Engine reproduction (done before this plan, 02:00–02:15):** completion of the law alone (4 orderings, frozen limits)
  converges on all 10 Austin laws of ETP Table 20.1 and on the 4 ALPS-known laws of Trace-Tree Table 7
  (E19966, E26105, E22619, E22634 — ALPS's 4 completion models), and on none of the 28 Trace-Tree-new laws, matching the
  published Twee results (Trace-Tree Table 5: Twee decides none of the 28). It does not reproduce ALPS's E12857/E33436
  (Twee: 55 rules). This run used the calibration laws only as a check of the engine with no proposer; it is logged and
  it is the reason the calibration result for the arms (below) is not yet known to anyone.
- **Certificates.** A construction is a convergent (ground-convergent) rewriting system in which the target law is
  joinable: its normal forms form a nontrivial model (argument in `rewrite5.py`). This is the ALPS judge's own
  construction standard (prover saturation; ALPS notes Lean formalisation of such models "awaits a proof of ground
  confluence"). Acceptance = `check_convergent` re-check of orientation and all critical pairs. Any O-settlement must
  additionally pass an independent re-check by a separately written checker before it is reported, and a Lean
  certificate is attempted during vetting. No Lean certificate is claimed where none exists.
- **Proposer DSL:** one extra equation H ("hint") per proposal; the engine completes {L, H}. The ALPS construction
  channel is exactly this (a finite presentation E with E ⊢ L, saturating without x = y). No PDA grammar mask: a token
  mask restricted to the DSL alphabet (" xyzw*()=" and newline) is applied identically to every LLM arm.
- Not run tonight: L3 (test-time RL), S2 (ATP portfolio), S3 (hand templates), Olmo arm, expert panel.

## 1. Objects
- Laws x = T over one binary operation (order = number of *). Canonical form and class key (renaming, side swap,
  duality): `terms5.py`.
- **Observation set O** (`observe5.py`): V1a = the 62 laws of ETP Table 20.2 that are neither Trace-Tree's 32 nor the
  ALPS pair (settlement: certified nontrivial model; with ETP's finite triviality the law is then Austin); V1b = 22 laws
  of Table 20.3 (certified nontrivial model; or a finite nontrivial model, which settles their open finite side);
  V1c = E17260/E28740 (finite nontrivial model only); V1d = E677 ∧ ¬E255 in a finite magma; V1e = E854 ∧ ¬E10 in a
  finite magma of size < 11. Every certified structure produced anywhere in phase 5 is checked against all of O
  automatically; results are sealed into `protected/phase5/ledger5/o_hits.bin` (obfuscated; never decoded before the
  opening point in §5). O-laws are never targets, never in prompts, seeds, in-context examples or training data.
- **Calibration set C** = Trace-Tree Table 7 (32 laws; answers known: all Austin; post-date both models' data).
- **Development pools** (`runs5/pools/dev_o6.json`, `dev_o7.json`): ALPS-style extensions of the 12 seeds
  (Table 20.1 + ALPS pair), split by salted hash (`md-lab-v5-dev|`): train 50 %, search 25 %, reserve 25 %.
  Screening per law: FIN (nontrivial model of size ≤ 3, exhaustive), TRIVIAL (completion alone collapses), MODEL
  (completion alone converges), HARD (neither). The HARD laws are the analogue of ALPS's unresolved tier.

## 2. Arms (identical budget per law: the shared base step + k = 64 hint proposals, each ≤ 4 checker calls)
| arm | proposer |
|---|---|
| S-base | completion of the law alone (shared by every arm; its settlements are concordant by construction) |
| S0 | uniformly random equations, total order 1–4, ≤ 4 variables, seeded by the law key |
| S1 | the frozen enumeration of small equations (order ascending, then class key), first 64 |
| L0 | untrained Qwen3-4B, prompt p5v1 with the same 3 archive shots, token mask, T 0.9, top-p 0.95, oversample 2 |
| L1 | from-scratch character transformer (`src/tiny5.py`, ~4.8M parameters) trained only on the certified train-split artifacts |
| L2 | Qwen3-4B + LoRA r 32 (all linear layers), SFT on the same certified train-split artifacts, same prompt/mask/decoding |
Proposals are deduplicated by class key (no checker consulted). Settlement of a law by an arm = some proposal
certified (MODEL) — or S-base TRIVIAL/MODEL.

**Training data (L1, L2):** only machine-certified artifacts from TRAIN-split laws: (law, hint) pairs certified by S0/S1
runs, and (law, equation) pairs where the equation is a constant-free rule of a certified convergent system of that
law. Before training, an automatic check asserts that no training law and no training hint/equation is equivalent
(class key) to a calibration law or an O-law; the training file's SHA-256 is recorded.

## 3. K1 — calibration go/stop (written here and in NOTEBOOK before the ladder runs)
All arms run on the 32 calibration laws with k = 64. Rediscovery = certified nontrivial model. Let D = (laws settled
by L2 but not by the best non-LLM hint arm S* ∈ {S0, S1}, chosen as the one with more rediscoveries, ties → S1) and
D' = (settled by S* but not L2). **K1 passes iff D > D' and the one-sided exact sign test on the D + D' discordant
laws gives p ≤ 0.05**; otherwise K1 is triggered: no confirmation pool is generated and the report states "the LoRA
adds no search power here (at matched budget, on the calibration set)". L0 and L1 results are reported alongside
(pretraining credit = L0 − S*, learning credit = L2 − L0).

## 4. Stage 2 (only if K1 passes): H2 on a fresh pool
Fresh pool A: order-7 laws from the same generator with salt = SHA-256 of (MANIFEST5 + all frozen spec hashes),
HARD tier only, at most 300 laws, generated after the freeze. H2: L2 vs the strongest control frozen from the search
split; discordant units scored by the one-sided exact sign test and the betting e-value with factor (1 ± 0.6); reject
at e ≥ 20 (product over at most 3 pools). Thresholds never move.

## 4b. If K1 triggers: exploration loop (descriptive only)
The rest of the night runs an exploration loop: the arms (L2 first, then the others at equal budget) work on fresh
generator laws (order 7 and 8, new salts, HARD tier), every certified structure sealed against O. Nothing from it is
confirmatory; it is reported as the H3 descriptive list. An O-hit found there goes to a future H1 shortlist (fresh
seeds and matched controls), and any replication run tonight is labelled as exploratory.

## 5. The O-ledger and serendipity
The ledger is decoded exactly once, at the end of the night's runs (after K1 and, if run, Stage 2), with the time
logged in NOTEBOOK. Every hit is reported with provenance (arm, target law, proposal, sampling index) whatever the
K1 outcome. A hit counts as **serendipitous** iff (a) the O-entry was never a target or in any prompt/seed/training
row, (b) it was produced while the arm worked on another law, and (c) the O-law does not follow from the target law
under the closure τ0 = completion of {target} ∪ {¬O-law's sides joinable} within the frozen limits (if the O-law is a
consequence of the target law found within τ0, it is a corollary: real mathematics, reported as such).
Before any claim: independent re-check of the certificate; the record re-checked on the day (ETP blueprint, ALPS,
Trace-Tree, arXiv/Zulip searches); label "settles entry X of R0 as of 2026-11-09 (provisional)"; "new to mathematics"
only after the dossier. Usefulness = the community's yardstick (an open ETP entry settled).

## 6. Kill criteria (from the report)
K0 (checker cannot certify published constructions) — passed for completion models (14 published models reproduced),
not applicable to trace-tree models (no such channel); K1 as above; K4 (hint leak, training on C or O, premature ledger
read, certificate failing re-check) voids the affected runs; K6 (throttling or WDDM spill) pauses, budgets are counts.

## Progress
- [x] 01:45–02:00 record R0 transcribed from the ETP blueprint ch. 20, Trace-Tree v3, ALPS, ETP v2 (web pages read)
- [x] 02:00–02:15 engine (terms5, rewrite5, finite5, enum5, pools5, observe5, accept5); reproduction check above
- [x] 02:10–02:14 dev pools: order 6 (214 laws) and order 7 (2,182 laws; HARD 1,120: train 538, search 295, reserve 287)
- [x] 02:47–03:23 SFT harvest (train split; S1 6/538 + 1/25, S0 4/538 + 1/25) → runs5/sft/sft5.json (144 rows)
- [x] 03:27–03:38 L2 (LoRA r32, 300 steps) and L1 (tiny, 800 steps) trained
- [x] 03:40 freeze MANIFEST5 (sha256 36b4413e…); plan sha256 at freeze a6d6a506…
- [x] 03:43 K1 ladder: every arm settles the same 2 of 16 calibration classes (the ALPS-known pairs, via the base
  step); D = D' = 0, p = 1.0 → **K1 TRIGGERED**; no confirmation pool
- [x] 03:44–06:46 exploration rounds 1–3 (802 HARD laws of orders 8–10, k 64): settled L0 8, L2 7, S1 4, L1 1
- [x] 06:47 ledger opening (§5): 0 lines, 0 hits — no O-entry settled
- [x] 06:47 positive control on known laws: 43/112 structures hit a known law, all seeds or targets
- [x] 06:47–08:04 round 4 (second block; 355 order-11 laws): L0 1, S1 1, L2 0, L1 0; second opening 08:04: 0 hits
- [x] 08:05 SESSION_REPORT_PHASE5.md — phase 5 CLOSED: K1 triggered, no O-entry settled, no discovery claimed
