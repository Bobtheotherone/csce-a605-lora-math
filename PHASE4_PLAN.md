# PHASE 4 PLAN — one useful serendipitous discovery by the LoRA proposer (pre-registered)

Written 2026-11-08 12:50, BEFORE any phase-4 evaluation data exists. **Re-read after every compaction** (memory
`phase4-plan`), with `PHASE3_PLAN.md` (§10 refinements), the NOTEBOOK tail and `paper_v2/PAPER_V2_PLAN.md`. Everything in
§§1–7 is pre-registered; refinements only before the freeze of `protected/phase4/MANIFEST4.sha256`, reasons logged in
NOTEBOOK; after the freeze no bar moves. Phase-3 bars, ledgers and verdicts are untouched (phase 3 is closed).

## 0. Why a phase 4
Phase 3 showed (power analysis on free data) that its usefulness criterion (v) was unattainable for ANY single law:
repair menus' useful facts are structure-level implications, each relevant to a handful of tasks. A test of "one useful
discovery" therefore needs a downstream workload in which one law CAN have broad reach. Phase 4 keeps (i)–(iv) of
phase 3 and replaces (v) by usefulness as a reusable lemma (D8.1 certified rule; T9.3 accounting): the fraction of the
class's theorems that the lemma NEWLY lets a fixed sound derivation engine prove, on fresh theorems it was not selected
on. The user's instruction (12:45): push hard, strongest model, scaled experiment, vet legitimacy and novelty.

## 1. Domain and data (reused, read-only)
Classes, grammar G3, checkers: frozen phase-3 modules (algebra3, laws3, check3, tasks3). Held-out classes LOOP, QND,
AFF. Work tasks = phase-3 repair tasks: W-search (free), W-select (gated), W1 and W2 (phase-3 fresh pairs, NEVER
opened in phase 3; phase 4 uses each exactly once). Training data: training classes only (phase-3 SFT artifacts).

**Theorem pools (new).** For K ∈ {LOOP, AFF}: target theorems = canonical G3 laws, outside POOL3, drawn from a fixed
seeded stream of `laws3.random_law` (kind EQ/IMP 1:1; EQ total operations 4–6, IMP 3–6, uniform), kept iff valid in K
at every enumerated size, non-vacuous, irreducible and nontrivial (exact checks). Law space split by a salted hash of
the canonical key (salt `md-lab-v4|`): 50% TARGET-ELIGIBLE, 50% RESERVED. Target-eligible laws go to pools by a second
hash: T-search 40%, T-select 15%, T1 15%, T2 15%, T-sealed 15% (sealed laws are skipped before any check: never
materialised). Quotas per class: T-search 600, T-select 300, T1 300, T2 300 (fewer if the stream's budget of draws
runs out; counts reported). QND has no targets (no QND law can be certified novel, phase-3 refinement (b)).

## 2. Discovery definition (phase 4)
(K, λ) is a discovery iff (i)–(iv) of phase 3 hold (Checker.certify: valid at all sizes, non-vacuous, irreducible;
checked magma countermodel; checked countermodel to KB_K = applicable corpus ∪ valid frozen facts), with (i) extended:
λ ∉ POOL3 AND λ's key is in the RESERVED half (so λ is no target of any pool), produced on work tasks with provenance
logged first; and
**(v4) useful as a lemma:** with the frozen engine E (§3) and target pool T of K (N targets),
 explained(λ) = #{t ∈ T : E(KB_K ∪ {λ}, t) ∧ ¬E(KB_K, t)},
 LCB = one-sided Clopper–Pearson lower bound of explained/N at level α/m (α = 0.05; m = number of (i)–(iv) records
 of the system in that evaluation — Bonferroni),
 useful iff LCB ≥ p_min = 0.02 AND the T9.3 break-even horizon N* = D_λ / LCB ≤ H = 10,000 theorems, where
 D_λ = (k·|W_K|)/(number of the system's (i)–(iv) records in K) + 2 verifier calls (each explained theorem saves at
 least one exhaustive verification). Selection uses W-search/T-search only; decisions use fresh W_s/T_s.

## 3. The derivation engine E (frozen, sound)
E(R, t): Skolemise t's variables as constants; ground terms = subterms of t; IMP targets assert the antecedent;
bounded E-matching + congruence closure: in each of ≤ 3 rounds, every rule of R is instantiated by syntactic matching
against the current ground terms (EQ rules both orientations; IMP rules fire when their instantiated antecedent sides
are congruent; variables not bound by matching range over the current ground terms, capped), instances are added and
the closure recomputed, ≤ 300 ground terms. t is derived iff its goal sides become congruent. Soundness: every added
equation is an instance of a rule valid in K under t's hypothesis, so E(R, t) ⇒ K ⊨ t (tested exhaustively).

## 4. Systems and budgets
k = 64 proposal slots per work task (4× phase 3; the GPU now runs at full power). Full system (refined on search
before the gate): Qwen3-4B (strongest local model) with LoRA trained on certified training-class artifacts (single
adapter or uniform-mixture bank — phase 3 found routing harmful), fp16 inference with fp16 accumulation (fastest
measured mode), prompt kinds observe/imply (p3v1) plus any new versioned prompt. Controls with the same k:
C-base-4B (untrained Qwen3-4B, same prompts/decoding; also the ladder incumbent), C-stat, C-rand, C-brute.

## 5. Decisions (fresh data, α = 0.05)
- **D4 (primary; the user's goal).** SUPPORT iff the full system has ≥ 1 discovery (i)–(v4) on fresh pair 1 (W1/T1,
  confirm run) AND ≥ 1 on fresh pair 2 (W2/T2, --replicate run of the same system). FALSIFY iff pair 1 was run and the
  full system has 0 discoveries there. Otherwise INCONCLUSIVE.
- **Y4 (secondary).** Y = number of discoveries; full system vs each control on pair 1: paired cluster bootstrap over
  W1 clusters, SUPPORT iff LCB_{α/4} > 0 for all 4 controls and replicated on pair 2; FALSIFY iff some UCB_{α/4} ≤ 0
  on pair 1.
Ladder: gate4 on W-select/T-select (PASS iff Y_cand − Y_inc ≥ 1 with Pr[> 0] ≥ 0.90; budget 8) → PENDING →
confirm4 on pair 1 (promotes on CONFIRMED) → confirm4 --replicate on pair 2.
**Vetting after the decisions (by the agent, reported):** independent re-check of validity; Lean 4 proof for all
structures of the class (Tier A); literature + Mathlib search for the law; label "new to mathematics (not found in the
sources searched)", "rediscovered (known: citation)" or "new to this system"; usefulness reported with its numbers.

## 6. Attainability pilot (declared before running; free data only)
Before the freeze: (a) engine soundness tests; (b) apply (v4) to the 73 certified phase-3 search-split laws on T-search
to check that usefulness is attainable for some laws and not for all. The pilot may expose bugs; it does not set p_min,
H, α or the engine bounds (fixed above).

## 7. Discipline
Burst protocol (NOTEBOOK with clock times, state.json["phase4"], hourly commits, never force-push); `tools.gpu_preflight`
before every GPU chain; sealed pools never generated or read; no installs; downloads only with the user's explicit OK
(Qwen3-8B, ~16 GB, not downloaded); phases 1–3 files, ledgers and paper sources untouched.

## Progress
- [x] 12:48 Qwen3-4B adapter training started (chain4a; phase-3 SFT data)
- [x] 13:14 protected/phase4 (targets4, engine4, utility4, pipeline4, run4, gate4, confirm4, decide4, make_sealed4,
  tests 16/16) frozen in MANIFEST4 (incl. the target cache); refinements r1–r4 logged in NOTEBOOK before the pilot
- [x] 13:10–13:13 pilot (attainability): LOOP 10/68 phase-3 laws useful on T-search, AFF 0/5 (NOTEBOOK)
- [x] 13:05 GPU power cap back (33 W, P5) — cause found by the user (sleep after 15 min idle), fixed ~13:20
- [x] 13:17–16:06 free-split bursts: 10 systems (controls, untrained 4B, 4B single/bank LoRA, prompt and decoding
  variants); LoRA systems Y = 4 (marginal lemmas); NOTEBOOK and SESSION_REPORT_PHASE4 §3
- [x] gate4: query 1 S-4B-r32-L-o2 FAIL (16:47); query 2 B-4B-uni-L FAIL (17:14); budget 6/8 left; no further
  near-duplicate queries (likely <= 2 LOOP clusters in W-select). confirm4/replicate not reached.
- [x] 17:20 decide4: D4 INCONCLUSIVE, Y4 INCONCLUSIVE (fresh pair 1 not run; W1/W2/T1/T2 still fresh)
- [x] vetting (descriptive, free-split LoRA discoveries): Lean all loops 69/69; rediscovered (elementary)
- [x] SESSION_REPORT_PHASE4.md
