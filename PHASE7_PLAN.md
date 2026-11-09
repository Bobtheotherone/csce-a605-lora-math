# PHASE 7 PLAN — DRAFT - NOT FROZEN

Draft written 2026-11-09 ~15:00 in research phase R0 (no runs). Charter: `../frontier.md` v3. Reasoning and
derivations: `research/PHASE7_R0.md`. Numbers: `research/r0_numbers.json`.
**Nothing here binds until the freeze (§10).** Until then every change is logged in `NOTEBOOK.md` with its reason.
After the freeze no bar moves; an infeasible threshold is reported as failed.

## 1. Definitions (copied from the charter §1; frozen with this file)
- **Genuinely open.** Open in every record checked on the freeze day and again on the claim day: the official table;
  arXiv full text, last 12 months; GitHub code and repository search, including unrefereed repositories; the community
  forum archive; a general web search.
- **Discovery.** A certified object that changes the public record on a genuinely open question, verified under §9.
  Progress = a new best-known value. Resolution = a question settled.
- **LoRA-made.** (1) L2 produced it; (2) no matched control gives an equal-or-better result at L2's budget including
  training cost; (3) the symbolic and classical arms at 10× that budget do not either. Otherwise credit goes to the
  arm(s) that found it, with equal prominence.
- **Serendipitous.** Paper D6.9 level L3, operationalised in §7.
- **Quantifiable breakthrough.** Q1 AND Q2 (§5, §6). Q2 without Q1: a discovery with the advantage unproven. Q1 without
  Q2: a measured advantage with no discovery. Neither: said plainly.

## 2. Family, record, splits
- **Family (default, pending the user's preference and the record check):** covering designs C(v,k,t), upper bounds,
  La Jolla Covering Repository. Fallbacks in order: constant-weight codes A(n,d,w); ALPS laws of order ≥ 6 (download).
- **Record snapshot** `protected/phase7/record7.py`: per entry (v, k, t, record value, lower bound, last-improved
  date, snapshot date). Built from a status-only report. No object and no method label of any non-TRAIN entry is read
  by the agent.
- **Eligibility (parameters only):** C(v,k) ≤ K_max, C(v,t) ≤ T_max, record > lower bound, record ≥ 20. K_max and
  T_max are set from engine timings on synthetic parameters, before the snapshot is opened.
- **Splits by salted hash of (v,k,t)** (salt drawn and logged at the freeze):
  TRAIN ≥ 200; GATE n_A ≥ 80; T_req ≥ 120 (requested targets); O = every other record entry (observation only).
- **Gate to proceed:** eligible ≥ 400. If 250–399, shrink TRAIN first, never GATE below 80. If < 250: fallback family.

## 3. System under test (L2) — fixed before any arm touches GATE, T_req or O
- **Model:** Qwen3-8B + LoRA (4B if the pilot shows ≥ 2× proposals per second at equal η̂; decided on TRAIN only).
- **Proposal:** one program in the frozen DSL `src/dsl7.py` (structure only: group generators with parametric integer
  expressions; never blocks). Grammar-masked decoding; canonical form for dedup.
- **Prompt p7-v1 (frozen, hashed):** instance parameters and generic arithmetic facts computed by fixed code; an
  archive excerpt (≤ 3 best programs of this instance, ≤ 2 of hash-chosen sibling instances, with values).
- **Instantiation** `src/inst7.py`: deterministic orbit computation and weighted orbit set cover, cap c_max per call.
- **Verifier** `protected/phase7/cover7.py`: explicit block list → number of uncovered t-sets (0 required) and size.
- **Round (all instances of the active split at once):** n proposals per instance from q̃ = 0.75·q_ϑ + 0.25·q_0, dedup
  against the archive before solving; solve; verify; update archive; elites = first-certified proposals in the
  instance's top-κ, κ = 1/8; one LoRA update on (context without target → elite) pairs, one pass per fresh batch (memo
  §6), soft KL anchor to the frozen base on the round's prompts.
- **Warm start:** R_w rounds on TRAIN only; its full cost is D. **Test time:** R = 5 rounds on the active split,
  starting from the warm-start checkpoint; test-time updates use only that split's own certified feedback.
- **Rollback rule per round:** revert the update if distinct certified programs per instance < 0.5× L0's, or if the
  lower bound of η̂ (next-level mass gain on fresh proposals) ≤ 0.

## 4. Arms and budgets
| arm | definition | seeds |
|---|---|---|
| L2 | §3 | 3 |
| L0 | frozen base, prompt without archive, i.i.d. | 3 |
| L0-ICL | frozen base, same archive context, same rounds | 3 |
| S-GP | grammar-probability model re-fitted to elites, instance-feature buckets, mutation + crossover; fitted on TRAIN at cost D | 3 |
| S-lib | shortest-first enumeration of the DSL, same solver | 1 (deterministic) |
| C-1× | simulated annealing on raw block sets, same verifier | 3 |
| C-10× | as C-1× at 10× budget | 1 |
| L2-frozen, L2-sh | secondary: no test-time update; warm start with shuffled instance labels | 1 each |
- **Budget unit:** exclusive wall-clock seconds of the whole machine (I6), enforced as counts: proposals per instance
  per round, solver calls, c_max, annealing steps. Counts are calibrated to seconds on TRAIN in the pilot.
- **Per-instance budget B** = L2's measured test-time seconds per instance (sampling + solving + its share of the
  updates). Every 1× control gets B + D/N_campaign, N_campaign = n_A + |T_req|. C-10× gets 10× that.
- **Same feedback:** every arm sees its own verifier results; no arm sees another arm's objects or the record objects.
- **To fix on TRAIN before the freeze:** n (default 32), c_max (default 10 s), R_w (default 4), LoRA rank (32), lr,
  batch 16, K_max, T_max, B. The classical curve p_C(b) at b ∈ {B, 3B, 10B} is measured on TRAIN and reported.

## 5. Gate ladder
- **G0 pilot (TRAIN only, before the freeze of budgets).** After 4 rounds: L2's cumulative η̂ gain minus S-GP's ≥ 1 nat,
  and L2 distinct ≥ 0.5× L0. FAIL ⇒ no Gate A for this design; research phase; new design (max 3 designs).
- **Gate A = Q1 (GATE split).** Outcome g_arm(s) = best certified value within budget, median over seeds.
  d_c(s) = g_c(s) − g_L2(s); 𝒟_c = {d_c ≠ 0}; W_c = #{d_c > 0}.
  - **SUPPORTED** iff for every control c ∈ {L0, L0-ICL, S-GP, S-lib, C-1×, C-10×}: |𝒟_c| ≥ 30, W_c/|𝒟_c| ≥ 0.60, exact
    one-sided binomial p < 0.01 for H0: π_c ≤ ½. (Intersection–union: overall level 0.01.)
  - **FALSIFIED** iff for some c the exact test of H0′: π_c ≥ 0.60 rejects at 0.01, or |𝒟_c| < 30 with L2 not ahead.
  - **INCONCLUSIVE** otherwise.
  - Thresholds at |𝒟_c| = 80 / 60 / 50: 51 / 40 / 34 wins. Power at π = 0.70: 0.91 / 0.76 / 0.68.
  - Secondary (reported, not gating): Δ_c = E[Y^L2_B − Y^c_B] with Hoeffding radius 0.346 (n = 80, K = 6, α = 0.05);
    censored log-effort ratios; pooled hit-rate ratios (prediction P1 of the memo); L2-frozen and L2-sh.
  - A GATE run that beats a record is a candidate discovery and follows §6–§9.
- **Main (T_req), only after SUPPORTED.** Same arms, same budgets, fresh seeds. C-10× and S-GP/S-lib at 10× run on
  every instance where any arm reaches < record (reach audit), and on a hash-chosen 25 % of the rest.
- **Replication.** The decisive L2 configuration with a fresh seed on entries of O moved to "requested" by a hash rule
  fixed now; both runs reported.

## 6. Q2 and attribution
- Event: a certified object with value < record on the claim day, for an entry of T_req, GATE or O.
- Credit by the charter rule (§1). All arms' discoveries are tabulated together.
- Strong attribution (reported tier): 6 fresh-seed reruns of L2 at B and of the best control at 10B on that entry;
  6/6 against 0/6 gives a positive Clopper–Pearson lower bound on p_L2 − p_ctrl at joint α = 0.05 (+0.081).
- Report per discovery: old and new value, cascade size, solver calls, seconds, arm, seed, checkpoint hash.

## 7. Serendipity ledger (D6.9 L3)
- 𝒲 = bounds of T_req (and of GATE during Gate A). O is never in a prompt, reward or training set.
- `protected/phase7/ledger7.py` checks every verified object, and every object derived by the frozen rules of
  `derive7.py`, against **all** record entries. Derived objects are re-verified by `cover7.py`.
- L3 hit: entry in O, value < closure of the record under the frozen rules. Cross-entry hit (prompt s, improvement on
  s′ ∈ 𝒲, s′ ≠ s): reported separately. Utility u = cascade size (exact integer).
- O-hits are written sealed; opening times: after Gate A and after Main. Early reading voids the run.
- Novelty is relative to the dated record and the fixed rules, not semantic independence (memo §2.3).

## 8. Integrity
- Proposers propose; `cover7.py` accepts. No certificate, no discovery.
- Firewall: the agent writes no program, generator, seed, block or in-context example for any GATE, T_req or O entry,
  and does not inspect such entries to shape the DSL, prompt, solver, limits or rules. DSL, solver and rules are
  developed on synthetic parameters and TRAIN entries only. Recognised constructions are not used and are logged.
- Training data: certified artifacts of TRAIN entries; plus, at test time, the arm's own certified feedback on the
  active split (pre-registered here; controls get the same feedback).
- Provenance: every prompt hash, proposal, solver call, checkpoint and seed is logged with clock time.
- Sealed sets, downloads, installs, system settings, submissions: the user's decisions only.

## 9. Verification and claims (charter §8)
1. Frozen verifier with pytest (positive cases; mutation cases must be rejected).
2. Independent verification, one subagent per candidate: own checker in a second language, never reading lab code;
   Lean 4 `decide` proof where the object is small enough, otherwise two independent checkers and the published object.
3. Record re-check on the claim day (status-only subagent).
4. Precise label, e.g. "new best-known upper bound C(v,k,t) ≤ N (previous M, source, date)".
5. Credit decision, then the user is told. Any public submission is the user's decision.

## 10. Freeze procedure
`protected/phase7/` (record7, cover7, derive7, ledger7, gate7, split salt), this plan, the prompt, DSL, solver and arm
specs are hashed into `protected/phase7/MANIFEST7.sha256`; `tests/test_phase7.py` checks the manifest. The freeze is
logged in `NOTEBOOK.md` with clock time **before** any arm touches GATE, T_req or O.

## 11. Open items before the freeze
- User: family preference; approval of the table download and of optional installs (see the R0 question batch).
- Record check results and eligible count; K_max, T_max; budget calibration; G0 result; power simulation on TRAIN.
- Exact list of derivation rules, taken from the family's general theory, each with a unit test.

## Progress
- 2026-11-09 15:15 — R0 done: memo, this draft, runbook. No runs. Next: runbook step 1 on AC power.
