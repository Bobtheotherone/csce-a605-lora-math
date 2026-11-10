# Phase 7 — pre-registration of the validation V0–V5 of the retention–plasticity duality

**Stage 1 written 2026-11-09 19:30–19:45, before any dev or confirmation run.** Stage 2 (numeric thresholds and the
selected knob values, both produced by the rules below, plus code hashes) is appended in §9 and frozen in
`research/prereg/V7_FREEZE2.json` before any confirmation datum is loaded. `src/ret7.py` refuses to load the
confirmation setting until that file exists and the frozen code is unchanged.

Subject: memo `research/PHASE7_R1_LORA_MATH.md` (C1 = Lemma A + Theorem B; C2 = verifier-free retention bound).
The user's instructions of 2026-11-09 ~19:15 are applied: V1 short and a correctness test only; V5 pre-registered
with deep LoRA and four arms at equal certified floor; V4 on deep and head adapters; one bounded mathematics session
afterwards; the covering-design plan stays paused.

Labels: this validates the agent's own mathematics about LoRA. It is not a LoRA-made discovery. Nothing here is
called new.

## 1. What was seen before this document

- R1 exploratory run (plain base model, CPU): 136 fold-A prompts, 8 fold-B, 8 WORD8, 8 FDE targets
  (`research/r1_gauge_real.json`).
- Build step at 19:22 (`research/v7_lptime.py`, plain base model, GPU fp32): final hidden states of 1,536 fold-A
  prompts and 4 fold-B prompts, to time the forward pass (35 s) and the LP (29 s). It printed one gauge value for one
  fold-B target (40.6 at unit tolerance) and the singular-value decay of the protected activations.
- Counts only of every free pool (`research/v7_counts.json`): tasks, clusters, K and |V| per family and fold. No
  prompt, activation or outcome of the phase-2 pools has been computed.
- Phase-1 search data were used by phases 1–6 of this project for other hypotheses.

## 2. Common definitions

- **Model.** Qwen3-0.6B, fp32, GPU. Proposer: letter logits at the last prompt position (`src/lm.py`), softmax over
  the task's own K option letters (K = 20–22), default repair prompt.
- **θ₀ (the model that has something to retain).** Base + a stage-0 LoRA trained on the *old* tasks and merged:
  ℓ_V = −ln q(V), r = 16, α = 32, the lab's seven target modules, 600 steps, batch 8, lr 2·10⁻⁴ cosine, seed 0.
  - **Sanity gate S0.** MLR(base) − MLR(θ₀) ≥ 0.20 nats on the old held-out tasks. If it fails, the setting is
    reported as uninformative and nothing downstream is interpreted.
- **Settings.**

  | | old tasks (θ₀ trains on fold A) | protected set P | old held-out | new tasks: train / test |
  |---|---|---|---|---|
  | **dev** | phase-1 search, families REL3, FUN4, ENDO24 | 1,536 fold-A tasks | fold B of the same families | GRAPH5 fold A / fold B (539 tasks, 53 clusters) |
  | **confirm** | phase-1 search, all four families | 1,536 fold-A tasks | fold B (1,979 tasks, 197 clusters) | phase-2 search BOOL3, SET12, MAT2F3, PERM5: fold A (2,865 tasks) / fold B (2,971 tasks, 236 clusters) |

  P = the first 1,536 tasks of old fold A in the order of sha256("v7|P|" + id). 1,536 > 1,024 = hidden size.
  Phase-1 fold B is touched in dev (under a different θ₀). The confirmatory statistics of V3 and V5 use phase-2 fold B
  only, which is untouched. Phase-2 `t-search` and phase-1 `t-search` are used for activations only (V0, V2), never
  for fitting. No gated, fresh or sealed pool is read. Fresh sets are not burned.
- **Adapters on top of θ₀.**
  - *head*: ΔW ∈ ℝ^{22×1024} added to the 22 letter rows of the readout, applied outside the tied embedding. This is
    exactly the model of Theorem B.
  - *deep*: LoRA r = 8, α = 16 on `q_proj` and `v_proj` of all 28 layers (917,504 parameters). Not covered by the
    optimality half of Theorem B.
- **Certificate.** For an adapter, osc_j = max − min over the K_j option letters of (z′_j − z_j) at protected prompt
  j, from fp32 logits computed with identical batches. Certified at tolerance ε iff max_{j∈P} osc_j ≤ ε. By Lemma A1
  every event at every protected prompt then keeps its probability within e^{±ε}.
- **Tolerance.** Primary ε = 0.05 (floor e^{−0.05} = 0.951). Secondary ε = 0.2, reported, not part of any verdict.
- **Shrink to the floor.** Head: s* = min(1, ε / max_j osc_j), exact because osc is linear in the scale. Deep: all
  LoRA B matrices are multiplied by s; s* is found by 10 bisection steps on the 256 protected prompts with the
  largest osc at s = 1, then verified on all of P, multiplying s by 0.97 until the full check passes. The reported
  adapter always satisfies the certificate on all of P.
- **Metrics on a task set.** MLR = mean ln(rank of the first certified repair), protected metric, pessimistic ties
  (paper T12.3). Secondary: mean −ln Q(V), mean excess effort (1 − Q)/Q, log-odds gain of V.
- **Gain.** G_arm = MLR(θ₀) − MLR(arm) on the new-task test set; positive is better.

## 3. Arms (the same for head, V3, and deep, V5)

All arms see the same new-task training data, steps, batch, learning rate and seeds. Each has one knob with a
three-point grid; the value is selected on dev (rule below) and frozen in stage 2.

| arm | objective | knob and grid |
|---|---|---|
| OSC | ℓ_V + λ·mean_j (relu(osc_j − ε/2)/ε)² on a protected batch | λ ∈ {1, 10, 100} |
| KL | ℓ_V + β·mean_j KL(q₀,j ‖ q_j) on a protected batch (paper D12.8, ℓ_ret) | β ∈ {1, 10, 100} |
| NULL | ℓ_V with A·(I − QQᵀ); Q spans the protected activations with singular value > tol × the largest (paper T11.7, the lab's `NullSpace`). Deep: activations at all token positions of all P prompts at each adapted layer | tol ∈ {10⁻⁴, 10⁻³, 10⁻²} |
| PLAIN | ℓ_V only | fraction of the steps ∈ {0.25, 0.5, 1} |
| BASE | θ₀ unchanged | — |

Every trained arm is then shrunk to the same certified floor (§2).

- **Deep training.** 300 steps, 16 new tasks and 16 protected prompts per step, AdamW lr 3·10⁻⁴, warm-up 10, cosine,
  gradient clip 1, bf16 autocast in training only; certificates and evaluations in fp32.
- **Head training.** On cached final hidden states scaled by the median norm of the protected activations:
  1,000 steps, batches of 256 + 256, Adam lr 10⁻², cosine, float64.
- **Trainability gate (dev).** PLAIN at full steps, unshrunk, must gain ≥ 0.10 nats (deep) or ≥ 0.05 nats (head) on
  the dev test set. If not, one logged amendment is allowed before stage 2: lr × 3.
- **Knob selection (dev).** Seed 0, ε = 0.05: the grid value with the largest dev-test gain *after* shrink; ties go
  to the first grid value. The ε = 0.2 runs reuse the same knob values (OSC retrained with ε = 0.2 in its penalty).

## 4. V0 and V2 — the gauge on real activations

γ(a) = max{φ·a : |φ·u_j| ≤ 1 ∀ j ∈ P} (HiGHS dual simplex; the dual value Σ|λ_j| is read from the same solve).
Reported as ε·γ at ε = 0.05: the largest log-odds gain any certified head adapter can give at that target.

- **V0 (dev, θ₀ of the dev setting).** 30 targets per group: near (old held-out, 10 per family), far-newfam (GRAPH5
  fold B), far-WORD8 (phase-1 `t-search` fold B), FDE (search fold B). Hash-chosen. No hypothesis.
- **Threshold rule.** τ_near = 1.5 × median_dev(εγ, near); τ_far = median_dev(εγ, far-newfam ∪ far-WORD8) / 1.5.
  The threshold prediction is *formed* only if τ_far > τ_near, i.e. the dev ratio of medians exceeds 2.25.
- **V2 (confirm, θ₀ of the confirm setting).** 60 near (phase-1 fold B, 15 per family, the 8 tasks seen in R1
  excluded), 60 far-newfam (phase-2 search fold B, 15 per family), 30 far-heldout (phase-2 `t-search` fold B,
  15 per family), 30 FDE (descriptive).
  - **Ordering test.** One-sided Mann–Whitney, far (90 repair targets) > near (60), α = 0.01.
  - **Threshold test (if formed).** median(εγ, far) ≥ τ_far and median(εγ, near) ≤ τ_near.
  - *Supported:* ordering test passes and, if formed, both thresholds hold. *Ordering only:* ordering passes,
    threshold prediction not formed or missed. *Refuted:* median far ≤ median near, or the ordering test fails.
  - Also reported: ‖φ‖₂ of the optimal certificate, because an optimum that needs a huge norm is fragile.

## 5. V1 — correctness test of the theorem in code (short; not evidence)

Confirm setting, 20 targets (the first 10 near and the first 10 far-newfam of V2), ε = 0.05. Pass iff all hold:
- (a) LP duality: |primal − dual| / dual ≤ 10⁻⁶ and ‖Uᵀλ − a‖/‖a‖ ≤ 10⁻⁶.
- (b) Certificate: with the rank-one head adapter Δ = εφ(·)·1_V installed, every letter probability at every protected
  prompt lies within e^{±ε} of its old value (22 × 1,536 checks per target, float64 on the stored activations).
- (c) Effort: ln of the excess-effort ratio at the target equals −εγ to relative 10⁻⁹.
- (d) Upper bound: every shrunk head adapter of V3 has osc at each of the 20 targets ≤ εγ and log-odds gain of V ≤ εγ.
- Descriptive only: the same adapter evaluated on activations recomputed with a different batch composition (the
  floating-point sensitivity of the optimum).

A failure means a defect in the code or in the theorem's stated scope; it must be found before anything else is read.

## 6. V3 (head) and V5 (deep) — matched arms at equal certified floor

- **Design.** Confirm setting; arms of §3 with the frozen knob values; shrink to ε = 0.05; evaluate on the new-task
  test set (phase-2 search fold B). Seeds: head 0–4, deep 0–2.
- **Statistic.** Per-task ln rank. D_c = MLR(c) − MLR(OSC) for c ∈ {KL, NULL, PLAIN}; G_OSC = MLR(θ₀) − MLR(OSC).
  Two-level bootstrap, 10,000 replicates, seed 7: seeds and clusters resampled with replacement.
  One-sided p = (1 + #{replicate ≤ 0}) / 10,001.
- **Hypothesis H5 (deep; primary, the user's test).** At equal certified floor, the oscillation-trained LoRA has a
  larger held-out gain than each of the KL-anchored, null-space and plain LoRA.
- **Hypothesis H3 (head; secondary).** The same for head adapters.
- **Verdict, separately for V5 and V3.**
  - *Confirmed:* G_OSC ≥ 0.05 nats with p ≤ 0.05, and D_c > 0 for all three controls with Holm-adjusted
    significance at family level 0.05.
  - *Refuted:* G_OSC < 0.05 nats, or some control is better than OSC with Holm-adjusted significance (mirrored test).
  - *Partial:* anything else; every comparison is reported with its interval.
- **Reported with equal prominence.** Per-arm gain, s*, osc before shrink, per-family gains, the seed-level sign of
  each comparison, the secondary metrics, the ε = 0.2 results (deep: seed 0 only), training and certification time.
- **Observed retention on unprotected old tasks (descriptive).** On the old held-out set: ΔMLR and the exact
  ρ_ret(B) for B ∈ {1, 8, 64}. The certificate does not cover these prompts. "Generalises" is recorded per arm iff
  ρ_ret(B) ≤ 1 − e^{−ε} for all three B.
- **Frontier comparison (descriptive).** On the 60 far-newfam targets of V2: realised log-odds gain of each arm
  divided by εγ(a). For head arms it must be ≤ 1 (V1d). For deep arms a value above 1 measures what the readout
  frontier leaves open.

## 7. V4 — the verifier-free retention bound on head and deep adapters

- **Population.** The old held-out tasks of the confirm setting (V known exhaustively, so Q and Q′ are exact).
- **Adapters.** Every shrunk adapter of V3 and V5 at ε = 0.05, plus the unshrunk seed-0 adapter of every arm
  (where forgetting may be real).
- **Procedure.** 1,000 replicates per adapter: draw n = 1,979 tasks with replacement, one stored success
  a ~ q₀(·|V) per task, X = min(q′(a)/q₀(a), 1), U = 1 − X̄ + √(ln(1/α)/(2n)), α = 0.05.
  Target: max over B ∈ {1, 2, 4, 8, 16, 64} of the exact ρ_ret(B) (paper C14.4).
- **Validity (must hold; a correctness test).** Coverage = share of replicates with U ≥ target ≥ 0.93 for every
  adapter (0.95 minus Monte-Carlo error). *Refuted* otherwise.
- **Usefulness (the empirical question).** Gate: accept iff U ≤ ε_ret = 0.05 (paper C14.4).
  *Useful* iff every adapter whose exact target is ≤ 0.01 is accepted in ≥ 90 % of replicates.
  *Valid but loose* otherwise. No adapter whose exact target exceeds 0.05 may be accepted in more than 5 % of
  replicates (follows from validity; checked).
- Reported: median slack U − target per adapter, split by head and deep, and verifier calls: 0 against 1,979 × B.

## 8. After validation

One bounded mathematics session (about one hour, no data) on the open frontier "protect only the certified set".
It is not part of this pre-registration and decides no verdict here.

## 9. Stage 2 (appended before any confirmation datum is loaded)

*To be filled from the dev outputs by the rules of §3 and §4, with any amendment and its reason.*
