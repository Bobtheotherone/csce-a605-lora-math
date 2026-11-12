# Phase 7 — pre-registration of the validation V0–V5 of the retention–plasticity duality

**Stage 1 written 2026-11-09 19:22–19:29 and committed at 19:29:25 (commit 34c7680), before any dev or confirmation
run.** (The first committed text gave the times as "19:30–19:45"; that was written ahead of the clock and is
corrected here. Later edits to this file are visible in git.) Stage 2 (numeric thresholds and the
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

### 9.1 Amendments made before stage 2, with reasons

- **A1 (19:33, before any run).** Theorem B needs one fixed index set, but the certificate of §2 uses each prompt's
  own K_j letters and K varies between 20 and 22. A head adapter certified that way may move the rows of letters 21
  and 22 freely at prompts that have only 20 options, so the bound osc(M·a) ≤ εγ(a) is guaranteed only on an index
  set common to all prompts. Therefore **V1(d) and the frontier ratio of §6 are evaluated on the law restricted to
  the first 20 letters** (K ≥ 20 in every pool, `research/v7_counts.json`). The certificate, the shrink and the
  verdicts of V3 and V5 are unchanged. V1(b) and V1(c) use rank-one adapters φ(·)·1_V, for which the certificate
  holds on any index set.
- **A2 (19:33, before any run).** Deep training runs in fp32 throughout, not in bf16 autocast. Reason: bf16 hidden
  states carry logit noise of the order of ε = 0.05, which would corrupt the oscillation penalty and the KL anchor.

- **A3 (19:40, after the dev θ₀ training showed 0.55 s per step at batch 8 in fp32; before any arm was trained).**
  Deep arms use 8 new tasks and 8 protected prompts per step instead of 16 and 16; steps stay at 300. Reason: at
  16 + 16 the dev grid and the confirmation runs together would take about 5 hours. The change applies to every arm.

- **A4 (19:52, after the dev head grid; edge rule, applied to every arm, head and deep).** If the selected value
  of an arm lies at an edge of its grid, the grid is extended once by one point beyond that edge (factor 10 for λ, β,
  δ and tol; factor 2 for the step fraction, never above 1) and the selection is repeated. Reason: on the dev head
  grid OSC was selected at λ = 1 and PLAIN at 0.25, both lower edges.
- **A5 (19:52, after the dev head grid; one added arm with its own, separate verdict).**
  - *What the dev head grid showed* (seed 0, ε = 0.05, gain after shrink on GRAPH5 fold B): OSC 0.011 (λ = 1),
    KL 0.003, PLAIN 0.002, NULL 0.064 at tol 10⁻³ (418 free directions) and 0.001 at tol 10⁻⁴ (3 free directions).
    Unshrunk gains were 0.5–0.8 for KL, PLAIN and NULL. So on dev the relaxed null-space arm beats the registered
    OSC arm at the head.
  - *Reading.* Theorem B puts the optimum in directions where the protected activations vary little. A penalty on a
    raw-coordinate adapter does not find those directions; a projection does.
  - *Added arm OSC-W.* The OSC objective with the adapter input multiplied by P = (C/c̄ + δI)^{−1/2}, where C is the
    second-moment matrix of the protected activations (head: final hidden states of P; deep: inputs of the adapted
    modules at all token positions of P, per layer) and c̄ = tr(C)/d. λ is the value selected for OSC.
    Knob δ ∈ {10⁻⁵, 10⁻³, 10⁻¹}. This is the soft form of the NULL arm's projection plus the oscillation penalty.
  - *Status.* H3 and H5 keep the **registered OSC arm** and their verdict rules unchanged. OSC-W gets separate
    hypotheses **H3′ and H5′** with the same verdict rule (OSC-W against KL, NULL and PLAIN, Holm over three).
    Both are reported with equal prominence, and OSC-W is always labelled as an arm added after seeing dev data.

- **A6 (20:02, after the first deep dev run; compute and scale).**
  - *What was seen.* Deep OSC at λ = 1, 300 steps: training 387 s, certificate and evaluation 189 s. The penalty
    ended at 53.6 against a task loss of 4.6 (4.0 at the start): the penalty dominated and nothing was learned.
    Gain 0.037 unshrunk, −0.0001 after shrink (s* = 0.021). That run is set aside (`runs7v/dev/deep/superseded/`).
  - *Changes, all arms alike.* Deep training uses **150 steps** (not 300). The shrink uses 8 bisection steps on the
    128 worst protected prompts (not 10 on 256); the final check on all of P is unchanged. Reason: at 9.6 minutes a
    run, the dev grid and the confirmation runs would take about five hours.
  - *Change for one arm.* The deep OSC grid becomes λ ∈ {0.01, 0.1, 1} (the registered grid {1, 10, 100} starts
    where the penalty already dominates). The edge rule A4 still applies once. This helps the registered arm; it is
    made on dev data, before any confirmation datum exists.
  - *Consistency.* OSC-W always uses the λ finally selected for OSC (head: 0.1 after the edge extension; the three
    head OSC-W dev runs made with λ = 1 before that extension are discarded and rerun).
  - *Order of the confirmation runs.* Seeds 0, 1, 2 at ε = 0.05 first; the two extra ε = 0.2 trainings last. If the
    evening runs out, the deep ε = 0.2 results (secondary) are reported as not run.

- **A7 (20:14; added analysis V6, head adapters only, separate verdict; no GPU training of the backbone).**
  - *What was seen* (exploratory, dev, seed 0, `research/r2_certset_dev.py`, written for the mathematics session
    R2): a head adapter trained with a penalty on the loss of *certified* log-odds, in the whitened coordinates of
    OSC-W, gained 0.95–0.99 nats on GRAPH5 fold B with every protected prompt keeping the log-odds of its certified
    set within 0.027 (tolerance 0.05). The best arm at the every-event floor gained 0.15; PLAIN unshrunk 0.81.
  - *Certified-set floor.* L_j = change of the log-odds of the certified set V_j at protected prompt j, over the
    prompt's own letters. An adapter is certified iff min_{j∈P} L_j ≥ −ε. By R1-A3 this bounds the growth of the
    expected number of failed draws by e^{ε}. It is weaker than the certificate of §2: other events may move.
  - *Rescaling.* For a head adapter ΔW, s_c = the largest s on the grid 10^{−4+4k/79}, k = 0…79, with sΔW
    certified (0 if none).
  - *Arms.* The five head arms of V3 (same trained ΔW, rescaled to s_c), plus CERT (ℓ_V + λ·mean_j
    (relu(−L_j − ε/2)/ε)², raw coordinates) and CERT-W (the same in the whitened coordinates, δ = the value selected
    for OSC-W). Knob λ ∈ {0.1, 1, 10}, selected on dev by the gain at the certified-set floor, edge rule A4.
  - *Hypothesis H6.* At equal certified-set floor (ε = 0.05), CERT-W has a larger held-out gain than each of KL,
    NULL and PLAIN. Same statistic, seeds 0–4, bootstrap, Holm and verdict rule as V3. The comparisons with OSC,
    OSC-W and CERT are reported.
  - *Reported with it.* On the old held-out tasks (not protected): ΔMLR, exact ρ_ret(B) for B ∈ {1, 8, 64}, and the
    share of tasks whose certified log-odds fall by more than ε.
  - *Not done here.* The same for deep LoRA. It needs its own pre-registration and about 1.5 GPU hours.

- **A8 (2026-11-12 09:56; precision of the deep shrink, all arms alike; before stage 2).**
  - *What was seen.* The 8 bisection steps of A6 were linear in s, so the screen returned multiples of 1/256 and
    exactly 0 below that. Five dev deep runs came back with s\* = 0 (three PLAIN, two OSC-W), and at s\* ≈ 0.012 the
    step was a third of the value.
  - *Change.* The 8 bisection steps are taken on log₁₀ s ∈ [−4, 0] (steps of 3.7 %). The final check on all of P and
    the 0.97 back-off are unchanged; below 10⁻⁴ the scale is set to 0.
  - *Consequence for dev.* The shrink of every stored dev deep adapter is repeated with the new rule, without
    retraining (`python -m tools.v7 reshrink`; the earlier result files move to
    `runs7v/dev/deep/superseded/pre_A8/`), and the selection rule of §3 is applied again to the new table. This can
    only raise a scale. It helps the controls at least as much as the lab's arms.
- **A9 (2026-11-12 09:56; reported quantities only, no verdict changes; before stage 2).**
  - *What was seen* (exploratory, dev, `research/r3_checks.json`): whitened head directions fitted on the 1,536
    protected prompts move old held-out prompts 3.5 times as much as the protected ones at the selected ridge
    δ = 10⁻⁵ (1.9 times at 10⁻³). And the deep NULL arm works through token types absent from the protected prompts.
  - *Added to every table of V3, V5 and V6,* per arm, on the old held-out set at the registered floor: the largest
    oscillation, the share of prompts with oscillation above ε, the share whose certified log-odds fall by more
    than ε, and the ratio of the mean oscillation on old held-out prompts to that on P. Computed by
    `tools/v7_report.py` from the stored arrays. The registered arms, knobs, floors and verdict rules of V3, V5 and
    V6 are unchanged; in particular OSC-W and CERT-W keep the ridge selected by the registered rule.
  - *Stated in advance (R3 memo, Q1).* V5 on the confirm setting is expected to show NULL as the best deep arm and
    to refute H5 and H5′, because the phase-2 families also bring new vocabulary. V5 is run as registered anyway.
- **Added analysis V7 (2026-11-12; its own pre-registration, `research/prereg/PHASE7_V7_PREREG.md`, stage 1
  committed 09:54 before any V7 run).** Refinement of a family that is already in the retention set, where the
  null-space arm has no free directions. It has separate hypotheses (H7a–H7c) and changes nothing in V0–V6. Both
  documents are frozen by the same `V7_FREEZE2.json`, so the confirmation pools are touched once.

### 9.2 Values produced by the rules of §3 and §4

*To be filled from the dev outputs.*
