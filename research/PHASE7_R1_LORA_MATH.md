# PHASE 7 — research memo R1: mathematics of LoRA itself

Written 2026-11-09 15:30–16:06 local time (system clock) by the phase-7 lead (Claude Fable 5.2), at the user's
redirect ("Research phase R1: AI mathematics on LoRA itself"). The covering-design plan of R0 is paused.

**What this is.** My own mathematics about low-rank adapters, extending the paper. It is **not** a LoRA-made
discovery. Status words: **[K]** machine-checked in Lean 4.35.0 + Mathlib here; **[D]** derived here, not
machine-checked; **[S]** standard result, cited; **[A]** assumption; **[J]** judgement.

**What ran.**
- Lean: `proofs/phase7/RetentionDuality.lean`, compiled with `lake env lean` in the Mathlib project
  `C:\Users\dimen\mdtools\lean\MDProofs` (the file imports Mathlib, so the bare `lean.exe +toolchain` call cannot find
  it). Exit 0, no `sorry`, `admit` or `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`; sha256
  `B1B2C63B…54D387`.
- CPU scripts: `research/r1_inventory.py`, `research/r1_numeric.py` (random-instance tests; not certificates),
  `research/r1_gauge_real.py` (exploratory activation measurement, free search split, nothing trained).
- GPU: **none.** `tools.gpu_preflight` exited 1 at 15:39 (33 W limit, P5, 255 MHz) although the laptop is on AC. By the
  charter I started no GPU work and changed no setting. The activation measurement ran on CPU instead and took
  18 minutes in total, longer than intended (§3.6).
- Literature: one subagent, 27 searches and 20 page reads; its verdicts are in §5. I did not open those sources
  myself, so every citation below is "as reported", with its own opened/snippet flag.

## 0. Result in one page

**Recommended candidate: the retention–plasticity duality for adapters under sampling.**

Setting: logits z(x) = W·φ(x), an adapter adds ΔW, outputs are *sampled* from softmax, and a verifier accepts the
certified set V. osc(v) = max v − min v.

1. **Oscillation certificate [K].** If the logit shift at a state is Δ, every event E keeps its probability up to
   e^{±osc(Δ)}, and the odds between any two events move by at most e^{osc(Δ)}. This is the sampling analogue of the
   paper's argmax-margin certificate T11.9, which covers greedy decoding only.
2. **Odds–effort law [K].** E N − 1 = (1 − Q)/Q is the expected number of failed draws before the first certified
   one. A shift of c on V multiplies it by exactly e^{−c}.
3. **Duality [K for both halves given a dual certificate; S for strong duality].** Protect inputs u₁…u_m with
   certificates osc(ΔW·u_j) ≤ ε_j. For a target activation a, the best log-odds gain any adapter of any rank can
   give is exactly

   γ(a) = min { Σ_j ε_j·|λ_j| : Σ_j λ_j·u_j = a }   (+∞ if a ∉ span{u_j}),

   and a **rank-one** adapter attains it. So the target's excess effort can shrink by exactly e^{−γ(a)} and no more.
4. **Consequences [D].** Exact null-space retention (T11.7) is the face ε = 0. When the protected activations span the
   space, T11.7 leaves zero plasticity; the certificate with ε > 0 leaves ε·γ. Rank does not enter the single-target
   frontier. A target inside the signed convex hull of protected activations can gain at most what the protected
   inputs are allowed to lose. Routing (P11.4) pays off exactly where γ is small.
5. **Companion [K core, D bound].** For multi-step sampling the certificate cannot cover all prefixes. There, the
   stored certified outputs give a verifier-free bound: Q′/Q = E_{a∼q(·|V)}[q′(a)/q(a)], and an upper confidence bound
   on the paper's own retention estimand ρ_ret(B) of C14.4 from 3,506 forward-pass pairs instead of 14,023 verifier
   runs.

**Honest size of the result.** The proofs are short. The literature check reports the scalar core of item 3 as
classical optimal-recovery / LP duality (Micchelli–Rivlin 1977, as reported), and item 1 as the exponential-mechanism
inequality. What was *not found* is the statement for adapters: a sampling-retention certificate, a sharp frontier
with a gauge, rank-one optimality, or the link to verifier effort. This is a clean, machine-checked theorem that fills
gaps the paper names itself (§1), not a deep one. Calling it a "breakthrough" would overstate it.

## 1. Inventory of the paper's LoRA results, and the gaps

Status from `theorem_verification.json` (summarised in `research/r1_inventory.json`).

| id | content | status | gap relevant here |
|---|---|---|---|
| D11.1 | LoRA, bank, router | D | — |
| T11.2 | rank(BA) ≤ r; rank of gated sums ≤ Σr_j | K | says what rank bounds, not what rank buys |
| T11.3 | fixed gates = one LoRA of rank Σr_j; parameter-matched controls | K+P | — |
| P11.4 | routed bank ⊋ fixed LoRA (two witnesses) | **P** | qualitative only: no statement of *when* routing helps or by how much |
| P11.5 | bridge attention = standard attention with extra features | K+P | — |
| T11.6 | best rank-r merge, output error ≤ σ_{r+1}‖x‖ | S+P | error in ℓ₂ of outputs, not in sampled mass or effort |
| T11.7 | exact retention by null-space adapters; dim r(d − rank U); zero plasticity at full rank | K+P+H | (Span) unverified when prefixes are not enumerated; plasticity off the span is only an existence statement |
| C11.8 | retention of Y_B under deterministic decoding | K+P+H | its own text: "preservation of a success probability over all seeds needs … every run … (Cov) is then a hypothesis that is not verified" |
| T11.9 | margin > 2‖Δlogits‖_∞ ⇒ same greedy sequence | K+P | greedy only; nothing for sampling |
| D12.6, P12.7 | consolidation gates C1–C4, α/T_max | D, P+H | gate C2 costs fresh verifier runs; C4 inherits T11.7's limits |
| D12.8, P12.9 | objectives incl. ℓ_ret; reward soundness | D+S, P | ℓ_ret has no theorem tying it to retained success (R0 lemma L5: it cannot protect rare sets) |
| T12.3 | mass ⇒ effort | K+P | basis of everything below |
| T13.1–T13.4 | drift bounds for surrogate losses | K+P(+H) | bounds on losses, not on Y_B |
| P13.5 | CE can fall while greedy accuracy falls | K+E+P | proved for greedy; silent on sampling |
| C14.3, C14.4 | consolidation and retention conjectures | **C** | need 14,023 i.i.d. tasks per law (`latex/sec14_system.tex` 336, 362) |

**Gaps.** G1 no retention certificate under sampling. G2 no quantity for plasticity under retention. G3 routing has
no quantitative statement. G4 merging error is not tied to effort. G5 no sound surrogate for retained success under
sampling. G6 C14.3/C14.4 are out of reach at their stated power. G7 nothing on one adapter serving many instances.
G8 no generalisation bound for effort.

## 2. Candidates

### C1. Retention–plasticity duality under sampling (recommended; full derivation in §3)
- **Statement.** §0 items 1–4.
- **Extends.** T11.7 (ε = 0 face, plus a quantity for plasticity), T11.9 and C11.8 (sampling instead of greedy), P11.4
  (when routing is needed), D12.6-C4, and gives C14.4's retention clause deterministically on a protected set. Closes
  G1, G2, G3.
- **Novelty (as reported, §5).** Inequality of item 1: known (exponential mechanism). Scalar duality: known in
  optimal recovery. For LoRA, continual learning or model editing: not found after 8 queries; the nearest work is
  ℓ₂/Frobenius (ROME-type edits) or margin-only (one 2026 paper states the predictive distribution as its open gap).
  Verdict: **new as a statement about adapters, classical in its mathematics.**
- **Proof status.** Certificate, odds law, weak duality, rank-one feasibility and attainment: [K]. Existence of the
  optimal dual certificate (strong duality): [S], finite LP duality. Norm-budgeted form: [D].
- **Laptop test.** §4, V1–V3. The phase-1 proposer is *exactly* this model: `src/lm.py` scores option k by
  `last_hidden @ W_letters[k]`, a linear readout of a 1,024-dimensional activation.
- **Odds [J].** Theorem correct and machine-checked: done. Exact confirmation on the real model (V1): ~95 %.
  Survives a deeper literature check as an adapter result: ~50 %. Judged significant by a specialist: 15–25 %.
- **Significance.** Gives the program its missing piece for "without forgetting" when decoding is stochastic, with
  exact constants, and tells the designer when retention is free, when it is expensive, and when to route.

### C2. Verifier-free retention certificate from stored successes
- **Statement.** q old proposer, q′ adapted, V certified set, Q = q(V) > 0, w(a) = q′(a)/q(a).
  1. ρ := Q′/Q = E_{a∼q(·|V)}[w(a)]. **[K]** (`mass_eq_sum_ratio`)
  2. ln(E N′/E N) = ln(1/ρ) = D − KL(q(·|V) ‖ q′(·|V)) ≤ D, where D = E_{a∼q(·|V)}[ln q(a) − ln q′(a)] is the
     log-likelihood drop on the old model's own certified outputs. **[D]** (Gibbs' inequality.)
  3. Budgeted success of an i.i.d. sampler: p′_B ≥ min(1, ρ)·p_B for every budget. **[K]**
     (`budget_success_retention`)
  4. **Bound on C14.4's estimand.** Tasks x_i i.i.d. from 𝒬_old, one stored first success a_i per task,
     X_i = min(w(a_i), 1) ∈ [0, 1]. Then ρ_ret(B) ≤ 1 − E[X] for every B, hence with probability ≥ 1 − α,
     ρ_ret(B) ≤ 1 − X̄ + √(ln(1/α)/(2n)) for all B at once. **[D]** (Step: E[X | x] ≤ min(ρ_x, 1) by Jensen;
     then item 3.) Zero verifier calls; two forward passes per stored output.
  5. **P13.5 under sampling.** In P13.5's own example the mean one-draw success goes 0.60 → 0.72 and the geometric
     mean 0.60 → 0.667 while greedy accuracy halves (`r1_numeric.json` `P13_5_under_sampling`). Under the sampling
     model of T12.3(a), on-policy replay drift bounds *log* effort per task (item 2). It does not bound mean effort:
     (0.5, 0.5) → (0.999, 0.26) lowers mean CE from 0.693 to 0.674 and raises mean E N from 2 to 2.42
     (`r1_numeric.json` `CE_down_mean_effort_up`). Item 4 handles the mean.
- **Extends.** C11.8's unverified (Cov), P13.5, D12.6-C2, C14.4. Closes G5 and part of G6.
- **Novelty (as reported).** Known in substance: importance sampling and the reward-weighted-regression bound. As a
  forgetting certificate or consolidation gate from stored successes: not found after 4 queries. A 2025 paper warns
  that logs-only importance sampling can fail despite a healthy effective sample size; that caveat applies.
- **Assumptions [A].** Stored outputs must be distributed as q(·|V): true for the first success of an i.i.d. sampler,
  false with deduplication, enumeration, or a sampler whose truncation set depends on the adapter. Costs must not
  depend on the adapter.
- **Laptop test.** The benchmarks know V exhaustively, so Q and Q′ are exact per task. Check the identity, the
  coverage of the bound over resamplings, and the sample size against D12.6's gate.
- **Sample size.** 3,506 stored outputs at the paper's width 0.025 and α/4, against 14,023 verifier runs
  (`r1_numeric.json` `sample_sizes`).
- **Odds [J].** Holds as stated: ~90 %. Counts as new: ~20 %. Useful to the program: high, because in the R0 economy
  solver calls are the scarce unit.

### C3. Effort-certified merging and rank selection
- **Statement [D].** For a readout adapter Δ and its best rank-r truncation: osc((Δ − [Δ]_r)a) ≤ √2·σ_{r+1}·‖a‖₂, so
  truncation changes every event's probability, and the excess effort, by at most the factor e^{√2 σ_{r+1}‖a‖}. The
  smallest r with √2·σ_{r+1}·R ≤ ε is an *effort-stable rank* for inputs of norm ≤ R.
- **Extends.** T11.6 (output norm → sampled mass and effort) and D12.6-C1. Closes G4 for the readout layer.
- **Novelty.** Not checked separately; it is T11.6 composed with C1's certificate. Small.
- **Test.** Truncate trained head adapters; compare the measured effort change with the bound.
- **Odds / significance [J].** Correct: ~95 %. A useful corollary, not a headline.

### C4. One adapter for many instances (capacity)
- **Statement [D].** Activations a₁…a_k, prescribed logit shifts d₁…d_k modulo constants.
  1. Some linear adapter realises all of them iff every linear relation Σc_i a_i = 0 gives Σc_i d_i ≡ 0.
  2. The minimal rank is then dim span{d_i}, at most min(k, |vocabulary| − 1), and independent of k otherwise.
  3. If the a_i are linearly independent (k ≤ n) every assignment is realisable. So a rank-r adapter serves any number
     k ≤ n of instances whose required shifts span ≤ r directions, and at most r instances with independent shifts.
  4. With retention certificates among the instances, the gain on instance i is at most its gauge with respect to
     the others (C1).
- **Extends.** T11.2 (a converse: what rank r is enough for). Closes G7 for the readout layer.
- **Novelty (as reported).** Partially known: a 2026 paper gives the dimension count n > r(d + k − r) for unreachable
  labelings; exact-representation rank thresholds exist (ICLR 2024). Items 1–3 are elementary linear algebra.
- **Meaning for R0.** The amortised ladder is not limited by rank at the readout. It is limited by how many
  *different directions* the instances need and by linear dependence among their activations (item 4).
- **Test.** Fit per-instance optimal shifts on benchmark tasks, take the singular values of the shift matrix, and
  compare the loss of rank-r amortised adapters with the Eckart–Young prediction.
- **Odds / significance [J].** Correct: ~95 %. New: low. Useful as a design rule.

### C5. Routing, quantified
- **Statement [D].** With protected certificates as in C1, any single linear adapter gains at most γ(a) on a target.
  A bank whose router gives the protected inputs zero weight has no such limit. So routing can beat a single adapter
  of any rank by a factor e^{c − γ(a)} in excess effort for any c, and it cannot help when a ∉ span{u_j} (then one
  null-space adapter already attains everything).
- **Extends.** P11.4(ii) from "not linear" to an effort separation with a criterion. Closes G3 at the readout.
- **Novelty (as reported).** No LoRA separation theorem found; one paper notes mixture-of-LoRA equals one LoRA with
  block gating, which is T11.3. The statement is a corollary of C1.
- **Lab evidence.** Phase 3 found a routed bank worse than a uniform mixture (`archive/frontier_v1.md` B2: Y_iv 0 vs
  30). C5 says to route only where γ is small and the router separates; nothing in phase 3 checked either.
- **Odds / significance [J].** Correct: ~95 %. Independent value: low.

### C6. Rank-dependent generalisation bound for effort — not recommended
- **Statement tried [D].** With the smoothing of C14.3, an Occam bound gives E ln rank ≤ train loss +
  ℓ̄·√((b·ln 2 + ln(1/δ))/(2n)) for an adapter described in b bits.
- **Why not.** (i) Prior art: non-vacuous compression bounds for LLMs with LoRA (2024), and a 2026 paper with
  PAC-Bayes bounds for RL with verifiable rewards and tiny LoRA (as reported, opened). (ii) Vacuous here: a rank-8
  adapter on two matrices per layer of Qwen3-0.6B has 917,504 parameters; at one bit each and n = 3,056 tasks the
  square-root term is 10.2. A term of 0.1 at that n needs b ≤ 84 bits (`r1_numeric.json` `C6_occam`).
- **Odds [J].** A non-vacuous bound for the lab's LoRA on phase-1 data: < 5 %.

### Feasibility of C14.3 and C14.4 at the paper's own power (direction (d))
- Required: 14,023 i.i.d. tasks per law (18,459 if all four conjectures are asserted together).
- Available and untouched: phase-2 fresh sets R2 2–3, about 1,450 tasks in about 120 clusters
  (`SESSION_REPORT.md` §2b: 726 tasks and 59 clusters per set; "R2 sets 0–1 used (2 left); T2 … none left"). Phase-1
  fresh sets are burned. Sealed sets are the human's.
- Tasks inside a cluster are not independent, so the honest n is the cluster count: short by a factor of about 100.
- **Verdict.** Not testable at stated power on existing data. With C2, C14.4's *retention* clause needs 3,506 stored
  successes and no verifier runs, which the benchmarks can supply at task level. At cluster level it would also
  need a variance-adaptive bound and more clusters than the fresh sets hold. The plasticity clause still needs
  new families generated for the purpose.

## 3. The recommended candidate, derived

### 3.1 Setting and notation
- Finite index set I (vocabulary or option set), |I| ≥ 2. Base law p = softmax(z) at a state with activation a ∈ ℝⁿ.
- Adapter response M: ℝⁿ → ℝ^I linear (M = ΔW, any rank). New law p′ = softmax(z + Δ), Δ = M·a. In terms of p:
  p′_i = p_i·e^{Δ_i} / Σ_j p_j·e^{Δ_j}. (`tilt` in the Lean file.)
- osc(Δ) = max_i Δ_i − min_i Δ_i. It is a seminorm, zero exactly on constant shifts, which change nothing.
- Verifier-gated sampling: N ∼ Geom(Q), Q = p(V) (T12.3(a)). E N − 1 = (1 − Q)/Q.

### 3.2 Lemma A — oscillation certificate and odds–effort law
**A1 [K] `tilt_mass_floor`.** osc(Δ) ≤ ω ⇒ e^{−ω}·p(E) ≤ p′(E) ≤ e^{ω}·p(E) for every E ⊆ I.
*Proof.* Z := Σ_j p_j e^{Δ_j} ∈ [e^{min Δ}, e^{max Δ}] because Σp = 1; Σ_{i∈E} p_i e^{Δ_i} ∈ [e^{min Δ}p(E), e^{max Δ}p(E)];
divide.

**A2 [K] `tilt_odds_le_osc`.** p′(F)·p(E) ≤ e^{ω}·p(F)·p′(E) for all E, F. With F = V and E = Vᶜ: the odds of the
certified set grow by at most e^{ω}; with the roles swapped they fall by at most e^{ω}. Hence
e^{−ω}(E N − 1) ≤ E N′ − 1 ≤ e^{ω}(E N − 1).

**A3 [K] `effort_odds_exact`.** If Δ = c on V and 0 off V, then (1 − Q′)/Q′ = e^{−c}·(1 − Q)/Q.

**Sharpness [D].** For a given Δ with osc(Δ) = ω, take E = {argmin Δ} and let p concentrate on argmax Δ:
p′(E)/p(E) → e^{−ω}. So a floor that must hold for every base law and every event is *equivalent* to osc(Δ) ≤ ω.
A3 shows the odds bound is attained. Numerically, 20,000 random cases gave no violation and a largest ratio
|Δ log-odds|/osc of 1.000 (`r1_numeric.json` `A_osc`).

**Relation to the paper.** T11.9 certifies the greedy token from ‖Δ‖_∞; A1 certifies the whole next-token law from
osc(Δ) ≤ 2‖Δ‖_∞. R0's lemma L6 (factor e^{±2δ}) is the weaker ‖·‖_∞ form of A1.

### 3.3 Theorem B — the frontier
Protected activations u₁…u_m ∈ ℝⁿ, tolerances ε_j ≥ 0. Feasible adapters:
𝓕 = {M : osc(M·u_j) ≤ ε_j for all j}. By A1 this is exactly "every event at every protected input keeps its
probability up to e^{±ε_j}, whatever the base law". Define the gauge

γ(a) = min { Σ_j ε_j|λ_j| : Σ_j λ_j u_j = a },   γ(a) = +∞ if a ∉ span{u_j}.

**B1 (upper half) [K] `osc_target_le`, `frontier_upper`.** For every M ∈ 𝓕, of any rank, and every representation
a = Σλ_j u_j: osc(M·a) ≤ Σ|λ_j|ε_j. Hence osc(M·a) ≤ γ(a), and by A2 the odds between any two events at the
target move by at most e^{γ(a)}.
*Proof.* M·a = Σλ_j M·u_j and osc is a seminorm.

**B2 (attainment) [K] `rankOne_feasible`, `rankOne_effort`.** Let φ be a linear functional with |φ(u_j)| ≤ ε_j and let
1_V be the indicator of V. The rank-one response M(x) = φ(x)·1_V lies in 𝓕, and at the target it multiplies the
excess effort by exactly e^{−φ(a)}.

**Strong duality [S].** max{φ(a) : |φ(u_j)| ≤ ε_j ∀j} = γ(a). This is finite-dimensional LP duality: the primal is
feasible (φ = 0), so it is unbounded exactly when the dual is infeasible (a ∉ span), and otherwise both optima are
attained and equal. Not formalised.

**Theorem B.** Let V be a nonempty proper subset of I with 0 < Q < 1. The supremum over all M ∈ 𝓕 of the log-odds
gain of V at the target equals γ(a). When γ(a) is finite it is attained by a rank-one adapter, and then
min over 𝓕 of (E N′ − 1)/(E N − 1) = e^{−γ(a)}. When γ(a) = +∞ the gain is unbounded.

Numerical check (`r1_numeric.json` `B_duality`): on 300 random instances the two LPs agree to 7·10⁻¹⁵; 12,000 random
feasible full-rank adapters never exceed the gauge; the rank-one adapter attains it and gives
ln(excess-effort ratio) = −γ to 4·10⁻¹⁴.

### 3.4 Corollaries [D]
1. **T11.7 is the face ε = 0.** Then γ(a) = 0 on span{u_j} and +∞ off it: zero plasticity inside, unlimited outside
   (`B_eps0`). With a norm budget ‖φ‖₂ ≤ ρ the unlimited case becomes ρ·dist(a, span U). That is the quantity missing
   from T11.7(iv), which only asserts existence.
2. **Norm-budgeted frontier.** max{φ(a) : |φ(u_j)| ≤ ε_j, ‖φ‖₂ ≤ ρ} = min_λ {Σε_j|λ_j| + ρ·‖a − Uλ‖₂}.
   Weak duality: φ(a) = φ(a − Uλ) + Σλ_jφ(u_j). Strong duality: Slater's condition holds at φ = 0 when all ε_j > 0
   [S]. Numerical status: see §3.6.
3. **More protected inputs than dimensions.** If the u_j span ℝⁿ, T11.7 forces zero plasticity (its `zero_plasticity`).
   The certificate with ε > 0 keeps ε·γ(a) > 0 for a ≠ 0. This is the regime every real deployment is in: phase-1
   search fold A alone has more prompts than the 1,024 hidden dimensions.
4. **Interference law.** If a is a signed convex combination of the u_j/ε_j, then γ(a) ≤ 1: the target can gain at
   most one unit of what the protected inputs may lose. Retention is cheap only for targets far outside that hull.
5. **Lower bounds without solving the LP.** For any direction φ: γ(a) ≥ φ(a)/max_j(|φ(u_j)|/ε_j).
6. **Rank.** One target and one event need rank 1. For several targets, a sum of one rank-one term per distinct
   event is always feasible after rescaling, and each target still obeys its own bound γ(a_i); they cannot in general
   all attain it at once. The joint problem is a convex program when the certified sets are single tokens (ln p′ is
   then concave in M); otherwise it is not.
7. **C14.4 on a protected set, without statistics.** For single-step tasks, osc ≤ ε gives Q′ ≥ e^{−ε}Q, and with
   `budget_success_retention` p′_B ≥ e^{−ε}p_B, so the loss of budgeted success is at most 1 − e^{−ε} ≤ ε per task.
8. **Multi-step runs.** Along a run the factors multiply: e^{±Σ_t ω_t}. Under sampling the reachable prefixes cannot
   be enumerated, which is the paper's own (Cov) problem. C2 is the statistical substitute.

### 3.5 Attempts to break it, and the scope that survives
- *Constant shifts, biases, masked vocabularies:* harmless; osc ignores constants and I can be any fixed subset.
- *Temperature T:* osc scales by 1/T; statements unchanged.
- **Top-p and top-k sampling: the certificate fails.** A small shift can move a token across the truncation boundary,
  taking its probability to 0. Phase 4 sampled with temperature 0.9 then top-p 0.95 (`SESSION_REPORT_PHASE4.md` §3).
  Scope: pure temperature sampling, or truncation sets that do not depend on the adapter.
- *Targets outside the span:* the gain is unbounded without a norm budget; corollary 2 is the honest form.
- *Deep adapters:* the certificate itself is architecture-free, because osc of the logit difference at each
  protected prefix is measurable by two forward passes. The *optimality* statement is for adapters whose response is
  linear in the activation of the adapted layer and feeds the logits linearly: the unembedding, or the phase-1
  option head. An adapter in an earlier layer can change the features and beat this frontier. The theorem does not
  bound it. For an inner layer the same proof bounds the layer-output perturbation in any seminorm.
- *Weaker protection:* if only the certified set's mass must be kept (not every event), more plasticity is
  possible; that constraint is not convex and its frontier is open.
- *Floating point:* the certificate is computed from the logits actually produced, so rounding is included.

### 3.6 Numerical and exploratory evidence
- Random-instance tests: `research/r1_numeric.json` (sections A, B, CD above).
- Norm-budgeted formula (`Bprime_budget`): 56 of 60 random instances agree to 10⁻⁵ (median relative gap 4·10⁻⁸). In
  the other 4 the SLSQP solve of one side did not converge. Weak duality was never violated (largest
  (primal − dual)/dual = 1.1·10⁻⁶), and the ε = 0 case equals ρ·dist(a, span U) to 10⁻¹⁵. The formula stays [D]
  until those 4 instances are settled with an exact conic solver.
- Gaussian illustration (`Bpp_gauge_gaussian_median`, ε = 1, not evidence about real models): with n = 64, the median
  gauge is 82.9 at m = 64, 7.0 at m = 128, 3.7 at m = 1,024. Plasticity falls fast once the protected set exceeds the
  dimension, then only slowly.
- Real activations, exploratory (`research/r1_gauge_real.json`; Qwen3-0.6B final hidden states, phase-1 repair
  prompts of search fold A as the protected set, 8 targets per group):
  - **The gauge regime was not reached.** On CPU the forward passes took 1,076 s for 24 targets and 136 protected
    prompts, well over the 7 minutes I had planned, so m = 136 < n = 1,024. The LP values stored in the file are
    set by the box bound, not by the protected set, and must not be read as γ. The measurement of γ itself needs
    m > 1,024 and is step V0 (§4).
  - **What it does show, in the T11.7 regime (corollary 1).** Median share of a target activation lying outside
    the span of m protected activations:

    | m | same family, new cluster | transfer family WORD8 | FDE prompts |
    |---|---|---|---|
    | 16 | 0.070 | 0.123 | 0.426 |
    | 64 | 0.037 | 0.081 | 0.356 |
    | 136 | 0.023 | 0.060 | 0.296 |

    So an exact null-space adapter that protects 136 repair prompts keeps 2.3 % of its per-unit-norm plasticity on a
    new repair task of the same family and 30 % on the unrelated FDE task. The share falls as m grows and is zero
    once the protected set spans the space, where only the ε > 0 certificate leaves any plasticity.
  - Median largest cosine to a protected activation: 0.998, 0.991, 0.901. The protected activations are nearly
    rank one in energy (participation ratio 1.03), so centring will matter in V0.
  - This agrees in direction with phase 1, where protecting repair prompts cost little FDE accuracy (0.589 against
    0.602 with 2 protected prompts; `SESSION_REPORT.md` §2). That experiment adapted inner layers, so it is not a
    test of Theorem B.

### 3.7 Lean file
`proofs/phase7/RetentionDuality.lean`, namespace `MDLab.Retention`.

| theorem | content |
|---|---|
| `tilt_mass_floor` | A1 |
| `tilt_odds_le`, `tilt_odds_le_osc` | A2 |
| `effort_odds_exact` | A3 |
| `osc_target_le` | B1, weak duality for any linear response |
| `frontier_upper` | B1 + A2: odds at the target move by at most exp(Σ\|λ_k\|ε_k) |
| `rankOne_feasible`, `rankOne_effort` | B2 |
| `budget_success_retention` | ρ(1 − (1 − Q)ⁿ) ≤ 1 − (1 − ρQ)ⁿ |
| `mass_eq_sum_ratio` | C2 item 1 |

Not formalised: strong LP duality, the sharpness example, corollaries 1–8, C2 items 2 and 4.

## 4. Validation plan (pre-registrable)

All on the phase-1/2 option-scoring benchmark with Qwen3-0.6B, where the readout model is exact. Head adapters act on
the 22 letter rows. Each step names what supports and what refutes.

- **V0 — measure the gauge (1 minute on an uncapped GPU).** `research/r1_gauge_real.py` at m up to 2,048 protected
  prompts. No hypothesis; it sets the thresholds of V2. Done once on CPU, exploratory (§3.6).
- **V1 — the theorem on the real model (deterministic).** For 200 hash-chosen targets and a protected set of m
  prompts with ε = 0.05: solve the LP, install the rank-one head adapter, and check by forward passes that
  (i) every letter's probability at every protected prompt stays within e^{±0.05};
  (ii) the target's excess effort changes by e^{−0.05γ} to 4 significant digits;
  (iii) head adapters of rank 1, 8, 32 trained by gradient descent with an oscillation penalty and then shrunk to
  feasibility never exceed 0.05·γ.
  *Supports:* all three hold. *Refutes:* any violation beyond floating-point tolerance (an error in the theorem's
  scope or in the code; either must be found).
- **V2 — the empirical claim.** Prediction to be fixed after V0 on the search split and confirmed on untouched
  families: certified retention is cheap for new families and expensive for the same family. Pre-registered form:
  median 0.05·γ ≥ τ_far nats for transfer-family and FDE targets, and ≤ τ_near for same-family targets, with
  τ_far > τ_near fixed before the confirmation data are touched. *Refutes:* the ordering fails, or both medians lie
  on the same side of the thresholds.
- **V3 — matched controls at equal certificate.** One head adapter for a set of new tasks, protected set as in V1.
  Arms: oscillation-certified (convex solve where |V| = 1); null-space adapter (T11.7); plain adapter shrunk to the
  same certified floor; ℓ_ret-anchored adapter (D12.8) shrunk to the same floor; frozen base. Statistic: held-out MLR
  on the new tasks (paper T12.3 metric) at equal worst-case certified floor, cluster-paired bootstrap as in phase 1.
  *Predictions:* the null-space arm has exactly zero gain once m exceeds the activation rank; the certified arm is
  at least as good as every other arm at equal certificate. *Refutes:* a control beats the convex-optimal certified
  adapter at equal certificate (impossible if the solve is exact, so it would expose a defect), or the certified
  arm's gain is below 0.05 nats at ε = 0.05, which would make the frontier useless in practice.
- **V4 — C2's bound.** On tasks with exhaustively known V: coverage of the 1 − X̄ + radius bound over 1,000
  resamplings (must be ≥ 1 − α), its slack against the exact ρ_ret, and the verifier calls saved against D12.6-C2.
- **V5 — deep LoRA (exploratory, no theorem).** Does a standard LoRA trained with an oscillation penalty on protected
  prefixes exceed the readout frontier, and by how much? This measures what the theorem leaves open.

**How it feeds back into LoRA-made discovery.**
- The test-time ladder of R0 updates one adapter across many instances. Certificates osc ≤ ε on the other instances'
  prompts give a deterministic floor e^{−ε} on their proposal masses, where R0 had only the frozen-base mixture (L4,
  a 1.33× cost). C4 says rank is not the constraint; C1 says which instances conflict.
- R0's scarce unit is the solver call. C2 gates each consolidation round with zero solver calls.
- C5 says when a routed bank is worth building: only when measured gauges are small.

**Odds against the covering-design plan [J].**
- Covering designs (R0): Q1 15–25 %, an L2-credited discovery given Q1 20–30 %; both: 3–8 %.
- C1 + C2 established as stated (machine-checked core, V1 and V4 passing): 60–75 %. They are a different kind of
  result: a theorem and a certified procedure, not a discovery made by the LoRA.

## 5. Literature check, as reported by the one subagent
27 searches, 20 pages opened. "Opened" means it read the abstract or HTML; "snippet" a search summary only. I did not
verify these myself; identifiers are as it gave them.

| statement | verdict | closest sources as reported |
|---|---|---|
| A (oscillation certificate) | partially known | exponential-mechanism view of softmax sampling over clipped logits (arXiv 2407.12108, 2507.02974, snippets); event-ratio bounds from max-KL (2302.10870, snippet); a 2026 paper with an argmax-margin retention lemma that says it does not certify the predictive distribution (2609.04489, opened). Effort and pass@k phrasing: not found |
| B (duality, gauge, rank one) | known in substance as mathematics; not found for adapters | optimal recovery: Micchelli–Rivlin 1977; Ettehad–Foucart (snippet, formula unverified). Adapters: LoRA-Null (2503.02659, opened), AdNS (2207.12061, snippet), primal–dual continual learning (2310.00154, snippet), editing papers in ℓ₂/Frobenius |
| C2 (stored successes) | known in substance; framing not found | importance sampling; reward-weighted regression bound; IS for tail risks of LM outputs (2604.22167, snippet); caveat on logs-only IS (2512.11150, snippet) |
| C4 (capacity) | partially known | dimension count for unreachable labelings (2602.00084, opened); NTK-regime rank bound (2402.11867, snippet); exact-representation thresholds (2310.17513) |
| C5 (routing) | not found for LoRA | mixture-of-experts continual-learning theory (2406.16437, opened); MoE-LoRA as one LoRA with block gating (2501.15103, snippet) |
| C6 (generalisation) | partially known | compression bounds for LLMs with LoRA (2024); PAC-Bayes for RL with verifiable rewards and tiny LoRA (2607.14506, opened) |

A referee should be expected to call Theorem B a corollary of optimal-recovery duality. The defensible claims are
the adapter-level statements and their machine-checked form, not the underlying inequality.
