# PHASE 7 — mathematics session R2: the frontier when only the certified set is protected

2026-11-09, about one hour of derivation, done while the validation runs occupied the GPU (the user asked for it
"after validation"; it uses no validation result and decides no verdict). CPU only, random instances only.

Labels: **[K]** machine-checked in Lean, **[D]** derived here, **[S]** standard result cited, **[J]** judgement.
This is the agent's mathematics about adapters. It is not a LoRA-made discovery. No literature check was run for this
session, so nothing here is called new; C2–C3 are the standard variational form of log-sum-exp and the standard
convex–concave (majorise–minimise) argument, and C5 is linear-programming duality.

Files: `proofs/phase7/CertifiedSet.lean` (compiled, exit 0, no `sorry`, axioms propext / Classical.choice /
Quot.sound, sha256 `BEA44BA8…6E45C`, log `research/r2_lean_certset.log`); `research/r2_certset_numeric.py` and
`.json` (every number below).

## 0. Result in one paragraph

Theorem B of R1 protects *every event* at every protected prompt, which is a bounded, symmetric constraint
(|φ·u_j| ≤ ε) and gives the gauge γ(a). If only the *certified mass* has to be kept, the constraint changes in kind:
it is **one-sided** and **unbounded**. Each protected prompt limits an adapter in at most one direction, the
direction that hurts its own certified answers, and prompts whose certified set is uncorrelated with the letters
being moved do not constrain it at all. The exact frontier is then a one-sided gauge (an LP) for adapters that move
a fixed set of letters, and for two-option tasks that is the exact frontier over all linear adapters of any rank.
It is infinite exactly when a Farkas-type condition holds. In general the feasible set is a union of convex sets,
indexed by one distribution over certified answers per prompt, and an alternating procedure climbs it with every
iterate certified and the target gain never decreasing; its first step already reaches R1's optimum εγ(a).

## 1. Setting

- Index set I, base law p_j at protected prompt j, certified set V_j with 0 < p_j(V_j) < 1, activation u_j ∈ ℝⁿ.
  A head adapter M (linear, any rank) shifts the logits by Δ_j = M·u_j.
- LSE_S(Δ) = ln Σ_{i∈S} p_i e^{Δ_i}. The change in the log-odds of V is
  L(Δ) = [LSE_V(Δ) − LSE_{Vᶜ}(Δ)] − [ln p(V) − ln p(Vᶜ)].
- **Certified-set retention at tolerance ε:** L_j(M·u_j) ≥ −ε for every j. By A3 of R1 this says exactly that the
  expected number of failed draws before the first certified one grows by at most the factor e^{ε}. It implies
  Q′_j ≥ e^{−ε}Q_j.
- Every-event retention (R1): osc(M·u_j) ≤ ε. It implies certified-set retention (R1, A2), so the certified-set
  frontier is at least εγ(a).

## 2. Statements

**C1 — a free cone [K] `tilt_mass_ge_of_sep`.** If every shift on V is at least θ and every shift off V is at most θ,
the mass of V does not fall. So the feasible set contains, at every prompt, the convex cone
{Δ : min_V Δ ≥ max_{Vᶜ} Δ}, for every ε ≥ 0, and is unbounded. Under every-event protection it is a ball of the
oscillation seminorm.

**C2 — the feasible set is a union of convex sets [D].** By the Gibbs variational formula [S],
LSE_V(Δ) = max over distributions π on V of Σ_v π_v(ln p_v + Δ_v) + H(π), attained at the adapted conditional law
π = p′(·|V). Hence
{Δ : L(Δ) ≥ −ε} = ⋃_π F^π,  F^π = {Δ : LSE_{Vᶜ}(Δ) − Σ_v π_v Δ_v ≤ c(π) + ε},
and each F^π is convex (a log-sum-exp minus a linear function). If |V| = 1 the set itself is convex. For
π⁰ = p(·|V) the constraint reads [LSE_{Vᶜ}(Δ) − ln p(Vᶜ)] − E_{π⁰}[Δ] ≤ ε: the log-growth of the uncertified mass
minus the mean shift of the certified answers. The non-convexity is therefore a choice of *which* certified answers
carry the retained mass, one distribution per protected prompt.

**C3 — an ascent procedure with a guarantee [D].** Target activation a with certified set V_a; maximise L_a(M·a).
Given M_k, let π_j be the adapted conditional law on V_j under M_k, for every protected prompt and for the target,
and let M_{k+1} maximise the concave surrogate Σ_v π_{a,v}(M·a)_v − LSE_{V_aᶜ}(M·a) subject to M·u_j ∈ F_j^{π_j}
(a convex program; add a norm ball if the supremum is not attained). Then:
1. M_k is feasible for step k (the variational bound is tight at π_j), and every point feasible for step k is
   feasible for the true constraints. So **every iterate is certified**.
2. The true target gain never decreases: true(M_{k+1}) ≥ surrogate(M_{k+1}) ≥ surrogate(M_k) = true(M_k).
3. Started at M = 0, step 1 already has gain ≥ εγ(a). *Proof.* osc(Δ) ≤ ε gives LSE_{Vᶜ}(Δ) − ln p(Vᶜ) ≤ max Δ and
   E_{π⁰}[Δ] ≥ min Δ, so R1's feasible set lies inside F^{π⁰}; and at R1's optimum Δ = c·1_{V_a} the surrogate
   equals the true gain c.
Convergence is to a stationary point only; the problem is not convex.

**C4 — one-sided constraints for adapters that move a fixed set of letters [K core, D].** Take M(x) = φ(x)·1_W.
At a prompt with a = p(V∩W), b = p(V∖W), c = p(W∖V), e = p(the rest) and r = e^{t}, t = φ(u):
- [K] `certset_cross_indicator`: S′_V·p(Vᶜ) − p(V)·S′_{Vᶜ} = (e^{t} − 1)(a·e − b·c), and
  κ := a·e − b·c = p(V∩W) − p(V)p(W), the covariance of the indicators of V and W under p.
- [K] `odds_ge_of_cross`: the odds of V move monotonically in t, upward iff κ > 0.
- [D] So the set of allowed t is the whole line (κ = 0, or the limiting odds never fall below e^{−ε}), or a
  half-line: t ≥ −β if κ > 0 and t ≤ β if κ < 0. For κ > 0,
  e^{−β} = [e^{−ε}e(a+b) − b(c+e)] / [a(c+e) − e^{−ε}c(a+b)], and β = ∞ when the numerator is ≤ 0; the case κ < 0 is
  the mirror image. Always β ≥ ε. **The constraint is never two-sided.**

**C5 — the one-sided gauge [D, S].** Write the active constraints as s_j φ(u_j) ≤ β_j with s_j = ∓1. Then
sup{φ(a) : s_j φ(u_j) ≤ β_j} = min{Σ β_j μ_j : μ ≥ 0, Σ μ_j s_j u_j = a} =: γ⁺(a) (LP duality [S]),
and γ⁺(a) = +∞ iff a is not in the convex cone of the vectors s_j u_j (Farkas [S]), i.e. iff some direction φ helps
the target without pushing any protected prompt the wrong way. With W = V_a the target's excess effort shrinks by
exactly e^{−γ⁺(a)}. Since β_j ≥ ε and half of each constraint is gone, γ⁺(a) ≥ εγ(a).

**C6 — two options: the exact frontier over all adapters [D].** If |I| = 2, every linear adapter is, modulo
constant shifts, of the form φ(x)·1_{v}. So γ⁺(a) is the exact frontier over all linear adapters of any rank, and a
rank-one adapter attains it.

**C7 — single certified answers [D].** If |V_j| = 1 for all j and for the target, the whole problem is a convex
program with a strictly feasible point (M = 0, because ε > 0), so strong duality holds [S]. No closed form is claimed.

**Not obtained.** A matching upper bound for general adapters with |I| > 2 and |V_j| > 1. The frontier there lies
between the value reached by C3 and +∞ unless a Farkas certificate of conflict exists; I have no formula.

## 3. Numerical checks on random instances (`research/r2_certset_numeric.json`)

| check | result |
|---|---|
| N1, C1 | 20,000 cases, 0 violations |
| N2, C4 | 20,000 cases: 0 two-sided, 8,142 lower-only, 9,576 upper-only, 2,282 unconstrained; monotone in every case; end-point formula exact to 3·10⁻¹⁵; the allowed set always contains [−ε, ε] |
| N3, C5 | 300 two-option instances: primal = dual to 9·10⁻¹⁴; 53 unbounded; rank-one adapter attains to 10⁻¹⁵ |
| N4, C6 | 3,085 random feasible adapters of full rank never exceed γ⁺ |
| C5 against R1 | γ⁺/(εγ): median 1.52, minimum 1.00 (on the 247 bounded instances) |
| N5, C3 | 60 instances (5 options, 12 protected prompts, norm ball): 0 feasibility violations, 0 decreases, first step never below εγ; final gain / εγ: median 2.86, range 1.79–5.47 (58 instances) |

Caveat on N5: in 27 of 60 instances the SLSQP solver ended some step without declaring success; the procedure
then keeps the last accepted, certified iterate. The guarantees of C3 are about exact solves; the table reports what
the solver actually returned.

## 3b. Exploratory illustration on real activations (dev setting only; not evidence, decides no verdict)

Dev setting of the validation: θ₀ trained on REL3, FUN4, ENDO24; 1,536 protected prompts; new family GRAPH5; head
adapters; ε = 0.05; seed 0. Files: `research/r2_certset_dev.json`, `research/v7_dev_certset_select.json`.

- **One-sided gauge (C5).** For 12 new-family targets, with W = the target's certified letters: the LP is
  **unbounded for 12 of 12**. Per target, 54–350 protected prompts constrain from below, 1,164–1,433 from above and
  11–74 not at all; the median end point β is 0.85, seventeen times ε. So for these targets the Farkas condition
  holds: some direction helps the target without moving any protected prompt's certified odds the wrong way.
  Under every-event protection the same targets have a finite frontier, εγ between 4.2 and 8.9 nats.
- **Adapters at the two floors** (gain on GRAPH5 fold B, nats of MLR; PLAIN unshrunk gains 0.81):

  | head adapter | every-event floor | certified-set floor |
  |---|---|---|
  | PLAIN | 0.002 | 0.003 |
  | KL anchor | 0.003 | 0.010 |
  | OSC (registered) | 0.015 | 0.030 |
  | NULL (tol 10⁻³) | 0.064 | 0.123 |
  | OSC-W | 0.152 | 0.210 |
  | plain objective in whitened coordinates (no retention term) | 0.038 | 0.071 |
  | CERT: certified-set penalty, raw coordinates (λ = 1) | — | 0.393 |
  | **CERT-W: certified-set penalty, whitened coordinates (λ = 0.01)** | — | **0.988** |

  CERT-W is certified at full scale (worst protected prompt: −0.040 against a tolerance of −0.05) and reaches the
  gain of the unconstrained whitened adapter (0.988), whose worst protected prompt loses 1.34 nats of certified
  log-odds. On this dev split, protecting the certified set cost nothing in new-task gain, while protecting every
  event cost 85 % of it.
- **What is not shown.** One seed, one family, the split used for selection. Retention on *unprotected* old tasks
  is not measured here; the confirmation analysis V6 (pre-registration, amendment A7) measures it.

## 4. What it means for the program [J]

- **"Without forgetting" has two readings and they cost differently.** Keeping every event (R1) is what a deployment
  needs if the old outputs matter as a distribution. Keeping only the certified mass is what T12.3's effort needs,
  and it is much cheaper: on random instances 1.5× (two options) to 2.9× (five options) the log-odds gain at the
  same tolerance, and unbounded when the Farkas condition holds.
- **Which prompts interfere.** A protected prompt restrains a target only if the target's certified letters are
  correlated with its own certified set under its own law, and then only in one direction. A positive correlation
  (the same answers are right in both) removes the upper limit altogether.
- **A training signal the paper does not have.** D12.8's ℓ_ret anchors the whole distribution (KL). C2 gives the
  convex penalty for the weaker, effort-relevant constraint, and C3 says how to tighten it during training:
  re-anchor on the adapted model's own conditional law over certified answers.
- **Scope.** Head adapters, pure sampling, single-step tasks, certified sets known at the protected prompts (true
  for the lab's benchmarks, where V is exhaustive). Inner-layer adapters are not covered by C4–C6; C1–C3 are
  statements about logit shifts and hold for any architecture, but C3's convex step is then no longer convex in the
  weights.

## 4b. Likely prior art, from memory only [J] — not checked, no source opened in this session

No literature subagent was used for R2 (R1 used the one the charter allows). Before any of this is described as new,
these neighbours need to be read:
- **Regression-free or backward-compatible model updates** ("negative flips", positive-congruent training, focal
  distillation, around 2021): they penalise an update only where the old model was right. That is the same idea as
  protecting the certified set rather than the whole distribution. I do not recall an odds-form certificate, the
  one-sidedness statement C4 or the Farkas criterion C5 there, but I have not looked.
- **Projection and preconditioning by old-task activations** (orthogonal weight modification, gradient projection
  memory, null-space continual learning, 2019–2021; natural-gradient and Fisher-based variants): the whitening used
  in OSC-W and CERT-W is a soft form of these. The NULL arm is the hard form and is the paper's own T11.7.
- **Convex–concave procedure / majorise–minimise** and the Gibbs variational formula: textbook; C2–C3 apply them.
- **Differential privacy and the exponential mechanism**: the source of R1's inequality A1 (R1, §5).
What may be specific here is the combination: an exact per-prompt certificate in odds form tied to T12.3's effort,
the one-sided LP frontier, and the measured gap between the two floors. That is a judgement, not a finding.

## 5. Tests this suggests (not run; they would need their own pre-registration)

1. On the phase-1 benchmark, shrink every arm of V3/V5 to the *certified-set* floor instead of the every-event
   floor, and add an arm trained with the penalty of C2. Prediction from C4–C5: all arms keep more gain, and the
   order of the arms may change.
2. Measure κ_j between target and protected certified sets, and check that the measured interference follows its
   sign.
