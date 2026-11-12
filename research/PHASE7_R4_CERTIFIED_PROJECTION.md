# PHASE 7 — session R4: per-prompt certified projection (the mathematics behind analysis V7)

2026-11-12. Labels: **[K]** machine-checked, **[D]** derived here, **[S]** standard, **[A]** assumption,
**[J]** judgement. This is the agent's mathematics and method work about LoRA retention. It is not a LoRA-made
discovery, and nothing here is called new (§6).

## 0. In one page

- The paper offers three ways to retain old verified behaviour while an adapter learns: exact null-space adapters
  (T11.7), a KL anchor (D12.8, ℓ_ret) and projected updates (§13, T13.1–T13.4).
- Measured in this lab (dev, exploratory): the null-space adapter learns only through layer-0 token types that the
  retention set never uses. Once a family is in the retention set those types are protected too: adding 242 GRAPH5
  prompts to the retention set removed exactly 39 free dimensions, the 39 GRAPH5 token types (791 → 752, §1).
  So T11.7 cannot *refine* a family it has already learned.
- The paper's own P13.5 shows that keeping an aggregate surrogate loss does not keep verified success, and T13.4(v)
  shows that estimating aggregate gradients by sampling is expensive.
- **Proposal tested in V7.** Apply the paper's projected step to one retained function per protected prompt, the
  log-odds Λ_j of its certified set, with exact gradients on an active set, and one-sidedly: only a fall of Λ_j is
  forbidden. Judge the result by a measured certificate on the retention set and on held-out calibration prompts.
- **What is proved.**
  - [K] The drift bound of T13.2 holds for one-sided steps (`drift_one_sided`).
  - [K] If the certified odds at a prompt fall by at most e^{−ε}, one draw succeeds with probability at most
    tanh(ε/4) lower (`success_drop_B1`; tight). [D, numeric] For every budget B the fall is below (e^ε − 1)/e.
  - So a certified floor of ε ≤ 0.127 on a set of prompts implies the retention clause of the paper's C14.4
    (ρ_ret ≤ 0.05) on that set, for every budget, without running the verifier.
- **What is measured, not proved:** that a LoRA trained this way learns the refinement at all, and that the
  certificate transfers to old prompts outside the retention set. Those are V7's hypotheses.

## 1. The three mechanisms of the paper, and what the lab has seen of each

| mechanism | guarantee | what limits it |
|---|---|---|
| T11.7 null-space adapter, A_ℓ·U_ℓ = 0 | exact, on the retention prompts | free row space n − rank U_ℓ. Measured: 0 in layers 3–27; in layer 0 it equals 1,024 minus the token types of the retention set (`research/r3_checks.json`) |
| D12.8 KL anchor ℓ_ret | none per prompt; two-sided | forbids improvement on a family that is being refined; P13.5 |
| §13 projected updates on retention losses L_j | L_j drifts at second order (T13.2) | P13.5: the surrogate is aggregate; T13.4: its gradient is estimated; T13.1(d): degenerate where ∇L_j = 0 |

Three remarks. [D]
1. *Lexical routing is exact on the whole old vocabulary.* A layer-0 adapter that acts only on token types absent
   from the retention set leaves every prompt written in the old vocabulary unchanged, protected or not. In round 1
   the paper's method is therefore the best one can ask for, and V5 is expected to show that.
2. *KL to the frozen model is singular at the anchor.* ϑ ↦ KL(q₀ ‖ q_ϑ) is minimal at ϑ₀, so its gradient vanishes
   there and the projector of T13.1 is the identity: the projection does nothing at the start. This is the
   situation of the paper's example T13.1(d). The log-odds Λ_j of a certified set is not at an extremum at ϑ₀, so
   its gradient is generally non-zero and the projection acts from the first step.
3. *Per-prompt functions have exact gradients.* T13.4 pays for sampling error in the gradient of an aggregate loss
   (9.6·10³ samples per task and step in the paper's example). The gradient of Λ_j is one backward pass with no
   sampling error. The error term ε_jt of T13.3 then comes only from reusing a gradient for a few steps:
   ε_jt ≤ β_j·‖ϑ_t − ϑ_s‖ for a gradient computed at step s.

## 2. Statements

Notation: ϑ = adapter parameters; Λ_j(ϑ) = ln[q_ϑ(V_j)/q_ϑ(V_jᶜ)] at protected prompt j; L_j = Λ_j(ϑ) − Λ_j(ϑ_ref);
floor: L_j ≥ −ε for all j in a set. A step is ϑ_{t+1} = ϑ_t + u_t (u_t already contains the learning rate).

**S1 (one-sided drift) [K: `drift_one_sided`; descent lemma as hypothesis, as in the paper's `drift_exact`].**
If −Λ_j has a β_j-Lipschitz gradient on the path and every step satisfies ⟨∇Λ_j(ϑ_t), u_t⟩ ≥ 0, then
Λ_j(ϑ_T) ≥ Λ_j(ϑ_0) − (β_j/2)·Σ_t ‖u_t‖². The paper's T13.2 is the case of equality.
With a gradient reused from step s, T13.3 adds Σ_t ε_jt‖u_t‖ with ε_jt as in remark 3.

**S2 (nearest feasible update) [D + S].** For gradients G = [∇Λ_j]_{j∈act} and a proposed update δ, the nearest u
with G u ≥ 0 is u = δ + Gᵀy, y = argmin_{y≥0} ½yᵀ(GGᵀ)y + yᵀ(Gδ) (KKT of the projection onto a polyhedral cone;
Moreau's decomposition [S]). If Gδ ≥ 0 nothing changes. `tests/test_ret7c.py` checks it against a QP solver.
It is the one-sided, per-example form of the paper's P = I − Proj_{span G}.

**S3 (from certified odds to verified success).** Let Q, Q′ be the mass of the certified set before and after,
with odds′ ≥ e^{−ε}·odds.
- [K: `success_drop_B1`] Q − Q′ ≤ (1 − t)/(1 + t) with t = e^{−ε/2}, i.e. **tanh(ε/4)**. The proof is the square
  (1 − Q(1 + t))² ≥ 0, and equality holds at Q = 1/(1 + t).
- [D; checked on a grid of 2.2 million values of Q for B up to 65,536, `research/r4_bounds.json`] For an i.i.d.
  sampler with budget B, [1 − (1 − Q)^B] − [1 − (1 − Q′)^B] < **(e^ε − 1)/e** for every B.
  *Derivation.* With a = 1 − e^{−ε} and w = 1 − aQ: (1 − Q′) ≤ (1 − Q)/w, so the fall is at most
  (1 − Q)^B (w^{−B} − 1) ≤ aBQ·((1 − Q)/w)^B. Concavity of ln gives (1 − Q)/w ≤ (1 − Q)^{1−a}. Maximising
  BQ(1 − Q)^{B(1−a)} over Q gives (1/(1 − a))·(c/(1 + c))^{c+1} with c = B(1 − a), which increases to 1/e.
- Values at ε = 0.05: 0.0125 for B = 1 and below 0.0189 for every B (largest value found on the grid: 0.01839).

**S4 (the retention clause of C14.4 from a certificate) [D, from S3].** If every prompt of a set keeps L_j ≥ −ε,
then ρ_ret(B) < (e^ε − 1)/e on that set for every B. This is below the paper's ε_ret = 0.05 whenever
ε ≤ ln(1 + 0.05e) = 0.1274. If a share v of the prompts violates the floor, ρ_ret(B) < (1 − v)(e^ε − 1)/e + v.
The paper's P13.5 shows that no such implication holds for the mean cross-entropy; the difference is that the
bound here is per prompt and on odds.

**S5 (old prompts outside the retention set) [S].** Fix the adapter and its scale using the retention set and a
calibration set. On a third set REP of n clusters, never used, count the clusters k that contain a violating
prompt. The exact binomial bound then gives the probability that a fresh old cluster is violated: at most the
Clopper–Pearson upper limit (k = 0, n = 99: 3.0 % at 95 %). Assumption [A]: clusters are exchangeable draws.
This replaces the scenario bound withdrawn in R3 (audit E5), and it is a measured answer to the coverage
hypothesis that C11.8 leaves open under sampling.

## 3. How this sits on R2 and R3

- R2 gave the one-sided constraint and its free cone; R3 gave "free iff the old and new prompts are jointly
  linearly realisable" at the head, and the warning that a certificate fitted on m < 2n prompts can be
  memorisation (audit E3). The calibrated floor of V7 is the guard against that: an arm that only memorises the
  retention set is scaled down by the calibration prompts.
- R3-F3 (each certificate of forced forgetting names at most n prompts) is the reason an active set can be small
  at the head. For inner layers no such bound is known. Whether 128 active prompts suffice is an empirical
  question that V7's logs answer (number of active constraints per step, share of the retention set below the
  floor at each scan).

## 4. The procedure of arm PROJ, as run

1. Train with AdamW on the new task. Every 50 steps from step 5, evaluate L_j on the whole retention set (forward
   passes only) and take the 128 prompts with the lowest L_j as the active set.
2. Every 25 steps compute their gradients ∇Λ_j at the current parameters (one backward pass each).
3. After each optimiser step replace the update δ by the nearest u with ⟨∇Λ_j, u⟩ ≥ 0 on the active set (S2).
4. At the end, find the largest scale s\* of the adapter at which every prompt of the retention set and of the
   calibration set satisfies L_j ≥ −ε, and report the gain at s\*.
PROJ+CERT adds the one-sided penalty of R2, which can restore a prompt that has already fallen below the floor.

## 5. Results

**Null result (dev, seed 0; stopped at the user's instruction; written 2026-11-12 11:04:28; table
`research/v7c_dev_select.json`).** In the second consolidation of GRAPH5, no arm keeps a usable gain at the
per-prompt certified floor (every retention and calibration prompt within 0.05 of its certified log-odds). Six of
the eight arms ran: plain LoRA keeps 0.0026 nats of 0.631 unshrunk (scale 0.004), the KL anchor (β = 10) 0.0045 of
0.288, the paper's §13 projection on family losses 0.0020 of 0.624, the one-sided penalty CERT (λ = 1) 0.0038 of
0.215, the per-prompt projection PROJ 0.0037 of 0.634, and the null-space adapter 0.0000 of 0.0000 with no scaling
needed (no free directions once the family is in the retention set, as predicted). PROJ did not do what it was
built for: five steps into training 73 % of the 1,778 retention prompts were already below the floor, so
protecting 128 of them could not hold it. On held-out old prompts the floor did transfer (no report prompt below
it at the calibrated scale for any arm). KL-P, PROJ+CERT, the other knob values, the frontier curves and the
confirmation pass were not run. The mathematics of §2 stands as proved; the method built on it does not work in
this setting, and V7 is closed as a null method result on dev data, one seed, with no confirmatory status.

## 6. Prior art (one shallow check: four web searches on 2026-11-12; from memory where marked)

- Null-space and orthogonal-subspace LoRA for continual learning: InfLoRA, O-LoRA, N-LoRA, NESS, KeepLoRA. One
  recent paper (LoDA) states that the estimated null space of past tasks "can be nearly inactive on new tasks" when
  task distributions are correlated. That is the same phenomenon as §1 in substance. The specific layer-0
  token-type reading was not found in this check, which was shallow.
- Gradient episodic memory, A-GEM, soft-constraint GEM, fine-grained gradient restriction (constraints on splits of
  the memory); orthogonal gradient descent and gradient projection memory (cited by the paper's §13). The
  per-example one-sided projection of S2 belongs to this family.
- Regression-free or "positive-congruent" model updates (from memory, not surfaced by the searches): reducing
  cases that were right before an update and wrong after it. The certified-set floor is a per-example version of
  that goal with an explicit odds bound.
- Conformal and risk-control measures of forgetting and unlearning exist (conformal prediction in continual
  learning; a conformal unlearning risk). A held-out retention certificate for an adapter was not found.
- What may be specific here: the odds-form certificate tied to the paper's effort metric and to C14.4 (S3, S4),
  and the use of the paper's §13 with per-prompt certified log-odds. No novelty is claimed.
