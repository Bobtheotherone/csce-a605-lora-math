# Phase 7 — pre-registration of analysis V7: refinement of a family that is already in the retention set

**Stage 1 written 2026-11-12 09:40–09:54 and committed at 09:54 (commit b721e46), before any V7 run on dev or
confirm.** (The first committed text gave the times as "10:10–10:35"; that was a guess written ahead of the clock
and is corrected here from the system clock and the commit time.) Stage 2 (knob values and the test
arm, produced by the rules of §6) is appended in §10 and frozen together with the V0–V6 pre-registration in
`research/prereg/V7_FREEZE2.json`, before any confirmation datum is loaded. One freeze, one touch of the
confirmation pools.

Requested by the user on 2026-11-12: "implement the things you have thought through over these last 2 prompts. Note,
we need to have a serious LoRA breakthrough this time for serendipitous mathematical discovery and we must still
respect the original experiment design that David proposed, although you may deviate if you specualte it is highly
logical and beneficial to do so".

Labels: [K] machine-checked, [D] derived here, [S] standard, [A] assumption, [J] judgement. This is the agent's
mathematics and method work about LoRA retention. It is **not** a LoRA-made discovery, and nothing is called new.

## 1. Why this analysis (what was seen before this document)

- V5 dev grid (`research/v7_dev_select.json`): the paper's null-space adapter (T11.7) is the best deep arm at the
  every-event floor (0.37–0.39 nats). Every other arm, including the two oscillation arms of this lab, keeps ≤ 0.013.
- R3 quick tests (`research/r3_checks.json`, `research/r3_q3_samevocab.json`; exploratory, dev, seed 0):
  - The null-space adapter has free input directions in layer 0 only (791 = 1,024 − 233 token types of the protected
    prompts; 2, 2, then 0 in layers 1–27). It learns the new family through token types the protected prompts never
    use (*lexical routing*).
  - On a new task written in the old vocabulary it learns nothing (gain 0.0000; plain LoRA 0.060, small headroom).
  - A certificate measured on the 1,536 protected prompts overstates retention on other old prompts (whitened head
    directions move held-out old prompts 3.5 times as much).
- So T11.7 is a one-shot method per vocabulary. Once a family's prompts are in the retention set, its token types
  are protected and the adapter cannot refine that family. Consolidation in the paper's program is repeated
  (C14.4: ϑ_T against ϑ_0), so the second round on a family is the normal case, not an edge case.
- The paper has two more retention mechanisms: the KL anchor ℓ_ret (D12.8) and projected updates (§13,
  T13.1–T13.4). The lab has never run §13. The paper's own P13.5 shows that control of an aggregate surrogate loss
  does not retain verified success, and T13.4(v) shows that estimating aggregate gradients by sampling is expensive.

## 2. The idea under test [D, on top of the paper's §13 and the lab's R1/R2]

Use the paper's projected step (T13.2/T13.3: any update u_t with ⟨g_j(ϑ_t), u_t⟩ = 0 drifts L_j only at second
order), with two changes:
1. **One retained function per protected prompt:** Λ_j = log-odds of the certified set V_j at prompt j. Its gradient
   is exact (one backward pass, no sampling error, so ε_jt of T13.3 comes only from reusing a gradient for a few
   steps). Unlike KL to the frozen model, Λ_j is not at an extremum at ϑ_0, so the projection is not vacuous there
   (the degenerate case is the paper's own example T13.1(d)).
2. **One-sided:** only a *fall* of Λ_j is forbidden: ⟨∇Λ_j, u_t⟩ ≥ 0 on an active set. The descent-lemma step of
   T13.2 gives the same second-order bound for the fall. A rise is allowed, which is what refinement needs.

Why per-prompt control answers P13.5 under sampling (R1-A3, R2; Lean `proofs/phase7/CertifiedSet.lean`): if the
certified log-odds at a prompt fall by at most ε, the success probability of an i.i.d. sampler with budget B falls
by less than (e^ε − 1)/e at that prompt, for every B; for B = 1 by at most (e^ε − 1)/4. [D, checked numerically
in `research/r4_bounds.py`; not machine-checked.] At ε = 0.05 that is < 0.019, inside the paper's ε_ret = 0.05.

## 3. Setting (dev and confirm use the settings of the V0–V6 pre-registration)

- θ₀, P (1,536 old prompts), old held-out, new train (fold A), new test (fold B): as registered.
- **Round split.** New-train clusters are split in two by the parity of sha256("v7|V7round|" + cluster):
  G_a (round 1) and G_b (round 2).
- **Round 1 (creates the situation).** Null-space LoRA (T11.7; tol 10⁻⁴; r = 8 on `q_proj`, `v_proj`; 150 steps;
  seed s) trained on G_a, with the null space of P under θ₀. Its certificate on P is reported. It is then merged:
  **θ₁ = θ₀ + round-1 adapter.**
- **Retention set of round 2.** P₂ = P ∪ P_G, where P_G = the first min(512, |G_a|) tasks of G_a in the order of
  sha256("v7|V7PG|" + id). The family under refinement is now in the retention set.
- **Calibration and report sets.** Old held-out clusters are split in two by the parity of
  sha256("v7|V7cal|" + cluster): CAL and REP. Neither is used in training.
- **Round 2 (the test).** A fresh LoRA (same shape, init seed 1000 + s) on θ₁, trained on G_b for 150 steps,
  8 new tasks per step, AdamW lr 3·10⁻⁴, warm-up 10, cosine, clip 1, fp32. Evaluated on the new test set.

## 4. Arms of round 2

| arm | what it is | knob and grid |
|---|---|---|
| PLAIN | ℓ_V only | — |
| KL | ℓ_V + β·KL(q₁ ‖ q) on 8 prompts of P₂ per step (paper D12.8, ℓ_ret) | β ∈ {1, 10, 100} |
| KL-P | the same with the anchor on the old-family part P only (lab variant; favours the control) | β = the value selected for KL |
| NULL | null-space LoRA w.r.t. P₂ under θ₁, tol 10⁻⁴ (paper T11.7) | — |
| PROJ-AGG | the paper's §13 as written: one retained loss per family of P₂ (mean −ln Q(V)), gradients from 2 prompts per family per step, update projected off their span | — |
| CERT | ℓ_V + λ·mean_j (relu(−L_j − ε/2)/ε)², L_j = change of Λ_j; 8 protected prompts per step, half from the 64 with the lowest L_j at the last scan | λ ∈ {0.1, 1, 10} |
| PROJ | one-sided per-prompt projection of the update (§2) on the 128 protected prompts with the lowest L_j; scan of P₂ every 30 steps from step 5, gradients refreshed every 15 steps | — |
| PROJ+CERT | both; λ = the value selected for CERT | — |

All arms see the same data, steps, batch, learning rate and seeds. Projections act on the optimiser's update, as in
T13.3 (u_t = projection of an arbitrary v_t).

## 5. The floor: certified on the retention set and calibrated on held-out prompts

- L_j(s) = change of the certified log-odds at prompt j when all LoRA B matrices are multiplied by s
  (reference θ₁, identical batches, fp32 backbone, float64 readout).
- **s\*** = the largest scale found with L_j(s\*) ≥ −ε for every prompt of P₂ **and** of CAL (ε = 0.05).
  Search: s = 1 if it passes; otherwise 10 bisection steps on log₁₀ s ∈ [−3, 0] on the 192 prompts with the lowest
  L_j(1), then a check on all prompts, multiplying s by 0.9 until it passes; s = 0 below 10⁻³.
- Also reported: s_P, the same with P₂ only (the uncalibrated certificate), and the unshrunk adapter (seed 0).
- **What the floor certifies.** (i) Every prompt of the retention set keeps its certified odds within e^{−ε}
  (on-sample, like T11.7). (ii) For old prompts outside it: the share of REP clusters with a violating prompt at s\*,
  with its exact 95 % binomial upper bound (clusters as units). REP is touched by neither training nor calibration.
  This is a measured answer to the coverage hypothesis that C11.8 leaves open under sampling.

## 6. Selection on dev (seed 0) and the edge rule

- Per arm: the knob value with the largest dev-test gain at s\*; ties go to the first grid value; edge rule A4 of
  the V0–V6 pre-registration (one extension by a factor 10).
- **Test arm** = the one of CERT, PROJ, PROJ+CERT with the largest dev-test gain at s\*.
- Trainability gate (dev): PLAIN unshrunk must gain ≥ 0.10 nats over θ₁. If not, V7 is reported as uninformative.

## 7. Hypotheses and verdicts (confirm setting, seeds 0–2, new test = phase-2 fold B)

Statistic as in V5: per-task ln rank; G = MLR(θ₁) − MLR(arm at s\*); two-level bootstrap (seeds × clusters),
10,000 replicates, seed 7; Holm at family level 0.05.

- **H7a (a prediction about the paper's exact method).** NULL gains < 0.02 nats at full scale.
  *Holds* iff the 97.5 % bootstrap bound of its gain is < 0.02. *Fails* iff the 2.5 % bound is ≥ 0.02.
- **H7b (primary).** At the calibrated certified-set floor the test arm has a larger held-out gain than each of
  KL, NULL, PLAIN and PROJ-AGG.
  - *Confirmed:* G_test ≥ 0.05 nats with p ≤ 0.05, and D_c = MLR(c) − MLR(test) > 0 for all four with Holm.
  - *Refuted:* G_test < 0.05 nats, or some control is better with Holm (mirrored test).
  - *Partial:* anything else. KL-P and the two non-selected certified arms are reported, not tested.
- **H7c (the paper's C14.4, in its own form, for the test arm).** Exact per-task success of an i.i.d. sampler with
  budget B (V is exhaustive): ρ_ret(B) on REP and Δ_new(B) on the new test set, ϑ_T = round-2 adapter at s\*,
  ϑ_0 = θ₁. Primary B = 1; B = 4 and 8 reported. δ = ε_ret = 0.05.
  - SUPPORT iff UCB(ρ_ret) ≤ ε_ret and LCB(Δ_new) ≥ δ; FALSIFY iff LCB(ρ_ret) > ε_ret or UCB(Δ_new) < δ;
    INCONCLUSIVE otherwise.
  - Two sets of bounds, both reported: (a) the paper's T10.1 (Hoeffding, range [−1, 1], four one-sided bounds,
    α = 0.05, tasks as units); (b) the lab's two-level bootstrap at α/4 per bound, clusters as units.
  - **Stated in advance:** with about 990 REP tasks the Hoeffding half-width is about 0.094, so under (a) the
    retention clause can reach SUPPORT only if old tasks improve by 4 points. The paper's own sample size is 14,023
    per law. Under (a) the expected outcome is INCONCLUSIVE whatever the method does; (b) is the informative one,
    and it is weaker evidence than the paper asks for.

## 8. Reported with equal prominence

Per arm and seed: s\*, s_P, gains at s\*, at s_P and unshrunk; share of P₂ and of CAL below −ε at full scale;
share of REP prompts and clusters below −ε at s\* and at s_P; ρ_ret(B) and ΔMLR on REP; gain per family; training
and certification time; number of scans, gradient refreshes and active constraints. Round 1: gain and certificate.
Negative results and control wins get the same space as positive ones.

## 9. Scope

Single-step multiple-choice proposer, exhaustive certified sets, pure sampling, one model (Qwen3-0.6B), two
consolidation rounds, one family split. Nothing here touches multi-step generation or an open problem.

## 9a. Amendments made before stage 2, with reasons

- **V7-A1 (2026-11-12 10:05, after a 12-step smoke test of the code paths in a scratch folder
  `runs7v/dev/v7c_smoke/`; before any V7 dev run of record).**
  - *What was seen.* Prompts average 305 tokens (541,667 positions in the 1,778 prompts of P₂), not the 80 I had
    assumed. One scan of P₂ costs about 41 s and one pass over P₂ ∪ CAL about 60 s.
  - *Changes, all for cost.* PROJ and CERT scan P₂ every **50** steps from step 5 (three scans, not five), and PROJ
    refreshes its gradients every **25** steps (six refreshes, not ten). The uncalibrated floor s_P is computed on
    the confirm setting for seed 0 only, and on dev only where asked for. On the confirm setting KL-P and the two
    non-selected certified arms run for seed 0 only (they are reported, not tested); PLAIN, KL, NULL, PROJ-AGG and
    the test arm run for seeds 0–2.
  - No V7 result existed when this was written: the smoke test trained each arm for 12 steps only.

- **V7-A2 (2026-11-12, committed 10:12:37 as 2ab2190, after the round-1 line of the dev run — gain 0.352 nats,
  largest oscillation on P 0.00096 — and before any round-2 arm result existed: the grid log held no arm line at
  that time).** Added; secondary, and descriptive except where stated.
  - *Reason.* The per-prompt floor of §5 is much stricter than the paper's C14.4, which tolerates a *mean* fall of
    success of 0.05. If no arm keeps a gain at the per-prompt floor, nothing would be learned about what each arm
    gives at the paper's own tolerance.
  - *Frontier curves.* Every stored round-2 adapter is also evaluated at the scales s ∈ {1, 1/2, 1/4, 1/8, 1/16}:
    gain on the new test set and, on CAL, the mean exact fall of success ρ_ret(B) for B = 1 and 8 and the share of
    prompts below −ε. Dev: all arms. Confirm: seed 0 of PLAIN, KL, NULL, PROJ-AGG and the test arm.
  - *Mean floor (the retention clause of C14.4 used as the floor).* s_ρ = the largest of those scales with
    ρ_ret(1) ≤ 0.025 and ρ_ret(8) ≤ 0.025 on CAL. The gain at s_ρ is reported for every arm next to the gain at s\*.
  - *One more decision on confirm.* For the arm with the largest dev gain at s_ρ among the eight (the "mean-floor
    arm", named in stage 2), H7c is also evaluated at s_ρ, with ρ_ret measured on REP. H7a and H7b are unchanged
    and stay tied to s\*.

## 10. Stage 2 (appended before any confirmation datum is loaded)

*To be filled from the dev outputs.*
