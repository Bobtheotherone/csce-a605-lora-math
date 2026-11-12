# PHASE 7 — mathematics session R3: when certified retention is free, and how many prompts an adapter can protect

2026-11-11. Derived by hand: no GPU, no CPU job, no script, no web page (another process had the machine).
The only numbers used are ones already in committed files (`research/v7_dev_select.json`,
`research/v7_dev_certset_select.json`, `research/r2_certset_dev.json`); each is cited where used.

Labels: **[D]** derived here, **[S]** standard theorem quoted from memory (not re-read today), **[A]** assumption,
**[J]** judgement. Nothing is machine-checked and nothing is called new: the neighbours listed in §7 have not been
read. This is the agent's mathematics about adapters, not a LoRA-made discovery.

## AUDIT of this memo (2026-11-11, same day, by hand; the only tool use was reading two saved dev files)

The audit found one factual error about the lab's own data, three statements that are weaker than written, and one
that should be withdrawn. Sections below are marked where they are corrected. The strengthened statements are in §9.

**E1 — factual error, now corrected (§0 item 4 and §4).** I wrote that every deep arm kept nothing on dev and that
the null-space arm "leaves no free directions". The saved dev table says otherwise
(`research/v7_dev_select.json`, deep grid; `runs7v/logs/dev_deep.log`):

| deep arm (dev, seed 0, ε = 0.05) | max oscillation at full scale | scale s* | gain after shrink |
|---|---|---|---|
| NULL, tol 10⁻⁴ (paper T11.7) | 0.0007 | 1.00 | **0.370** |
| NULL, tol 10⁻³ | 0.063 | 0.79 | **0.392** |
| NULL, tol 10⁻² | 1.90 | 0.023 | 0.022 |
| OSC-W, best of four | 2.87 | 0.016 | 0.013 |
| KL, best of three | 5.15 | 0.008 | 0.003 |
| OSC (registered), best of four | 2.99 | 0.012 | 0.0005 |
| PLAIN, four step fractions | 8.2–10.7 | 0–0.004 | 0.000 |

So on dev the paper's own null-space adapter keeps 0.37–0.39 nats at the every-event floor and beats every other
deep arm, including both of mine. I had read only the tail of a log and never opened the null-space rows. I also told
the user on 2026-11-09 at 21:07 that every deep arm was at or near zero; that was false when I said it.
- The log explains the mechanism only partly: at tol 10⁻⁴ the free input dimensions per adapted module are
  min 0, median 0, max 791. Most modules are forced to zero, as R1's corollary 3 predicts; at least one has 791 free
  directions. **Hypothesis [J], not checked:** that module is in layer 0, whose input is one fixed vector per token
  type, so its span has the dimension of the protected prompts' vocabulary (1,024 − 791 = 233 types), and the new
  family is learned through tokens that never occur in a protected prompt. If so, this is *lexical routing*:
  exact, but available only to new tasks with new vocabulary.
- Consequence for §4: the "√ε law" and the tangent-projection procedure are not needed to explain dev, and
  prediction P5 is already exceeded by an existing arm. They remain untested mathematics about a different regime
  (new tasks with no new vocabulary).

**E2 — the hull law is a yes/no statement at unbounded norm (§1).** "Free" there means "unbounded with an
unbounded adapter". With near-degenerate activations (singular values down to 3·10⁻⁶ of the largest, R1 build log)
that is not a usable quantity. The usable one is a margin; see §9.1–9.2.

**E3 — the capacity law counts existence, and the same count destroys transfer (§3).** When m < 2n the
constraints can be met for almost any labels. Meeting them then says nothing about *unprotected* old prompts: the
class has VC dimension n ≥ m/2. Retention that is free *because of counting* is memorisation of the protected set.
Only retention that is free because the features encode the answers can transfer. §3 did not say this. See §9.3.

**E4 — F4 was applied too loosely (§1, §3).** The "exponential capacity" remark needs few allies. The dev data have
54–350 allies per target, and the positivity along a common direction is assumed, not checked. The remark is
withdrawn as a statement about the lab's data.

**E5 — the scenario bound is withdrawn as a usable certificate (§5).** (i) Exact optima of these programs sit on
about n active constraints, so s* ≈ 1,000 of 1,536 and the bound is vacuous; my sentence "in the free regime s* is
small" was unsupported. (ii) Prompts are clustered, not i.i.d. (iii) I quoted the constants from memory.

**E6 — predictions.** P3 was mis-specified: the constraint signs are far from balanced (76–93 % on one side in
`r2_certset_dev.json`) and stay so with shuffled answers, so Cover's uniform count does not apply. P5 is impractical as written (it needs about 32,000 stored
gradients, 59 GB) and is superseded by E1. The table in §6 is replaced by §9.5.

**E7 — the deep counts (§3).** "21,845" and "917,504" assume generic Jacobians and a first-order expansion, and
require A frozen, which is not the LoRA the user asked for. They are existence counts with no margin attached.

**What survives unchanged.** F1 and F2 for two options; F5 for single certified answers (a full proof is now in
§9.1); the three-set picture of §2; the Cover/Wendel arithmetic.

## QUICK TESTS (2026-11-11 21:30–21:40; exploratory, dev setting, one seed; 25 s of CPU and 7.5 min of GPU after a passed preflight)

Files: `research/r3_checks.py` / `.json`, `research/r3_q3_samevocab.py` / `.json`. Predictions are those of §9.5.

| # | prediction | result | verdict |
|---|---|---|---|
| Q2 | NULL's free input directions exist only in layer 0 and equal 1,024 minus the protected token types | Free dimensions by layer at tol 10⁻⁴: 791, 2, 2, then 0 for layers 3–27. Protected prompts use 233 token types, rank 233, so 791 predicted. | **holds** (two stray dimensions in each of layers 1 and 2) |
| Q2 | the new family is reached through tokens absent from the protected prompts | GRAPH5 prompts have 39 such token types (" graph", " edge", " vertex", …), 20.8 % of token positions, in every prompt; same-family held-out prompts have none (residual 10⁻¹⁵) | **holds** |
| Q3 | new task in the old vocabulary: deep NULL at tol 10⁻⁴ gains < 0.02 nats | gain 0.0000; largest logit change on test 0.0013; training loss 1.147 → 1.104. PLAIN on the same task: loss 1.107 → 0.571, held-out gain 0.060. NULL at tol 10⁻³: 0.0017. | **holds**; headroom is small (0.06 nats) because θ₀ already knows these families |
| Q5 | margin law E‖P_K g‖² = E[(n − Bin(m, ½))₊], n = 64 | m = 32: 48.06 vs 48.00; 64: 31.09 vs 32.00 (s.e. 0.49); 96: 15.93 vs 16.00; 128: 2.18 vs 2.25; 160: 0 vs 0.011. Share free at m = 128: 0.473 vs Cover's 0.465. | **holds** within Monte-Carlo error |
| — | finite-sample factor m(m−1)/((m−n)(m−n−3)), n = 64 | m = 96: 10.04 vs 9.83; 256: 1.810 vs 1.799; 640: 1.2388 vs 1.2391 | **holds** |
| Q6 | real activations: unregularised whitening from 1,536 prompts moves held-out old prompts ≥ 2× as much as protected ones (Gaussian model: 3.0) | RMS ratio 3.74 with no ridge; 3.50 at δ = 10⁻⁵ (the value selected on dev for OSC-W and CERT-W); 1.89 at 10⁻³; 1.16 at 10⁻¹ | **holds** |

What follows from them:
- **The deep null-space result on dev is lexical routing.** The paper's T11.7 adapter learns the new family only
  through layer 0 and only on token types the protected prompts never use. It is exact, and it is the best deep arm
  on dev for that reason. On a task in the old vocabulary it cannot learn at all. The confirmation setting
  (phase-2 families) also brings new vocabulary, so V5 there will measure the same effect.
- **A certificate measured on 1,536 protected prompts overstates retention on other old prompts by about 3.5× in
  RMS movement at the ridge selected on dev.** Gain per unit of *held-out* movement is best at δ = 10⁻³
  (48.5, against 38.2 at 10⁻⁵ and 22.3 at 10⁻¹). The dev selection, which looked only at the protected set,
  picked the wrong ridge for transfer.
- Q1, Q4 and Q7 need the confirmation runs or long LPs and are untested.

## 0. The result in one page (as first written; item 4 is wrong, see the audit above)

1. **Hull law [D].** Protect only the certified answers (R2). Then a single linear readout adapter can improve a
   new prompt without limit, at zero certified cost on every protected prompt, **if and only if** the new prompt
   together with the protected prompts is jointly linearly realisable. When it is not, the best gain is finite, it
   equals a gauge of a one-sided hull, and each certificate of conflict names at most n protected prompts
   (n = feature dimension).
2. **Three frontiers, one picture [D].** Exact retention (paper T11.7), every-event retention (R1) and
   certified-set retention (R2) are the same question asked of three sets built from the protected activations:
   their *span*, their *symmetric hull*, their *signed hull*. Plasticity is how far outside that set the new task lies.
3. **Capacity law [D + S].** How many protected prompts can be kept at no cost:
   - exact or every-event: fewer than n at the head; about p/(K − 1) for an adapter with p parameters and K options;
   - certified-set: about 2n at the head and 2p for an adapter, by Cover's count, for labels that carry no
     information; more when the labels are encoded in the features.
   For the lab's LoRA (rank 8, `q_proj` and `v_proj`, B matrices only): about **21,800** prompts every-event and
   about **917,000** certified-set, to first order. **2,731 and 114,688 prompts per unit of rank.**
4. **Why V5 found nothing on dev, and what the theory prescribes [D + J].** None of the deep arms moved inside the
   tangent null space of the protected logits. The adapters carried a first-order effect on the protected prompts
   (measured slope ≈ 4.25 per unit scale), so the certificate forced the scale down to about 1 %. With the
   first-order effect projected out, the tolerance buys a scale of order √ε instead of ε: predicted admissible
   scale 0.1–0.2 at ε = 0.05, ten to twenty times the 0.012 observed.
5. **Coverage [S, applied].** For the convex cases, the scenario theorem turns "certified on the protected set" into
   "certified on the old *distribution* except with probability about (s* + ln(1/δ))/m", where s* is the number of
   protected prompts whose constraint is active. This is the hypothesis (Cov) that the paper's C11.8 leaves open
   under sampling.

Honest size: items 1–3 are short arguments on top of Farkas' lemma and Cover's theorem. Their value is that they
make the project's central question quantitative and give numbers that can fail. Whether any of it is new is not
known (§7).

## 1. Hull law

**Setting.** As in R2. Two options first: modulo constant shifts an adapter is one functional ψ, and the log-odds
of option 1 at x move by exactly ψ(x) (R1, A3). Let s_j = ±1 mark the certified option of protected prompt j,
w_j = s_j u_j, and w_0 = s_a a for the target. Certified-set retention at tolerance ε: w_j·ψ ≥ −ε for all j.

**F1 (exact frontier) [D].** sup{w_0·ψ : w_j·ψ ≥ −ε ∀j} = ε·min{Σ y_j : y ≥ 0, Σ y_j w_j = −w_0}.
*Proof.* LP duality: the Lagrangian w_0·ψ + Σ y_j(w_j·ψ + ε) is bounded in ψ iff w_0 + Σ y_j w_j = 0. ∎
So the frontier is ε times the gauge of −w_0 in the one-sided hull conv({0} ∪ {w_j}), and it is linear in ε.

**F2 (free iff realisable) [D].** The frontier is +∞ iff −w_0 ∉ cone{w_j}, iff (Farkas [S]) some ψ has
w_j·ψ ≥ 0 for all j and w_0·ψ > 0. In words: **iff one linear rule puts every protected prompt and the target on
its own certified side.** For points in general position this is the same as 0 ∉ conv{w_0, …, w_m}.

**F3 (who is responsible) [D + S].** If the frontier is finite, Carathéodory's theorem [S] gives a dual solution
supported on at most n protected prompts. **Each certificate of forced forgetting names at most n prompts**, and
one LP finds them. Removing or routing them removes that certificate; other certificates may remain, so the step is
repeated until the LP is unbounded. The number of rounds is not bounded here.

**F4 (geometric form) [D].** Suppose all activations have a positive component along a common direction μ (true
here: participation ratio 1.03, R1 §3.6) and rescale x′ = x/⟨x, μ⟩. Split the protected prompts into *allies* A
(same certified side as the target) and *conflicters* C. Then

  the frontier is finite ⇔ conv(C′) meets conv(A′ ∪ {a′}).

*Proof.* −w_0 = Σ y_j w_j reads a = Σ_C y_j u_j − Σ_A y_j u_j; taking the μ-component and normalising gives
a′ = (1 + t)c − t·α with c ∈ conv(C′), α ∈ conv(A′), t ≥ 0, i.e. c lies on the segment from α to a′. ∎
**Forgetting is forced only when a conflicting old prompt sits between the new prompt and its allies.** With no
allies the condition is a′ ∈ conv(C′): the new prompt must lie inside the convex hull of the conflicting ones.

**F5 (more than two options) [D].**
- Adapters that move a fixed letter set W (R2, C4): the same statements with the signs and end points of C4.
- Single certified answers, any linear adapter: free iff the union is separable by one K-class linear rule
  (the same Farkas argument on the margins (e_v − e_i)ᵀM u). The fixed-W family is a subfamily, so its capacity is
  a lower bound.
- Several certified answers: let μ* = max over ‖M‖ = 1 of min over prompts (target included) of
  [max_V (M u) − max_{Vᶜ} (M u)]. If μ* > 0 the frontier is +∞ (along tM the certified log-odds of every prompt
  tend to +∞). If μ* < 0 the feasible set is bounded and the frontier is finite (compactness of the sphere).

## 2. Three frontiers, one picture [D]

| protection | allowed shifts at a protected prompt | frontier at the target | free iff |
|---|---|---|---|
| exact (paper T11.7) | none | 0 or +∞ | a ∉ span{u_j} |
| every event, tolerance ε (R1) | osc ≤ ε | ε × gauge of a in conv{±u_j} | a ∉ span{u_j} |
| certified set, tolerance ε (R2, here) | certified log-odds fall ≤ ε | ε × gauge of a in the signed one-sided hull | jointly realisable |

R1's γ(a) = min{Σ|λ_j| : Σλ_j u_j = a} is exactly the Minkowski gauge of the symmetric hull conv{±u_j}; the
certified-set frontier is the gauge of conv({0} ∪ {signed u_j}), a smaller set, hence a larger gain. The span
contains the symmetric hull's cone, which contains the signed cone: three nested notions of "the new task is
already spoken for".

## 3. Capacity

**Head, label-blind count [S: Cover 1965, Wendel 1962].** For m + 1 points in general position in ℝⁿ with a
uniformly random dichotomy, the probability of joint realisability is
P = 2^{−m} Σ_{k<n} C(m, k) = Pr[Bin(m, ½) ≤ n − 1].
- n = 1,024, m = 1,536 (the lab's protected set): the binomial has mean 768 and standard deviation 19.6, and
  1,023 is 13 standard deviations above the mean. **P ≈ 1.** The dev run found the frontier unbounded for 12 of 12
  targets (`research/r2_certset_dev.json`), as this count requires.
- P = ½ at m = 2n − 1 = 2,047. The 97.5 %–2.5 % band is m ≈ 1,958 to 2,136.
- So **if the certified answers were unrelated to the features, free retention would end between about 1,960
  and 2,140 protected prompts.** Phase-1 fold A has 2,073 tasks: the lab sits on the threshold.

**Head, label-aligned.** In the dev data the constraints are far from random: per target 1,164–1,433 of the 1,536
prompts constrain from the same side (`r2_certset_dev.json`). By F4 with few allies, retention then fails only if
the new prompt falls inside the convex hull of the conflicters, which for a spread-out cloud needs a number of
points exponential in the effective dimension [S, from memory: Bárány–Füredi 1988]. So the realised capacity
m* can exceed 2n by a wide margin. **m*/2n is a measurable number: how much of the certified answers the features
already encode linearly.**

**Deep adapters, first order [D, A].** Write z(x; θ) = z₀(x) + J(x)θ + O(‖θ‖²) for an adapter with p parameters
that enters linearly (LoRA with A frozen and B trained, B = 0 at the start). To first order the problem is the head
problem with the K × p Jacobian J(x) in place of the activation.
- Exact or every-event protection asks J(u_j)θ ∈ span(1): K − 1 linear equations per prompt. Generic capacity:
  m < p/(K − 1).
- Certified-set protection asks one inequality per prompt, ∇_θ L_j·θ ≥ −ε. Cover's count: m < 2p.
- Numbers for the lab's adapter: p = r·d·(modules) = 8 × 1,024 × 56 = 458,752; K = 22.
  Every-event: 458,752/21 ≈ **21,845** prompts. Certified-set: **917,504**.
  Per unit of rank: 57,344/21 ≈ **2,731** and 2 × 57,344 = **114,688**.
- **Rank law.** To protect m prompts for free to first order: r ≥ m(K − 1)/(d·modules) every-event,
  r ≥ m/(2·d·modules) certified-set. For 1,536 prompts: rank 1 suffices in both senses (1,536 < 2,731).
  Rank is not what limited V5.

## 4. SUPERSEDED BY AUDIT E1 — "Why the deep arms kept nothing, and the √ε law"

*The premise of this section is false: the null-space arm kept 0.37–0.39 nats. The text is left as written so the
error stays visible. The √ε argument itself is unrefuted but untested, and its numbers are not supported.*

**Diagnosis from the dev numbers (`research/v7_dev_select.json`, deep OSC, λ = 0.01).** Max oscillation on the
protected set: 2.99 at scale 1 and 0.0498 at scale 0.0117. So the slope at small scale is 0.0498/0.0117 ≈ 4.25
per unit scale: the adapter has a **first-order** effect on protected prompts, and ε = 0.05 then allows a scale
of only ε/4.25 ≈ 0.012. The same holds for every arm tried: PLAIN and KL were trained with no first-order
protection, the OSC penalty could not hold a tolerance finer than the step noise, and NULL protects the inputs of
every adapted module at every token position, which is far more than the 21 logit contrasts per prompt that the
certificate measures, and leaves no free directions.

**√ε law [D, A].** If the update is kept in the tangent null space (J(u_j)θ ∈ span(1) for all j), the oscillation
at scale s is c₂s² + O(s³), and the admissible scale is s* ≈ √(ε/c₂) instead of ε/c₁.
- Rough size of c₂ from the same run: 2.99 ≈ 4.25 − c₂ gives |c₂| ≈ 1.3, with a plausible range 1–4 because the
  worst prompt changes with the scale [J].
- **Prediction:** s* ≈ √(0.05/1.3) ≈ 0.2 (range 0.1–0.2) at ε = 0.05, against 0.012 observed; about 0.4 at
  ε = 0.2. If the gain scales with s as it did for the head arms (OSC-W kept 22 % of its gain at s = 0.23), the
  deep gain at the every-event floor would be 0.04–0.08 nats from the 0.41 unshrunk. That is near the
  pre-registered 0.05 bar, not safely above it.

**The procedure the theory prescribes [D].** LoRA with A frozen, so that the adapter is linear in B. Before
training, one backward pass per protected prompt gives g_j = ∇_B L_j at B = 0 (certified log-odds). After every
optimiser step, remove from B its component in span{g_j}. Cost: 1,536 backward passes once, and 1,536 of 458,752
directions (0.33 %). The second-order remainder is handled by the R2 penalty and by the measured certificate, which
stays the judge. The every-event version needs 21 gradients per prompt (about 32,000 in all, 59 GB if stored), so
the certified-set version is the practical one for deep adapters.

## 5. WITHDRAWN AS A CERTIFICATE (audit E5) — Coverage of the old distribution [S, applied; A: i.i.d. prompts]

Scenario theorem [S: Calafiore–Campi 2006; Campi–Garatti 2008, 2018]: a convex program in d variables with m
i.i.d. sampled constraints has a solution that violates a fresh constraint with probability V, where
Pr[V > η] ≤ Σ_{i<d} C(m, i) η^i (1 − η)^{m−i}; with the observed number s* of support constraints,
V ≲ (s* + ln(1/δ) + √(2 s* ln(1/δ)))/m with confidence 1 − δ.
- It applies as stated to the exact convex solves: the head with single certified answers, the LP of F1, and each
  convexified step of R2-C3. It does **not** apply as stated to an adapter trained by a penalty.
- Size at m = 1,536, δ = 0.05: s* = 10 gives about 1.4 %; s* = 50 about 4.6 %.
- Meaning: all but that share of *unseen* old prompts keep their certified odds within ε. The paper's C11.8 needs
  exactly this coverage and marks it unverified under sampling. In the free regime s* is small, so the bound is
  tight where it matters.
- For trained adapters the honest substitute is a held-out count with an exact binomial bound: zero violations
  among 1,979 held-out old prompts gives ≤ 0.15 % at 95 %. The registered analysis V6 already reports that share.

## 6. REPLACED BY §9.5 (audit E6) — Predictions that can fail (none tested; each needs the machine)

| # | prediction | fails if |
|---|---|---|
| P1 | Head, certified-set floor, confirm setting: CERT-W keeps at least 80 % of the unconstrained whitened gain | it keeps less than half |
| P2 | Head: the one-sided LP stays unbounded for m up to all 4,052 phase-1 prompts (label-aligned regime) | it turns finite near m ≈ 2,050, which would mean the features do not encode the answers |
| P3 | With answers shuffled inside each protected prompt, the LP turns finite between m ≈ 1,960 and 2,140 | the transition is elsewhere by more than 10 % |
| P4 | When the LP is finite, a basic dual solution is supported on ≤ 1,024 prompts, and dropping them raises the frontier | the support is larger, or the frontier does not rise (then F3 or the code is wrong) |
| P5 | Deep LoRA, A frozen, tangent-projected: admissible scale 0.1–0.2 at ε = 0.05 at the every-event floor | s* stays below 0.03 |
| P6 | Deep LoRA at the certified-set floor with the R2 penalty: gain ≥ 0.2 nats on the new family with every protected prompt certified | gain < 0.05 nats |
| P7 | Oscillation of a projected adapter grows like s² at small s (slope 2 on a log–log plot) | slope near 1 |

P5–P7 are the ones that decide whether the result reaches inner layers. P3 is the cleanest test of the count.

## 7. Prior art, from memory only [J]

Not read today; a literature check is owed before any claim of novelty.
- Gradient episodic memory (one-sided gradient constraints from stored examples, about 2017) and orthogonal
  gradient descent (projection off old-task output gradients, about 2019): §4's procedure is in this family.
- Null-space and orthogonal-subspace LoRA variants for continual learning (about 2023–2024), and LoRA with A frozen.
- Cover (1965) and Wendel (1962) for the counts; the scenario approach for §5; work on interpolation versus
  extrapolation in high dimension (about 2021) for the hull remark.
- Analyses of forgetting in linear models and in the tangent-kernel regime (about 2020–2022).
What may be specific here: the exact odds-form certificate tied to the paper's effort metric, the three-set
picture, the capacity numbers per unit of rank, the √ε law with a measured certificate as judge, and the use of
the scenario bound for the paper's open coverage hypothesis.

## 8. What it means for the program [J]

- "Without forgetting" is, for verifier-gated search, a *realisability* question, and at the sizes the lab works
  at it should be free: rank 8 has first-order room for hundreds of thousands of certified prompts.
- In the dev head run the certified-set adapter gained 0.99 nats of mean log-rank on the new family, a
  geometric-mean rank 2.7 times smaller, with certified effort on every protected prompt inflated by at most
  e^{0.05} = 1.051 (`research/v7_dev_certset_select.json`; one seed, selection split, not evidence).
- If P5–P6 hold, the paper's C14.4 retention clause becomes a design property with a capacity number, and the
  open question moves to conflict: how often genuinely contradictory certified answers occur, which F3 can count.
  *(Audit: the first bullet rests on existence counts and is too strong; see E3 and §9.3.)*

## 9. Strengthened statements and the plan (after the audit)

### 9.1 Proof that was missing: F5 for single certified answers [D]

Claim: the frontier is +∞ iff some M has all protected margins (e_{v_j} − e_i)ᵀM u_j ≥ 0 and all target margins > 0.
- (⇐) Along tM every protected shift lies in the free cone of R2-C1, so tM is certified for all t ≥ 0, and the
  target's log-odds tend to +∞.
- (⇒) The certified-set constraint at prompt j implies, for every wrong letter i, Δ_i − Δ_{v_j} ≤ ε + ln(p_j(Vᶜ)/p_{j,i})
  (a log-sum-exp is at least its largest term). So the feasible set lies in a polyhedron whose recession cone is
  {all protected margins ≥ 0}. The target's log-odds are at most its smallest margin plus a constant. If they are
  unbounded on the feasible set, the LP "maximise the smallest target margin over that polyhedron" is unbounded,
  and an unbounded LP has a recession direction with positive objective. ∎

### 9.2 From a count to a margin [D; one identity quoted from memory]

- **Budgeted frontier [D].** With ‖ψ‖ ≤ ρ added (two options, notation of §1):
  F(ρ) = min over y ≥ 0 of ε·Σy_j + ρ·‖w_0 + Σ y_j w_j‖. Proof: Lagrangian dual; ψ = 0 is strictly feasible, so
  strong duality holds [S]. As ε → 0 this is ρ·dist(−w_0, cone{w_j}) = ρ·‖P_K w_0‖, where
  K = {ψ : w_j·ψ ≥ 0 ∀j}. **Plasticity per unit of adapter norm is the margin with which the target can be
  separated jointly with the protected prompts.** It is positive in exactly the cases F2 calls free, and it says how
  free.
- **Margin law [D + S].** For a Gaussian target independent of the protected prompts, and labels that carry no
  information, E‖P_K w_0‖² = E[(n − B)₊] with B ~ Bin(m, ½). For m ≤ n this is n − m/2.
  *Derivation.* E‖P_K g‖² is the statistical dimension of K. The 2^m sign patterns give the regions of a generic
  central arrangement; the k-th conic intrinsic volumes summed over regions equal the k-th coefficient of the
  characteristic polynomial, C(m, n − k) [S, from memory: Klivans–Swartz 2011; to be checked by simulation];
  average over sign patterns.
  - m = 1,536, n = 1,024: 256/1,024, so the usable margin is **50 %** of the target's norm.
  - m = 2,048: about 9.0/1,024, a margin of **9 %**, although the yes/no count still says "free" half the time.
  The capacity of §3 should be read as this curve, (1 − m/2n)₊ in squared margin, not as a threshold.

### 9.3 Transfer to unprotected old prompts [D + S; Gaussian model is an assumption]

- **Counting gives no transfer.** If retention on the protected set is achievable for arbitrary labels (m < 2n),
  achieving it carries no information about a fresh old prompt. What transfers is what is achieved with a *large
  margin at large m/n*. The diagnostic is the margin on the true certified answers against the margin on shuffled
  answers, as m grows past n.
- **Population law [D].** Let Σ be the second-moment matrix of old activations. Among shifts with RMS logit
  movement ≤ ρ on the old *distribution*, the best gain at a target a is ρ·√(aᵀΣ⁻¹a) (Cauchy–Schwarz), attained at
  ψ ∝ Σ⁻¹a, and infinite iff a is outside the support's span (the population form of T11.7).
  **Plasticity per unit of average old-task movement is the Mahalanobis distance of the new activation from the
  old distribution.** This is what the whitening in OSC-W and CERT-W computes, and its ridge δ is the regulariser
  of Σ⁻¹.
- **Finite-sample optimism [S, inverse-Wishart moments from memory].** With Σ estimated from m samples in n
  dimensions and no ridge, the direction Σ̂⁻¹a moves fresh old prompts more than the sample shows:
  true variance / in-sample variance = m(m − 1)/((m − n)(m − n − 3)).
  - m = 1,536 (the protected set), n = 1,024: 9.05, so **about 3.0 times the RMS movement** the certificate sees.
  - m = 4,052 (all phase-1 search prompts): 1.79, RMS 1.34. m = 10,240: 1.23, RMS 1.11.
  So a head adapter certified on 1,536 prompts is expected to exceed its tolerance on a good share of unprotected
  old prompts, and the remedy is cheap: estimate the metric from all available old prompts and keep a ridge.

### 9.4 What the deep data say, and where R2/R3 could still matter [J]

- On dev the paper's T11.7, as implemented in the lab, is the best deep method at the every-event floor (audit E1).
  R1's certificate is what makes that a statement about sampling: oscillation ≤ 0.0007 means every event at every
  protected prompt keeps its probability within a factor e^{±0.0007}.
- If the lexical-routing hypothesis is right, that success needs new vocabulary. The case it cannot handle is a new
  task written in the old vocabulary: new clusters of old families, or new instances of one family as in the
  paused covering-design plan. There T11.7 has zero free directions in every layer, and ε > 0 certificates,
  the certified-set floor and the tangent ideas are the only candidates. That is the test that would show whether
  my additions do anything the paper's method does not.

### 9.5 Predictions, revised (written before any confirmation datum exists)

| # | prediction | fails if |
|---|---|---|
| Q1 | V5 confirm: NULL is the best deep arm at the every-event floor with gain ≥ 0.15 nats; H5 and H5′ are refuted | NULL < 0.05 nats, or an OSC arm beats it |
| Q2 | NULL at tol 10⁻⁴: free input dimensions exist only in layer 0 and equal 1,024 minus the number of token types in the protected prompts | free dimensions in deeper layers |
| Q3 | Same-vocabulary new task (new clusters of old families): deep NULL at tol 10⁻⁴ gains < 0.02 nats | it gains ≥ 0.1 |
| Q4 | V6 confirm, head: CERT-W keeps ≥ 80 % of the unconstrained whitened gain; on old held-out prompts 2–20 % lose more than ε of certified log-odds | gain kept < 50 %; or the share is < 1 % or > 40 % |
| Q5 | Simulation, isotropic Gaussian, random signs, n = 64: E‖P_K g‖²/n = E[(n − Bin(m, ½))₊]/n within 2 % for m from 32 to 160 | any deviation beyond Monte-Carlo error (then the quoted identity or my use of it is wrong) |
| Q6 | Head, unregularised whitening from 1,536 prompts: RMS of ψ·x on held-out old prompts is ≥ 2 times that on protected prompts (Gaussian model says 3.0) | ratio < 1.3 |
| Q7 | Normalised joint margin at m = 4,052 on true certified answers is at least twice the margin on shuffled answers | the two are equal (retention by counting only) |

### 9.6 How to strengthen it, in order

**Mathematics**
1. *Check what was quoted from memory by simulation* (CPU, seconds each): Q5 (margin law and the
   characteristic-polynomial identity), the inverse-Wishart factor, Wendel's count at small n.
2. *Machine-check the parts that are short:* F1 weak duality, the budgeted weak duality (Cauchy–Schwarz), the
   polyhedral bound of §9.1, the population law. About two hours of Lean, CPU only. Strong duality and the
   statistical-dimension identity stay cited.
3. *One literature check* with three precise questions: one-sided or regression-free retention with certificates;
   Cover-type capacity results for forgetting; null-space LoRA and the embedding-layer effect of Q2. It needs the
   user's OK (one subagent, as the charter allows per research phase). Until then nothing is called new.
4. *State every result in margin and population form* (§9.2–9.3), with the finite-sample factor written next to
   every number that comes from the protected sample.
5. *Open:* several certified answers (non-convex), sequences of tokens (the product of per-step factors needs a
   coverage argument the paper also lacks), adapters with A trained.

**AI and experiment**
1. *Correct the record* (done here, in the notebook and in memory) and adopt the rule that no statement about a
   run is made without printing its table row first.
2. *Finish the registered confirmation unchanged.* It is paused before the stage-2 freeze. Before freezing, one
   precision amendment is worth making: bisect the shrink scale on a log scale, because the linear grid returns
   exactly 0 below 1/256 and five dev runs (three PLAIN, two OSC-W) hit that floor.
3. *Per-layer table of free dimensions for NULL* (Q2): minutes, from the saved eigen-decompositions.
4. *A hard case, pre-registered separately:* a new task in the old vocabulary (Q3). Arms: NULL, OSC-W, CERT-W, a
   deep certified-set penalty arm; both floors; retention measured on old held-out prompts at cluster level.
5. *Fix the metric:* estimate Σ from all available old prompts (m ≥ 4n), ridge at the Marchenko–Pastur edge, and
   report the held-out to protected movement ratio (Q6).
6. *Separate counting from alignment* (Q7) before any claim that retention is free.
7. *Breadth:* more than one seed and family on every exploratory number; a check with shuffled option order, since
   answers are letter positions; a chain of at least three consolidations to see whether tolerances add up.
8. *Scope stays stated:* single-step multiple-choice proposer, exhaustive certified sets, pure sampling. None of
   this yet touches multi-step generation or an open problem.
