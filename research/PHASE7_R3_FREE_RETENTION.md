# PHASE 7 — mathematics session R3: when certified retention is free, and how many prompts an adapter can protect

2026-11-11. Derived by hand: no GPU, no CPU job, no script, no web page (another process had the machine).
The only numbers used are ones already in committed files (`research/v7_dev_select.json`,
`research/v7_dev_certset_select.json`, `research/r2_certset_dev.json`); each is cited where used.

Labels: **[D]** derived here, **[S]** standard theorem quoted from memory (not re-read today), **[A]** assumption,
**[J]** judgement. Nothing is machine-checked and nothing is called new: the neighbours listed in §7 have not been
read. This is the agent's mathematics about adapters, not a LoRA-made discovery.

## 0. The result in one page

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

## 4. Why the deep arms kept nothing, and the √ε law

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

## 5. Coverage of the old distribution [S, applied; A: i.i.d. prompts]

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

## 6. Predictions that can fail (none tested; each needs the machine)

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
