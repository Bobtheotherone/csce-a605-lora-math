# PHASE 7 — research memo R0 (no runs)

Written 2026-11-09 14:41–14:56 local time (system clock) by the phase-7 lead (Claude Fable 5.2). Charter: `../frontier.md` v3.
- **Power.** 14:41: 40 %, `PowerOnline` True (the laptop was already charging). R0 rules were kept anyway: no GPU, no
  model load, no install, no download, no subagent. One stdlib script ran (< 1 s): `research/r0_numbers.py`
  → `research/r0_numbers.json`. Every derived number below is from that file unless another file is named.
- **Web.** Two method pages were read directly at ~14:54, both of TTT-Discover (arXiv 2601.16175: abstract and HTML
  v2); see §6. PatternBoost and FunSearch were not read; what is said about them comes from
  `Routes to legitimate serendipitous discovery.md` lines 53–55 and from my memory. RUNBOOK step 2 covers them
  (3 pages of the allowance remain).
- **Firewall.** No target instance exists yet (targets are frozen after the record check). I recalled no construction
  for any table entry or magma question; I know only general method classes. Everything below is general machinery.
- **Status words.** [K] Lean-checked in the paper or lab; [D] derived here (elementary, not machine-checked);
  [A] assumption, to be measured; [J] my judgement.

## 0. The argument in one page

**Why six phases gave the LoRA no credit, in the paper's terms.** T12.3 (`latex/sec12_coupling.tex` 73–120) says effort
is governed by the proposer's mass on the certified set: E N = 1/q_ϑ(V(s)), rank ≤ ⌊1/max_V q⌋. Three things follow.
1. *Coverage clause (same theorem):* the bounds are "vacuous outside {V(s) ≠ ∅}, which the grammars fix, not ϑ". With
   pass/fail targets on an open instance nobody has a certified a* ∈ V, so there is no ℓ_CE to descend. Phases 5–6
   therefore trained on V of *other* instances produced by the symbolic arms, i.e. q_L2 was pulled toward the
   controls' own reachable set. T12.3 then predicts no gain exactly where the controls fail. That is what happened
   (`SESSION_REPORT_PHASE6.md` §3: every LLM arm 0/42).
2. *Small spaces:* if |𝔄(s)|·c ≤ 10B every arm's rank bound is met by enumeration (phase 6: all masks in 49–61 s).
3. *Collapse:* 141 rows × 300 steps × batch 16 = **34 passes** over the SFT set (`r0_numbers.json` `phase6_passes`;
   inputs from `SESSION_REPORT_PHASE6.md` §2–3). That is maximum likelihood on a finite sample, not ascent on q(V):
   distinct proposals fell 207 → 14.3.

**What must change (derived in §4).**
- **(R1) Reach rule [D].** For L2 to hit with probability ≥ 1 − ε at its budget what a control hits with probability
  ≤ δ at 10× budget, the mass ratio on the certified set must be Q_L2/Q_ctrl ≥ 10·ln(1/ε)/(−ln(1−δ)). At ε = 0.5,
  δ = 0.1 this is **65.8×, i.e. 4.19 nats**. The lab's largest learned gain so far is 1.16 nats (K2, non-neural) and
  0.64 nats for a LoRA (`SESSION_REPORT.md` §2: MLR 1.19 → 0.033 and → 0.550). Attribution-grade credit therefore
  needs 3.6–6.5× more nats than any lab proposer has shown, *differentially* against a symbolic learner that receives
  the same feedback.
- **(L1) Where the nats can come from [D].** A dense certified objective gives nested level sets V_r(s). Conditioning
  on an elite set of mass κ multiplies the mass of every subset of it, including the unknown record set, by 1/κ. So
  R rounds give ln Q_R(V*) = ln Q_0(V*) + Σ_t η_t·ln(1/κ), with η_t the realised efficiency. At κ = 1/8 the ideal is
  2.08 nats per round; 4.19 nats of *differential* gain over 5 rounds needs η_L2 − η_ctrl ≥ 0.40.
- **(L2) The right update [D].** ∇ ln q_ϑ(V) = E_{a∼q_ϑ(·|V)} ∇ ln q_ϑ(a). One pass of cross-entropy on *fresh,
  on-policy, certified* elites is stochastic ascent on ln q_ϑ(V_t) = −ℓ_V, the loss that worked in phase 1 (C1), and
  it is D12.8's REINFORCE with R = 1[a ∈ V_t]. Many passes over a fixed set is a different objective (collapse).
- **(L3, L4) Anti-collapse inside P12.9 [D].** Reward only *first certifications* (P12.9(iii): r_disc ≡ 0 on what the
  corpus already has). The expected number of distinct new certified actions in n draws is concave in q and is
  maximised by spreading mass; a point mass earns ≤ 1. A defensive mixture with the frozen base, share λ, gives the
  theorem E N ≤ min((1/λ)·E N_L0, (1/(1−λ))·E N_pure).

**The design: an amortised certified ladder.** One LoRA is the *improvement operator* q_ϑ(a′ | instance, archive) over
structure programs. An exact solver instantiates each program; an exact verifier scores it. Each round, across many
instances at once, the LoRA takes one on-policy elite-CE step set. The same algorithm runs first on training entries
(warm start, cost D) and then continues *at test time* on held-out or open entries. Controls get identical feedback.

**What decides it.** A cheap pilot on training instances measures η for L2 and for the symbolic learner (G0). Gate A
measures Q1 on ≥ 80 held-out entries. If the differential efficiency is < 0.2 after one research phase, the correct
conclusion is that this hardware cannot produce an attributable LoRA discovery in this family (§5).

## 1. Gap ledger

| # | gap | evidence (file: number) | mechanism | justification | test that shows it closed |
|---|---|---|---|---|---|
| 1 | Openness | `SESSION_REPORT_PHASE6.md` §3: 6/6 certified classes already claimed; blueprint listed 84 open | Targets are entries of a dated record table. Five-source record check on the freeze day and on the claim day. Requested set T_req and observation set O are disjoint and frozen | D6.9 needs CertNovel relative to a corpus 𝒦; here 𝒦 = the dated record closed under fixed derivation rules (§2.3) | Status-only subagent report with per-entry value and last-improved date; `record7.py` snapshot hash; pytest that every target has value > lower bound |
| 2 | Attribution | Phases 3–6: symbolic ≥ LoRA every time (`SESSION_REPORT_PHASE4.md` §3: C-brute4 Y 8 vs LoRA 4; phase 6: 6 vs 0) | Work where proposals are scarce: check cost c makes B/c ≪ |𝔄|. Matched arms incl. a symbolic *learner* (S-GP as an EDA) and classical 10× | R1 [D] from T12.3(a) [K+P]: credit needs ≥ 4.19 nats of mass ratio | Gate A: paired exact sign test vs each of six controls (§2.1); reach audit at 10× |
| 3 | Learning signal | `SESSION_REPORT_PHASE6.md` §5.2: SFT imitated mask/patch outputs; pass/fail only | Dense certified objective → level-set ladder; on-policy elite-CE; no rival outputs in training | L1, L2 [D]; T12.3(a); D12.8 REINFORCE; P12.9 | Realised efficiency η̂_t > 0 on fresh proposals each round (D12.6 gate C3: LCB^imp > 0) |
| 4 | Diversity | `runs6/stageA/`: 207 → 14.3 distinct; 34 passes (`r0_numbers.json`) | First-certification reward; one pass per fresh elite batch; sampler dedup; mixture share λ = 0.25 with frozen base | L3, L4 [D]; KL anchor shown insufficient for rare sets (L5 [D]) | Distinct certified programs per instance per round ≥ 0.5× the L0 value; duplicate rate reported every round; rollback rule |
| 5 | Power | `archive/frontier_v1.md` B3: ≤ 3 LOOP clusters, bootstrap could not pass | Integer-valued objective on ≥ 80 held-out entries; every entry informative; paired sign test | Exact binomial: n = 80 needs 51 wins; power 0.91 at π = 0.70, 0.99 at 0.75 (`r0_numbers.json`) | Power simulation on training entries before the freeze |
| 6 | Verification | `SESSION_REPORT_PHASE6.md` §5.4: a normalisation bug certified bogus programs | Certificate is the explicit object; verifier is a coverage count, independent of DSL and solver; second checker in another language; Lean `decide` only at small size | I1 (T12.2, T8.6): acceptance independent of ϑ and of the solver | Mutation tests (remove a block ⇒ reject); two-language agreement on every candidate |
| 7 | Theory–practice | T12.3/C3 confirmed only on repair benchmarks (`SESSION_REPORT.md` §2) | Q1 is C14.3's effort estimand and C14.2's transfer estimand, on the family that holds the open targets | §2.1; paper tests need n ≥ 14,023 (`latex/sec14_system.tex` 315, 336), infeasible, so we test large effects exactly and say so | Q1 decision SUPPORTED / FALSIFIED / INCONCLUSIVE |
| 8 | Compute | `frontier.md` §3.8; 12:55 reboot lost 2 h | Amortised (family-level) updates instead of per-instance fine-tuning; per-round checkpoints; deterministic budgets in counts | T9.3 break-even: D = 7,200 s, B = 600 s, Δp = 0.2 ⇒ N > 120 (`r0_numbers.json` `break_even_N`) | Kill-and-resume test in the unit tests; measured s/round within 1.5× of the runbook estimate |

## 2. Q1 and Q2 as pre-registrable statements

**Notation.** Instance s = one table entry. 𝔄(s) = structure programs of length ≤ L in the frozen DSL (finite).
Inst(a, s) = the object the frozen deterministic solver returns for a on s within c_max, or ⊥. val(a, s) ∈ ℕ ∪ {∞} is
the verifier's exact value of that object (∞ if ⊥ or invalid). rec(s) = record value on the freeze day (smaller is
better). V_r(s) = {a : val(a, s) ≤ r}; V*(s) = V_{rec(s)}(s); V⁺(s) = V_{rec(s)−1}(s). Cost is exclusive wall-clock
seconds of the whole machine (I6); an arm's campaign cost is D + Σ_i B_i (D9.1). Solver seeds are fixed functions of
(a, s), so val is a function and P12.9's "R is a function of ω alone" holds.

### 2.1 Q1 — measured LoRA advantage (Gate A)
- **Population.** Entries passing the eligibility filter (§3), split by salted hash into TRAIN, GATE (n_A ≥ 80),
  T_req and O. GATE entries enter no training before the gate run.
- **Arms.** L2; controls 𝒞 = {L0, L0-ICL, S-GP, S-lib, C-1×, C-10×} (§4.6). Budget per instance B for all arms except
  C-10× (10B). L2's B includes its test-time training; every 1× control also receives D/N_campaign per instance.
- **Outcome.** g_arm(s) = best certified value reached within budget, median over the arm's 3 seeds (C-10×: 1 seed).
  d_c(s) = g_c(s) − g_L2(s). Discordant set 𝒟_c = {s : d_c(s) ≠ 0}, wins W_c = #{d_c > 0}.
- **Estimand.** π_c = Pr[d_c > 0 | d_c ≠ 0] over the eligible population.
- **Decision (intersection–union, so the overall level is 0.01 without a multiplicity correction).**
  - SUPPORTED iff for every c ∈ 𝒞: |𝒟_c| ≥ 30, W_c/|𝒟_c| ≥ 0.60, and the exact one-sided binomial p-value of
    H0: π_c ≤ ½ is < 0.01.
  - FALSIFIED iff for some c the exact test of H0′: π_c ≥ 0.60 rejects at 0.01, or |𝒟_c| < 30 with L2 not ahead.
  - INCONCLUSIVE otherwise. Bars are not moved afterwards.
- **Power assumption.** |𝒟_c| = 80 needs 51 wins; power 0.91 at π_c = 0.70 and 0.64 at 0.65. |𝒟_c| = 50 needs 34 wins;
  power 0.90 at π_c = 0.75 (`r0_numbers.json` `sign_test_alpha01`). Six conjunctive tests lower joint power, so n_A is
  raised if the pre-freeze simulation on TRAIN entries gives joint power < 0.8 at the pilot effect.
- **Secondary, reported with LCBs (paper §10).**
  - Y_B(s) = 1[arm reaches rec(s) within budget]; Δ_c = E[Y^L2_B − Y^c_B] with the simultaneous Hoeffding bound of
    T10.1: radius 0.346 at n = 80, K = 6, α = 0.05. This bound is wide; it is reported, not gating.
  - Effort: ln(solver calls to first reach r_ref(s)), censored at budget, r_ref = best value any arm reached at 1×.
  - C14.2's "sh" arm: L2 warm-started with instance labels shuffled (descriptive unless budget allows 3 seeds).
- **Relation to the paper.** Q1 is C14.3's first estimand (ϑ_c against ϑ_0, held-out states) in its effort form, plus
  C14.2 (trained on source instances, tested on never-trained ones), with stronger controls than either states. The
  paper's own tests need 14,023 tasks at δ = 0.05. We cannot run that. A SUPPORTED Q1 shows π_c > ½ for all controls
  on this family; it does not establish C14.3 at the paper's δ, and it says nothing about C14.3's changed-axiom half.

### 2.2 Q2 — LoRA-made discovery
- **Event.** For s ∈ T_req ∪ O: a certified object with value < rec_today(s), verified by the frozen verifier, by an
  independent checker (charter §8), and re-checked against the five record sources on the claim day.
- **LoRA-made (charter §1, binding).** (i) L2 produced it; (ii) no 1× control reaches ≤ that value on s within L2's
  budget including D/N; (iii) S-GP, S-lib and C at 10× do not either, on their pre-registered seeds.
- **Strong attribution (reported tier) [D].** Re-run L2 and the best control at 10× with r fresh seeds on s. With r/r
  L2 successes and 0/r control successes, the Clopper–Pearson lower bound of p_L2 − p_ctrl at joint α = 0.05 is
  positive from **r = 6** (+0.081; r = 5 gives −0.044; `r0_numbers.json`).
- **Report.** Count, each improvement rec − value, cascade size (§2.3), solver calls and seconds spent, per arm.
  Control discoveries get equal prominence and are labelled symbolic or classical.

### 2.3 Serendipity (D6.9 level L3), made operational
D6.9 (`latex/sec06_discovery.tex` 273–290): L3 ⟺ λ ∉ 𝒲 ∧ Valid ∧ Novel_𝒦 ∧ Novel_𝒜₀ ∧ LCB_α(u(λ)) > 0.
- **λ** is the sentence "bound(s′) ≤ N", certified by an explicit object.
- **𝒲** (declared before the run) = the bounds of T_req. **O** = all other record entries, eligible or not. O entries
  appear in no prompt, no reward and no training set; they are only checked by the ledger. A hit on O is L3 by
  construction. A hit on s′ ∈ T_req while the prompt named s ≠ s′ is reported separately as "cross-entry" (weaker).
- **Valid** = verifier accepts the object for s′. **Novel_𝒦** = N < cl(𝒦)(s′), where cl is the closure of the dated
  record under the frozen derivation rules. **Novel_𝒜₀** follows, because the trivial bounds are inside cl(𝒦).
- **Where the paper's assumption fails.** D6.9 certifies novelty by a finite countermodel m ⊨ 𝒦 ∧ ¬λ. A true bound
  has no countermodel. Our novelty is "not derivable from the dated record by the fixed rules": decidable, but
  weaker than semantic independence, and relative to a date. Claims are worded accordingly.
- **Utility.** u(λ) = cascade size = number of record entries strictly improved in cl(𝒦 ∪ {λ}) (≥ 1). It is an exact
  integer, so LCB(u) = u and §10 is not needed for it. §10 is needed for *attribution*, which is probabilistic (§2.2).
- **Ledger.** Every verified object, and every object derived from it by the frozen rules, is compared with all
  entries. Each derived object is re-verified exactly, so rule soundness is outside the trusted base. A row stores
  prompt instance, hit instance, arm, seed, LoRA checkpoint hash, round, time. O-hits are sealed until the
  pre-registered opening times, as in phase 5 (`SESSION_REPORT_PHASE5.md` §6).

## 3. Target-family decision

Scores are 1–5, higher is better. They are **priors [J], not verified**: R0 allowed no record check.

| family | C1 open instances | C2 verification | C3 beyond enumeration | C4 LLM structure leverage | C5 competition | C6 hardware fit | C7 continuity | sum |
|---|---|---|---|---|---|---|---|---|
| A1 covering designs C(v,k,t), La Jolla | 5 | 5 | 4 | 3 | 2 | 4 | 2 | 25 |
| C ALPS laws of order ≥ 6 | 5 | 3 | 4 | 2 | 2 | 3 | 5 | 24 |
| A2 constant-weight codes A(n,d,w) | 3 | 5 | 3 | 3 | 2 | 4 | 2 | 22 |
| B open magma questions (≤ 8, `record6.py`) | 1 | 3 | 4 | 2 | 3 | 4 | 5 | 22 |
| A3 linear-code bounds | 5 | 2 | 4 | 2 | 1 | 3 | 1 | 18 |

**Choice: A1, conditional on the record check.** Reasons.
- Q1 needs ≥ 80 held-out plus ≥ 200 training entries with an integer objective. Only A1, A3 and C offer that. B has at
  most 8 binary questions: no power (gap 5). B is dropped as a track; the charter's "zero-cost ledger" does not apply
  because the A1 engine produces no magmas. This is a change from charter §5; reason logged here.
- A1's certificate is the object itself and the verifier is a coverage count (gap 6). C needs a judge and Lean.
- A1's check cost is seconds per proposal, so B/c is tens to hundreds of proposals. That is the only regime where
  R1 leaves room for a learned prior (gap 2). C's symbolic controls already score 1,889/1,889 on a public set
  (`Routes…md` line 45).
- A1's weak point is C5 and C4: the table is actively improved, and standard group families may already be swept by
  hand. If so, S-lib will take the credit again. Gate A measures exactly this before any target is touched.

**Eligibility filter (parameters only, fixed before any entry is inspected).** C(v,k) ≤ K_max and C(v,t) ≤ T_max
(engine capacity, measured on synthetic parameters), record not marked optimal, record value ≥ 20.

**Record-check first (status only; RUNBOOK step 3).**
1. Is the full table obtainable as data (value, lower bound, last-improved date per entry) without reading objects?
2. Eligible count ≥ 400? (200 TRAIN + 80 GATE + 120 T_req, rest O.) If < 250, fall back to A2 ∪ A1 or to C.
3. Improvement activity: entries improved in the last 12 months, and by how many contributors.
4. arXiv 12 months, GitHub, forum and web for automated or LLM harvesting of this table in 2026. If a 2026 campaign
   already swept the eligible range, restrict to the complement or fall back.
5. For targets the subagent returns **only** (v, k, t), value, lower bound, date. No method label, no object.

## 4. The LoRA mechanism

### 4.1 Proposal space
A program describes **structure only**: a permutation group on the point set, given by generators written in a small
typed DSL (cyclic and affine maps on residue blocks, field maps, block products, fixed points, compositions), with
integer parameters that may be arithmetic expressions in the instance parameters. Because programs are parametric,
one program is defined on many instances; this is what makes cross-instance learning and the ledger natural. The DSL
is written from general group theory, tested on synthetic parameters, and frozen before any table entry is read.
Token-masked decoding (`src/qwen5.py`) enforces the grammar. The space must be large: the freeze test requires the
count of distinct well-typed programs of length ≤ L to exceed 10⁴ × (10B/c), so that S-lib cannot sweep it.

### 4.2 Exact instantiation and verification
Frozen deterministic solver: orbits of k-sets and t-sets under the group; weighted orbit set cover by greedy plus
bounded local improvement (HiGHS `milp` on small cases), capped at c_max seconds. Output: explicit block list.
Verifier: counts uncovered t-sets of the explicit list; it shares no code with DSL or solver.

### 4.3 Training signal (answers hypothesis (b))
**L2 [D].** For any V with q_ϑ(V) > 0: ∇_ϑ ln q_ϑ(V) = Σ_{a∈V} ∇q_ϑ(a)/q_ϑ(V) = E_{a∼q_ϑ(·|V)}[∇ ln q_ϑ(a)].
Consequences:
- A single pass of cross-entropy over fresh samples of q_ϑ(· | V_t) is unbiased stochastic ascent on ln q_ϑ(V_t),
  hence descent on ln E N for level r_t by T12.3(a). It equals D12.8's REINFORCE gradient with R = 1[a ∈ V_t], b = 0,
  divided by q_ϑ(V_t).
- All targets are certified artifacts, so I7 holds. No uncertified output is ever a target; failures are simply
  unused. Phase 1 already found pure REINFORCE at k = 4 not learning and at k = 16 half as efficient as ℓ_V
  (`SESSION_REPORT.md` §2); the elite-CE form is the ℓ_V form.
- Freshness is part of the objective: each fresh batch of elites gets one pass (§6; at most 2 if the pilot shows
  under-fitting), so steps per round ≤ m/batch for m fresh elites. Phase 6 used 34 passes.

**Reward and P12.9.** Reward of a proposal = 1[certified] · 1[first certification of its canonical form on this
instance] · 1[value in the instance's current top-κ]. Check against P12.9 (`sec12_coupling.tex` 317–339):
- (F) holds: the evaluator fixes the instance before the run; the policy cannot choose or alter it.
- Reward events are verifier outputs only, so "every reward exploit is a defect of the trusted base" still holds.
- (iii) is used as written: after 𝒦 ← 𝒦 ∪ {λ} the reward on what 𝒦 covers is 0. The archive is 𝒦.
- **Refuted part of the starting hypothesis.** A "diversity bonus" computed from the proposal text is not a certified
  event; it breaks P12.9 and rewards novel junk. It is replaced by the first-certification indicator.
- "Normalised improvement" is safe when it is a monotone function of certified values within one instance. Rank
  within instance (top-κ) is used; it is invariant to the scale of different entries.

**L1 (ladder) [D].** For V* ⊆ V_t and any update ϑ → ϑ′:
ln q_ϑ′(V*) − ln q_ϑ(V*) = ln(1/q_ϑ(V_t)) + ln[q_ϑ′(V*)/q_ϑ(V* | V_t)].
Exact conditioning makes the last term 0. Define η_t as the realised fraction of ln(1/κ_t). The record set V* of an
open instance is unknown, so η on it cannot be measured there. **Assumption A-reg [A]:** updates that raise mass on
V_t do not lower the conditional mass of its better sub-levels. A-reg is tested one rung up: η̂_t = gain in ln-mass
on the next elite level (top κ²), measured on fresh proposals. η̂ is observable on every instance, open ones included.
Ideal economics: Q_0 = 10⁻⁵, κ = 1/8, 256 draws per round ⇒ 3 rounds, 963 draws instead of 10⁵ (`ladder_ideal`).

**Why this is cross-instance (phases 1–2 mechanism).** The policy conditions on the instance and on an archive
excerpt (best programs for this instance and for hash-chosen siblings, with values). Training pairs are (context
without the target, later elite). The LoRA learns the operator "given these, produce a better different one", shared
across entries. Warm start = the same loop on TRAIN entries only; test time = the loop continues on GATE or open
entries. There is one algorithm; D is the cost of its TRAIN part.

### 4.4 Anti-collapse and retention (where T11.7 and T11.9 help, and where they do not)
- **L3 [D].** F_n(q) = Σ_{a∈V∖𝒦}[1 − (1 − q(a))ⁿ] is the expected number of distinct new certified actions in n draws.
  Each term is concave, so for mass Q on M actions F_n ≤ M[1 − (1 − Q/M)ⁿ], with equality at uniform; support d gives
  F_n ≤ d. At n = 256: 147.1 for M = 207 against ≤ 14.3 for M = 14.3 (`distinct_hit`). The first-certification reward
  optimises F_n, so collapse is penalised by the certified reward itself.
- **L4 [D].** Sample from q̃ = (1 − λ)q_ϑ + λq_0. Then q̃(V) ≥ λq_0(V) and q̃(V) ≥ (1 − λ)q_ϑ(V) for every V, so by
  T12.3(a) E N_q̃ ≤ min(E N_L0/λ, E N_pure/(1 − λ)). λ = 0.25: at most 4× L0's effort, at most 1.33× the pure
  adapter's. This is the only reach guarantee that holds for the unknown V*.
- **L5 [D] — ℓ_ret is not a reach guarantee.** If KL(q_0 ‖ q_ϑ) ≤ ε then for any event E with q_0(E) = p₀:
  q_ϑ(E) ≥ p₀·exp(−1 − ε/p₀) (data processing, then ln x ≥ 1 − 1/x). For p₀ = 10⁻⁴ and ε = 10⁻³ the factor is
  1.7·10⁻⁵ (`kl_floor_factor`). Deleting E outright costs only −ln(1 − p₀) ≈ p₀ of KL. So D12.8's ℓ_ret preserves bulk
  behaviour (parse rate, distinct count) but cannot protect a rare record set. It is kept as a soft constraint
  (ε_KL per token) for bulk behaviour only.
- **T11.7 [K].** Exact retention holds on chosen prefixes X_old. It cannot protect diversity on the prompt being
  trained (null on a prefix means no learning there). Its use here: if a per-cluster adapter is ever added, project
  it onto the null space of the other clusters' prompt activations so it cannot damage them. Phase 1 measured
  max|Δlogit| 2.3·10⁻⁴ in fp32 and 0.10 in bf16 (`SESSION_REPORT.md` §2), so exactness needs fp32 on that path.
  Not in the Gate-A design; listed as design A2's first option.
- **T11.9 [K] does not apply.** It certifies an unchanged *greedy* sequence, and C11.8 needs deterministic decoding;
  our sampler is stochastic. The usable relative is **L6 [D]:** ‖Δlogits‖_∞ ≤ δ at a prefix ⇒ each token
  log-probability moves by ≤ 2δ, so a length-L program's probability moves by a factor within e^{±2δL} (δ = 0.03,
  L = 40: 2.4 nats). It is a per-round trust-region diagnostic on sampled prefixes, not a certificate.
- **Monitors per round.** Distinct certified programs per instance, duplicate rate, parse rate, η̂_t, max sampled
  |Δlogit|. Rollback to the previous checkpoint if distinct < 0.5× the L0 value or if LCB(η̂_t) ≤ 0 (D12.6 C2/C3).

### 4.5 Reach and economics (hypotheses (a), (c))
**R1 [D].** Sampling arm, n = ⌊B/c⌋ draws, Q = q(V). Pr[hit] = 1 − (1 − Q)ⁿ (T12.3(a)). If Pr[L2 hits in n′] ≥ 1 − ε
then Q_L2 ≥ ln(1/ε)/(n′ + ln(1/ε)). If Pr[control hits in 10n] ≤ δ then Q_c ≤ −ln(1 − δ)/(10n). Hence
Q_L2/Q_c ≥ 10·ln(1/ε)/(−ln(1 − δ)) · n/(n′ + ln(1/ε)); with n′ ≈ n this is 65.8 at (0.5, 0.1) and 135.1 at
(0.5, 0.05). Conversely, below this ratio no such separation exists for sampling arms. For adaptive arms Q is their
final-round mixture mass, and R1 bounds what the last round must achieve.
- **Reach of an arm at budget B:** Reach_ε(arm, B) = {s : Pr[τ_arm(s) ≤ B] ≥ 1 − ε} (D9.1's Y_B). Enumerative arms
  reach s iff rank(s)·c ≤ B.
- **What the LoRA must change in q:** raise q(V⁺(s)) by ≥ 4.19 nats over each control's value, on instances where
  the controls' mass is ≤ −ln(1 − δ)/(10n).
- **Prediction for Q1 and refutation.** If cumulative differential efficiency Σ_t(η_t^L2 − η_t^SGP)·ln(1/κ) stays below
  ln 2 after 5 rounds, Q1 fails against S-GP whatever the absolute gains.
**T9.3 [K+P+H].** N > E D/(μ_0 − μ_λ), μ_0 − μ_λ = ∫₀ᴮ(p_λ − p_0)db ≈ B·Δp/2 under a linear gap. D = 7,200 s, B = 600 s:
N > 240 at Δp = 0.1, 120 at 0.2, 60 at 0.4 (`break_even_N`). The campaign is sized at N = 200 (80 GATE + 120 T_req), so
training repays against 1× arms iff Δp ≥ 0.12. T9.3's hypothesis of identically distributed τ_i holds only within the
hash-split population; D is charged as D/N per instance. Against C-10×, T9.3 gives L2 nothing (the control has the
larger budget): only reach decides, and it needs the classical success curve to plateau between B and 10B. That
plateau is measured on TRAIN entries before the freeze; B is chosen there and nowhere else.

### 4.6 Arms
| arm | definition | isolates |
|---|---|---|
| L2 | improvement-operator LoRA, warm-started on TRAIN, on-policy elite-CE at test time, mixture λ = 0.25 | — |
| L0 | frozen base, same prompt without archive, i.i.d. sampling | the pretrained prior (T12.3(a) baseline) |
| L0-ICL | frozen base with the same archive context every round | weight updates vs in-context feedback |
| S-GP | symbolic learner with the same feedback: grammar-probability model re-estimated from elites, conditioned on bucketed instance features, plus mutation and crossover; fitted on TRAIN at the same cost D | neural vs symbolic learning (the K1/K2 lesson of phase 1) |
| S-lib | fixed shortest-first enumeration of the DSL with the same solver | enumeration reach |
| C-1× / C-10× | simulated annealing on raw block sets, same verifier, at B + D/N and at 10× that | structure vs raw search |
| L2-frozen, L2-sh (secondary) | warm-started adapter with no test-time update; warm start with shuffled instance labels | test-time learning; certified cross-instance information (C14.2 "sh") |

### 4.7 Why it could beat the controls, stated honestly
- vs L0 and L0-ICL: weight updates accumulate across rounds and instances; context holds a few programs.
- vs S-lib and C: check cost makes sweeps impossible (freeze test, §4.1); raw annealing does not scale to large
  C(v,k) (to be measured, not assumed).
- vs S-GP: this is the open question. Phase 1 says a good non-neural learner beats the LoRA in-family (K2 0.033 vs C1
  0.550) and that the LoRA's unique value is transfer to instances without matching keys (`SESSION_REPORT.md` §2,
  Track T). The design therefore puts the test where keys are missing: held-out entries, parametric programs,
  compositions never seen. If S-GP matches L2 there, the credit is symbolic and will be reported so.
- My prior [J]: Q1 SUPPORTED 15–25 %; an L2-credited discovery given Q1, 20–30 %.

### 4.8 Transfer and falsifiability (hypotheses (e), (f)), and the verdict on each starting hypothesis
- **T7.4 does not apply literally.** It transports equational derivations along a signature morphism with bridges
  (`work/blueprint.md` line 139). Our "transports" are combinatorial maps object → object between entries. We keep
  only T7.4's logical form (certified source + certified bridge ⇒ certified target) and do not rely on it: every
  derived object is re-verified directly. As C14.2 itself says, target validity is a theorem; only the effort gain is
  conjectural.
- **C14.2 is what the warm start tests.** Arm T = adapter trained on certified artifacts of TRAIN entries, evaluated on
  never-trained entries; arm 0 = frozen base; arm sh = same recipe with instance labels shuffled. Phase 2 supports
  transfer for a LoRA distilled from certified labels (+0.148, Pr 0.99, `SESSION_REPORT.md` §2b) and shows the
  shuffled control at baseline. Phase 7 asks the same on a family with open entries.
- **Conjectures tested.** C14.3 (first estimand, effort form) and C14.2. Refuting outcome: Q1 FALSIFIED (§2.1), i.e.
  for some control the win probability is significantly below 0.60; in particular L2 not ahead of L0 refutes the
  C14.3-type claim on this family, and L2 not ahead of L2-sh refutes the C14.2-type claim.

| hypothesis | verdict | where |
|---|---|---|
| (a) reach via T12.3 | confirmed and sharpened: 4.19-nat rule; coverage clause forces level sets | §0, §4.5 |
| (b) RL with ℓ_ret and P12.9 | sharpened: elite-CE is the REINFORCE/ℓ_V gradient; text-diversity bonus refuted (breaks P12.9); ℓ_ret refuted as reach protection (L5); T11.9 not applicable to sampling; T11.7 only for isolation | §4.3, §4.4 |
| (c) T9.3 break-even | confirmed against 1× arms (N > 120 at Δp = 0.2); gives nothing against C-10×, where only reach counts | §4.5 |
| (d) D6.9 L3 | operational with a disjoint observation set O; novelty is record-relative, weaker than the paper's CertNovel; LCB needed for attribution, not for utility | §2.3 |
| (e) T7.4 / C2 | T7.4 used in form only; C14.2 tested by the warm start with the "sh" control | §4.8 |
| (f) falsifiability | Q1 has a three-valued decision with an explicit FALSIFIED region; P1 below | §2.1, §4.9 |

### 4.9 One falsifiable quantitative prediction
**P1.** On GATE entries after 5 test-time rounds, pooled over entries, L2's fresh-proposal hit rate at r_ref(s) is
≥ 10× (2.30 nats) that of each of L0-ICL and S-GP, **and** L2 at budget B is strictly better than C-10× on ≥ 60 % of
discordant entries. P1 is refuted if the pooled ratio against either learner has a 95 % upper bound below 3×, or if
C-10× wins the majority. A ratio between 10× and 65.8× supports Q1 but predicts that Q2 credit will fail the 10×
audit (R1); only ≥ 65.8× predicts attributable discoveries.

## 5. Risks, kill criteria, abandonment

| # | risk | detection | action |
|---|---|---|---|
| K0 | Record check: < 250 eligible entries, or a 2026 sweep of the range | RUNBOOK step 3 | fall back to A2 ∪ A1 or C; re-score, log |
| K1 | Engine cannot instantiate within c_max on ≥ 80 % of synthetic parameters | unit tests, step 5 | shrink K_max; if eligible < 250, K0 |
| K2 | DSL space too small: S-lib sweeps it at 10× | freeze test of §4.1 | enlarge DSL before freeze; never after |
| G0 | Pilot on TRAIN: after 4 rounds L2's cumulative η̂ gain minus S-GP's < 1 nat, or L2 distinct < 0.5× L0 | step 7 | no Gate A for this design; research phase, design A2 |
| K3 | Gate A FALSIFIED or INCONCLUSIVE | §2.1 | research phase; at most 3 designs (charter §6) |
| K4 | Classical curve not saturated: p_C(10B) − p_C(B) large on TRAIN | step 7 | raise instance size inside the filter before freeze; else credit is expected to be classical: say so |
| K5 | Verifier or ledger defect, hint leak, training on GATE/T_req/O, early O-ledger read | tests, provenance | void affected runs, report |
| K6 | Candidate appears in a record source | claim-day check | relabel "independent re-derivation" |
| K7 | Throttling, spill, reboot | preflight, checkpoints | resume; budgets are counts, validity survives |

**The result that makes me abandon the design.** Two outcomes, either sufficient:
1. G0 fails twice (designs A1 and A2): the LoRA's ladder efficiency does not exceed the symbolic learner's by ≥ 1 nat
   in 4 rounds on training entries. By R1 an attributable discovery then needs an advantage the system has shown it
   cannot produce, and more budget does not help because the 10× audit scales with it.
2. Gate A shows S-GP or C-10× ahead of L2 (π_c < ½ significantly). Then the family's improvable entries belong to
   symbolic or classical search on this hardware, which is itself a reportable, quantified negative.

## 6. Addendum: what TTT-Discover actually does (read ~14:54, arXiv 2601.16175 v2), and what it changes here

Facts from the paper's abstract, §3.2–3.3 and Table 2:
- Objective: J_β(θ) = E_s[ln E_{a∼π_θ}[e^{β(s)R(s,a)}]], weights w = e^{βR}/E[e^{βR}], advantage
  A = w − 1 − λ·ln(π_θ/π_θ0). β(s) is set adaptively per state by a KL constraint. States are reused by a PUCT rule
  that scores a state by the **maximum** reward of its children.
- Schedule: LoRA rank 32, 50 steps, 512 rollouts per step (8 groups of 64 sharing a context), **one gradient step
  per batch, no off-policy steps**. Reward is 0 when validity checks fail.
- Scale: main results use gpt-oss-120b through a hosted training API, "a few hundred dollars per problem"; that is
  25,600 rollouts for one problem.
- Qwen3-8B variant (Table 2): Erdős minimum overlap 0.380932 against best human 0.380927 (not a record); first
  autocorrelation inequality 1.50525 and second 0.9472, which the paper reports as better than the 8B evolutionary
  baseline. So an 8B model with test-time training is competitive but did not set those records.

Consequences for this design:
1. **The objectives coincide in the limit [D].** For R = 1[a ∈ V]: ln E[e^{βR}] = ln(1 + (e^β − 1)·q_θ(V)) = β + ln q_θ(V)
   + o(1) as β → ∞. So TTT-Discover's entropic objective with an indicator reward is, up to a constant, ln q_θ(V), the
   quantity T12.3(a) ties to effort, and its gradient is identity L2. Top-κ elite-CE is the hard-threshold case. The
   plan may use the smooth form (weights e^{βr} on certified first-found values, β per instance from a KL budget)
   as long as weights are zero on uncertified outputs. The positive-only form stays the default because I7 forbids
   uncertified targets; TTT-Discover's "− 1" baseline pushes away from below-average samples, which I7 does not
   clearly allow.
2. **Freshness is confirmed as standard practice.** The default becomes **one pass per fresh batch** (was "≤ 2").
3. **Its KL term is a penalty inside the advantage**, the same role as D12.8's ℓ_ret. L5 still applies: it protects
   bulk behaviour, not rare sets, so the frozen-base mixture (L4) stays.
4. **New risk R-scale.** The published evidence is for per-problem training with 25,600 rollouts of a 120B model. Our
   default is 80 × 32 × 5 = 12,800 proposals shared by 80 instances, i.e. 160 per instance, with an 8B model. The
   amortised ladder is therefore **not** covered by that evidence; it rests on the lab's own phase 1–2 result that
   learning across instances works. G0 tests exactly this. If G0 fails, design A2 concentrates the budget: fewer
   instances (the hash-first 16 of GATE cannot be used for Q1 power, so A2 would need its own pre-registered gate).
5. **Their problems have continuous rewards; ours are integers with many ties.** Ties make top-κ sets large and η̂
   noisy. The pilot must report the tie structure; ties are broken by first-certification time only.

**What "no design on this hardware" would mean, precisely.** Not that the LoRA cannot learn (phase 1 shows it can),
but that max over feasible designs of Σ_t(η_t^L2 − η_t^sym)·ln(1/κ) < 4.19 nats within the rounds the budget allows:
5–8 rounds need a sustained differential efficiency of 0.25–0.40 (`ladder_efficiency_needed`). Three failed designs
would be evidence for that statement, not proof.
