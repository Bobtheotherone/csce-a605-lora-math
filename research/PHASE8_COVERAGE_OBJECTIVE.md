# The LoRA's objective: certified coverage per charged cost

Session of 2026-11-22. Clock reads of this session: 02:42:34 (start), 03:08:43 (before this file was written).
Request: an objective for the LoRA (the quantity training increases and sampling follows) with theorems for the cost
bound (spec 5) and for the separation from per-node and nearest-neighbour rankers (spec 6), for an objective of the
shape

    maximise  E_{p ~ q_θ(·|L)} [ Σ_{e open} 1[M_p ⊨ e, e ∉ Cl(L ∪ record)] · novelty(p) / cost(p) ]   s.t.  H(q_θ) ≥ H₀.

Proof status labels: **[K]** kernel-checked in `proofs/phase8/CoverageObjective.lean` (theorem name given);
**[P]** proved on paper in this file; **[H]** hypothesis, with its test; **[M]** measured elsewhere (file named).
No run was made for this file. Nothing here touches a target instance.

Lean record (clock 03:20:02): `lake env lean` from `C:\Users\dimen\mdtools\lean\MDProofs`, Lean 4.35.0 with Mathlib,
exit 0 in 18 s; 42 theorems; no `sorry`, `admit` or `native_decide`; the 20 printed axiom lists are all
`[propext, Classical.choice, Quot.sound]`; sha256 of the file
`41164E92067108C2BCBC3C5BEC2E51D440CA012F4B4F9CCD248BCC0810AABB3E`.
Error guard, not a proof: `runs8/objective/check_c4.py` enumerates small cases of C1, C2 and C4 exactly
(output `runs8/objective/check_c4.txt`); every bound holds, and C4(i) is attained at k = 3 and k = 6 for the
running-parity family.

---

## 0. Result in six lines

    (EQ)   𝒥(θ) = E[Y] / E[C]
                = Σ_u w(u) · ( 1 − Π_L (1 − Q_u(L;θ))^{N_L} )  /  ( C₀ + Σ_L N_L · c̄_L )

    Q_u(L;θ) = q_θ( S_u(L) | L )     mass the adapter puts, under prompt L, on proposals certified to earn unit u.

- Numerator = expected weighted number of DISTINCT certified discovery units of the run. Identity, not a bound [K].
- Spec 5: checks per discovery = N / U_N, and (1 − 1/e)·min(1, N·Q) ≤ 1 − (1−Q)^N ≤ min(1, N·Q) [K]; with costs,
  enumeration by mass per cost pays at most c(a)(1 − q(V))/q(a) before the first valid object [K].
- Spec 7: the entropy constraint is not needed and is wrong as stated (2.2); the objective's optimum is unique and
  spread over units [P], and distinct units ≥ N·Q̄/2 while N ≤ 1 + e^{H₂}/Q̄ [K for the inequality used].
- Spec 6: every per-node ranker is a linear order on the cube; rank(m) ≥ 2^{k(m)}, and two masks at Hamming
  distance d have rank(m) + rank(m') ≥ 2^d + 1 [K]. On an explicit composition family, r-local per-node rankers
  have mean valid mass ≤ 2^{−⌊k/(4r+3)⌋} [P; the one-block step K] and retrieval succeeds with probability
  ≤ |T|·2^{−(k−1)} [P], while every maximiser of (EQ) in the sequential class is exact on all a^k laws from
  a(a+1)/2 certified rows [K for two draws: `chain_generalises`; P for N > 2].
- Spec 10 is NOT obtained by proof. It is reduced to one measurable number (section 8). In the mask format the
  registered credit is exactly zero (Theorem 0).

---

## 1. Objects (every term is a checker output or a frozen table)

    𝓔            frozen open list (duality classes);  ℛ ⊆ 𝓔  record at freeze (public record ∪ lab ledger)
    𝒪            proposals: finite programs of the grammar (clause sets of any length, rewrite-rule sets)
    Masks(L) ⊂ 𝒪,  |Masks(L)| = 2^{n(L)+1}
    χ(p,e) ∈ {0,1}   exact checker (check_law / completion + normal forms / Lean replay);  χ = 1 ⇒ M_p ⊨ e
    e' → e       e is a substitution instance of e', or follows from e' alone in ≤ k₀ rewriting steps (k₀ frozen)
    ⪯            reflexive–transitive closure of ←  ;   ↓A = { e : ∃ a ∈ A, e ⪯ a }
                 soundness:  M ⊨ e',  e ⪯ e'  ⇒  M ⊨ e
    MH(e) ∈ {0,1}    1 iff every mask program of e carries a verified refutation (C2, tier A)
    w(e) = 1 + ν·MH(e),  ν ≥ 0 frozen
    S(p) = { e ∈ 𝓔 : χ(p,e) = 1 }
    𝒢_L(p) = max_⪯ ( S(p) ∖ ↓(ℛ ∪ {L}) )            units earned beyond the home law
    h_L(p) = 1[ L ∈ S(p) ∖ ↓ℛ ]                      the home unit
    r_L(p) = α·w(L)·h_L(p) + Σ_{u ∈ 𝒢_L(p)} w(u),     α ∈ {0,1}
    c(p) > 0     κ·(GPU-s of generation) + CPU-s of χ on L + CPU-s of the ledger scan      (I6)
    S_u(L) = { p : u ∈ 𝒢_L(p) }  (and p ∈ S_{[L]}(L) iff h_L(p) = 1 when α = 1)

**Lemma 1.1 (the count is the generating number) [P].** For finite A ⊆ 𝓔,

    # max_⪯(A)  =  min{ |G| : G ⊆ A,  A ⊆ ↓G }        (maximal elements counted as ⪯-classes).

*Proof.* A maximal element a lies below g ∈ G only if g is ⪯-equivalent to a, so G meets every maximal class:
|G| ≥ #max. One representative per maximal class generates A, because in a finite preorder every element lies
below a maximal one. ∎

---

## 2. Five defects of the literal shape

**2.1 The expectation of the ratio is not the yield per cost [K: `expected_ratio_misranks`].**

    A:  r = 1 w.p. 1/10, c = 1.                     E[r/c] = 1/10,   E r / E c = 1/10
    B:  (r,c) = (1, 1/100) w.p. 1/100, else (0, 100).   E[r/c] = 1,      E r / E c = (1/100)/(1/10000 + 99) < 1/9000

E[r/c] prefers B; A yields more than 900 times as many discoveries per unit of charged cost.
What the system pays is the ratio of expectations [P]: for i.i.d. proposals, s = q(V) > 0, τ = first index with r > 0,

    E Σ_{i≤τ} c_i = Σ_{i≥1} E[c_i · 1{τ ≥ i}] = Σ_{i≥1} E[c] · (1−s)^{i−1} = E[c]/s
    E Σ_{i≤τ} r_i = E[r]/s
    ⇒ charged cost per unit of certified reward = E[c] / E[r].

({τ ≥ i} depends on draws 1..i−1 only, hence is independent of draw i.)

**2.2 Shannon entropy of the proposal strings is not certified diversity [P].** Let p₁,…,p_K be K ≥ e^{H₀}
syntactic variants of one program (premise orders, variable names), all with the same S(p). q uniform on them:

    H(q) = ln K ≥ H₀,    E_q[r] maximal,    distinct units in N draws = distinct units of one draw, for every N.

The constraint H ≥ H₀ is met with no diversity of certified outcomes. Entropy must be taken over units (5.4).

**2.3 Counting every non-closure entry counts one discovery many times.** If e₂ ≺ e₁ and both lie outside ↓L, the
sum Σ_e 1[…] counts 2. [M] D3: 1,678 pairs in 750 classes, all by instance closure. Repair: max_⪯ (Lemma 1.1).

**2.4 With α = 0 the mask archive carries no signal.** [M] D3: check_law accepted 0 of 3,367 non-instance
survivors. Then r_L ≡ 0 on every archive row, so ∇_θ E[r] = Σ_p r(p) ∇q_θ(p) = 0. The home term (α = 1) or a format
with certifiable cross-settlement (term models, `openled9`) is required.

**2.5 An enumerable format earns no credit (the proof behind spec 8) [P].**

**Theorem 0.** Let 𝒪₀(L) be finite, the checker deterministic with a common per-check cap c̄, and let a control
enumerate 𝒪₀(L) with budget B ≥ |𝒪₀(L)|·c̄. Then the control settles L iff V(L) ∩ 𝒪₀(L) ≠ ∅. Hence every proposer
supported in 𝒪₀(L) has "settled by the LoRA and by no control" = ∅.

*Numbers [M: E1 §2, E2 §5.3].* Set D: n ≤ 6, |Masks| ≤ 128, cap 4 CPU-s: 512 cs < b = 972.8 cs, already at 1×.
Targets with n ≤ 9: 1,024 × 4 = 4,096 cs < 10·b = 9,728 cs. So in the mask format the registered LoRA-only count
is 0 for every objective.

---

## 3. The equation

Run: prompts L ∈ 𝓛_run, N_L independent draws p_{L,1..N_L} ~ q_θ(·|L), independent across prompts.

    Y = Σ_u w(u) · 1[ ∃ L, i :  p_{L,i} ∈ S_u(L) ]           certified weighted count of distinct units
    C = C₀ + Σ_L Σ_i c(p_{L,i})                              C₀ = κ·T_train + C_data

    (EQ)   𝒥(θ) = E Y / E C = Σ_u w(u) ( 1 − Π_L (1 − Q_u(L;θ))^{N_L} )  /  ( C₀ + Σ_L N_L c̄_L(θ) ).

- N = 1, one prompt, C₀ = 0:  𝒥 = E_q[r_L] / E_q[c]. This is the literal shape with repairs 2.1 and 2.3.
- Training form: certified subsets Ŝ_u(L) ⊆ S_u(L) give Q̂ ≤ Q, and the numerator is non-decreasing in every Q, so
  training raises a certified lower bound of E Y. No uncertified object enters.
- Gradient (m_u = Π_L (1 − Q_u(L))^{N_L} the miss probability):

      ∇_θ E Y = Σ_u w(u) · m_u · Σ_L  N_L/(1 − Q_u(L)) · Σ_{p ∈ S_u(L)} q_θ(p|L) · ∇_θ ln q_θ(p|L).

  Every coefficient is ≥ 0 and only certified p appear (A3, I7).
- One prompt, one unit, f_N(Q) = 1 − (1−Q)^N:

      ∇ f_N(Q) = ω_N(Q) · ∇ ln Q,     ω_N(Q) = N·Q·(1−Q)^{N−1} = P(exactly one of N draws hits).

  The SET gradient ∇ ln Q, weighted by the probability that the law is pivotal at budget N. ω_N is largest at
  Q = 1/N, tends to 0 for solved laws (Q → 1) and for hopeless ones (Q → 0).

**Identity 3.1 (SET is a mixture over all budgets) [P].** For Q ∈ (0,1]:

    ln Q = − Σ_{N ≥ 1} (1−Q)^N / N.

*Proof.* x = 1 − Q ∈ [0,1). Σ_{n=1}^{B} x^n/n = ∫₀^x Σ_{n=0}^{B−1} u^n du = ∫₀^x (1 − u^B)/(1 − u) du
= −ln(1−x) − ∫₀^x u^B/(1−u) du, and 0 ≤ ∫₀^x u^B/(1−u) du ≤ x^{B+1}/((B+1)(1−x)) → 0. ∎

So −ln q(V) = Σ_N (1/N)·P(no valid object in N draws): SET weights budget N by 1/N for every N up to infinity,
including budgets the ledger never grants. (EQ) keeps the one budget that is charged.

---

## 4. Theorem A: cost (spec 5)

One prompt, N draws, Q_u = q(S_u), U_N := E Y.

**A1 (yield identity) [K: `hit_weight`, `expected_yield`].**

    P(some of N draws lies in S) = 1 − (1 − q(S))^N
    U_N = Σ_u w(u) · ( 1 − (1 − Q_u)^N )          for any weights, hit sets may overlap.

*Proof.* Σ over N-tuples of Π q = (Σ q)^N; the tuples that miss S weigh (Σ_{a∉S} q(a))^N; linearity over u. ∎
For several prompts the miss events multiply across prompts, which gives the numerator of (EQ).

**A2 (sandwich) [K: `hit_le_linear`, `hit_sandwich_lower`].** For x ∈ [0,1], N ≥ 0:

    (1 − e^{−1}) · min(1, N x)  ≤  1 − (1−x)^N  ≤  min(1, N x).

*Proof.* Upper: Bernoulli (1−x)^N ≥ 1 − N x. Lower: (1−x)^N ≤ e^{−Nx}; y ↦ 1 − e^{−y} is concave with value 0 at 0,
so it lies above its chord on [0,1] and above 1 − e^{−1} on [1,∞). ∎

    ⇒  checks per weighted discovery = N / U_N ∈ [1, e/(e−1)] · N / Σ_u w(u)·min(1, N·Q_u).

**A3 (monotone, anytime) [P].** U_N is non-decreasing in every Q_u. U_{N+1} − U_N = Σ_u w(u) Q_u (1−Q_u)^N is
non-increasing in N, so U_N/N is non-increasing and U_n ≥ (n/N)·U_N for n ≤ N. A proposer with larger hit masses
needs fewer checks per discovery at every budget.

**A4 (charged cost to a given unit) [P].** By the computation of 2.1 with s = Q_u:

    E[ charged cost until unit u is earned ] = c̄ / Q_u,        E[ draws ] = 1/Q_u.

**A5 (enumeration with costs; EffortSharp with a ledger) [K: `cost_Jc_le`, `prefix_cost_le`,
`prefix_cost_sharp`].** Enumerate distinct candidates by non-increasing q/c. For every valid a in the list,

    Σ { c(p) : p checked before the first valid candidate }  ≤  c(a) · (1 − q(V)) / q(a).

*Proof.* Such p are invalid and precede a, so q(a)·c(p) ≤ q(p)·c(a). Sum over p ∉ V: Σ c(p) ≤ (c(a)/q(a))·Σ_{p∉V} q(p)
≤ c(a)(1 − q(V))/q(a). ∎

With a* the first valid candidate and M = max_V q/c = q(a*)/c(a*):

    total charged cost ≤ c(a*)·( 1 + (1 − q(V))/q(a*) ) = c(a*) + (1 − q(V))/M ≤ 1/M.

c ≡ 1 gives rank ≤ 1 + (1 − q(V))/max_V q, the bound of `EffortSharp.lean`.
*The literal score W = E_q[1_V/c] = Σ_{a∈V} q(a)/c(a) satisfies M ≤ W ≤ |V|·M, so cost ≤ |V|/W; the factor |V| is
necessary:* K valid objects of mass 1/(2K) − δ and K invalid ones of mass 1/(2K) + δ, c ≡ 1: W ≈ 1/2, cost = K + 1.

**A6 (the gain after every charge) [P].** Events on a law: A = LoRA settles it within its draws, S₀ ⊆ S₁ =
symbolic search settles it within B₀, respectively B₀ + b (b the LoRA's charged cost on that law).

    Δ_sys = P(A ∪ S₀) − P(S₁) = P(A ∖ S₁) − P(S₁ ∖ (A ∪ S₀)).

The system with the adapter is ahead at equal total cost iff the laws only the adapter settles outnumber the laws
that the same cost-seconds of symbolic search would have added.

---

## 5. Theorem B: diversity is derived, not imposed (spec 7)

**B1 (the first-hit objective only sharpens) [P].** Tabular softmax q = softmax(z), ℓ = ln q(V):

    ∂ℓ/∂z_a = q_a·(1[a ∈ V]/q(V) − 1).
    Under ż = ∇ℓ, for a, b ∈ V:   d/dt ln(q_a/q_b) = ż_a − ż_b = (q_a − q_b)·(1 − q(V))/q(V).

The sign is that of q_a − q_b: the larger valid object gains on the smaller one, always. The set of maximisers is
the whole face {q(V) = 1}, point masses included. [M] E1: mean of max_V q / q(V) = 0.96.

**B2 (the coverage optimum is unique and spread) [P; K for two units: `two_point_cover`, `two_point_cover_eq`,
`two_point_cover_general`].** K units with pairwise disjoint hit sets, equal weights, N ≥ 2. For every q:

    Σ_u f_N(Q_u) ≤ K·f_N( (Σ_u Q_u)/K ) ≤ K·( 1 − (1 − 1/K)^N ),    equality iff Q_u = 1/K for all u.

*Proof.* f_N'' = −N(N−1)(1−x)^{N−2} < 0 on [0,1): Jensen, with equality iff all Q_u are equal; f_N is strictly
increasing and Σ Q_u ≤ 1. ∎
General weights: Q_u = ( 1 − (λ/(N w(u)))^{1/(N−1)} )₊, λ fixed by Σ_u Q_u = 1: every unit with N·w(u) > λ receives
mass. Mass moved between proposals of one hit set changes nothing: the objective is blind to syntactic variants,
which is exactly what Shannon entropy rewards.

**B3 (distinct certified units per draw) [K: `hit_ge_bonferroni`].** 1 − (1−x)^N ≥ N x − (N(N−1)/2)·x². Summing
(unit weights), with Q̄ = Σ_u Q_u and H₂ = −ln Σ_u (Q_u/Q̄)² (collision entropy of the certified-unit distribution):

    U_N ≥ N·Q̄ − (N(N−1)/2)·Q̄²·e^{−H₂} = N·Q̄·( 1 − (N−1)·Q̄·e^{−H₂}/2 )
    ⇒  U_N ≥ N·Q̄/2     for every N ≤ 1 + e^{H₂}/Q̄.

**B4 (the constraint, corrected).** "H ≥ H₀" must read "H₂ of the certified-unit distribution ≥ H₀". Then B3 gives
at least half of the ideal linear yield up to N = 1 + e^{H₀}/Q̄ draws. H₂ is measurable: Σ_u Q_u² is the probability
that two independent draws earn the same unit. By B2 the maximiser of (EQ) has the largest H₂ available, so the
constraint is implied.

---

## 6. Theorem C: separation (spec 6)

**C0 (per-node = linear order) [K: `log_product_measure`].** A per-node ranker is any map
L ↦ (p_i(L))_{i ≤ n} ∈ (0,1)^n with q(m|L) = Π_i p_i^{m_i}(1−p_i)^{1−m_i} (LOGREG: p_i = σ(⟨w, φ_i(L)⟩), 40 features).

    ln q(m|L) = Σ_i ln(1 − p_i) + Σ_i a_i m_i,      a_i = ln( p_i/(1 − p_i) ).

Its enumeration order is the order of the linear score s_a(m) = ⟨a(L), m⟩. Any features, any weights.

**C1 (Hamming ball) [K: `hamming_ball`, `strictly_above_ge`].** k(m) = #{ i : m_i is the strictly less likely
value }. Then

    #{ m' : s(m') ≥ s(m) } ≥ 2^{k(m)},      #{ m' : s(m') > s(m) } ≥ 2^{k(m)} − 1.

*Proof.* Flipping any subset of the k(m) disfavoured coordinates to the favoured value adds Σ|a_i| ≥ 0 (> 0 for a
non-empty subset); the 2^{k(m)} masks obtained are distinct. ∎
So rank(m) ≥ 2^{k(m)}: the first T proposals of every per-node ranker lie within ⌊log₂ T⌋ flips of its mode.

**C2 (reversal) [K: `reversal_count`, `product_reversal`, `product_reversal_strict`, `subcube_reversal`,
`far_pair_rank`].** Let m, m' differ exactly on D, |D| = d, and Q = {m'' : m'' = m off D}. The flip of D maps Q to Q and s(m'') + s(flip m'') is constant on Q, so

    #{Q : s > s(m)} + #{Q : s > s(m')} + #{Q : s = s(m)} = 2^d.

Hence, in every enumeration consistent with s,

    rank(m) + rank(m') ≥ 2^d + 2 − #{Q : s = s(m)},     and  = 2^d + 1 within Q when there are no ties.

With ties broken uniformly at random, E rank(m) + E rank(m') ≥ 2^d + 1.

**C3 (two far candidates) [P].** If the valid mask is m or m' with probability 1/2 each (d_H = d), every per-node
ranker needs on average ≥ (2^d + 1)/2 checks; the two-point proposer ½δ_m + ½δ_{m'} needs 3/2. With K candidates
pairwise at distance ≥ d, at most one of them has rank ≤ 2^{d−1}. For two laws given the same logits,
rank(L) + rank(L') ≥ 2^{d(V(L),V(L'))} + 1.

**C4 (a composition family) [(i): P, one-block step K: `hidden_coin`; (ii): P; (iii): K for N = 2:
`two_point_cover_eq`, `ar_identify`, `cells_of_paths`, `chain_generalises`; P for N > 2].**

    Alphabet A, |A| = a.   Law = word c ∈ A^k.   Coupling table J: A×A → {0,1}.
    V(c) = { t ∈ {0,1}^k :  t_j ⊕ t_{j−1} = J(c_{j−1}, c_j),  j = 2..k } = { t⁰(c), t¹(c) },   t¹ = complement of t⁰.
    (M)  for all x, z:  y ↦ J(x,y) ⊕ J(y,z) is balanced.      (B)  for all x:  y ↦ J(x,y) is balanced.
    Example: A = {0,1,2,3},  J(x,y) = ⌊y/2⌋ ⊕ (x mod 2)(y mod 2).     Minimal: A = {0,1}, J(x,y) = y  (running parity).
    c uniform on A^k.

*(i) r-local per-node rankers.* q(t|c) = Π_j p_j( t_j | c_{j−r..j+r} ), the p_j arbitrary (any model on these
features, positions allowed). Under (M):

    E_c[ q(V(c)|c) ] ≤ 2^{−⌊k/(4r+3)⌋},     hit@1 ≤ 2^{−⌊k/(4r+3)⌋},     E_c[ draws to a valid mask ] ≥ 2^{⌊k/(4r+3)⌋}.

*Proof.* Cut [1,k] into ⌊k/(4r+3)⌋ blocks of length 4r+3. In a block take u, the hidden position h = u+r+1 and
v = u+2r+2, with both windows inside the block and h in neither. For t ∈ V(c): t_u ⊕ t_v = ⊕_{i=u+1}^{v} J(c_{i−1},c_i)
=: Π(c), which contains J(c_{h−1},c_h) ⊕ J(c_h,c_{h+1}). Fix every letter of the block except y = c_h. Then (t_u, t_v)
has a fixed law, e₀ = P(t_u ⊕ t_v = 0), and by (M) Π(c) is a fair bit as y varies:
P(t_u ⊕ t_v = Π) = ½e₀ + ½(1 − e₀) = ½. Blocks are disjoint, c is a product measure and q(·|c) is a product measure
with block-local factors, so the block events are independent; V(c) lies in their intersection. hit@1 is the case of
a deterministic p_j. The last claim is Jensen for 1/x. ∎
Without (M): replace ½ by γ = max_{x,z} max(β_{xz}, 1 − β_{xz}), β_{xz} = fraction of y with J(x,y) ⊕ J(y,z) = 0.

*(ii) Nearest-neighbour rankers.* Proposals on c are masks of training words (any metric, any number of
neighbours): P_T = ∪_{c'∈T} V(c'). V(c) ∩ P_T ≠ ∅ iff the coupling string κ(c) = (J(c_{j−1},c_j))_j equals κ(c') for
some c' ∈ T. Under (B), κ(c) is uniform on {0,1}^{k−1} (each J(c_{j−1},c_j) is a fair bit given the past), so

    P_c( retrieval can succeed at any budget ) ≤ |T| · 2^{−(k−1)}.

*(iii) The sequential class with objective (EQ).* 𝒫_AR: q(t|c) = π(t_1)·Π_{j=2}^{k} K(t_j | t_{j−1}, c_{j−1}, c_j),
shared table K, 2a² + 1 parameters. Training set T with both certified objects per word, units = distinct certified
objects, N ≥ 2:

    U_N(π,K) = Σ_{c∈T} [ f_N(q(t⁰(c)|c)) + f_N(q(t¹(c)|c)) ]  ≤  2|T|·(1 − 2^{−N}),

with equality iff q(t⁰(c)|c) = q(t¹(c)|c) = ½ for every c ∈ T (B2). Then q(t^b|c) ≤ π(t^b_1) forces π = (½,½) and
every factor K(t^b_j | t^b_{j−1}, c_{j−1}, c_j) = 1; since t⁰_{j−1} ≠ t¹_{j−1}, BOTH cells (0,c_{j−1},c_j) and
(1,c_{j−1},c_j) are fixed to the true rule. Therefore:

    if every ordered pair (x,y) ∈ A² occurs as (c_{j−1},c_j) in T, the maximiser is unique, and for EVERY c ∈ A^k
    q(·|c) = ½δ_{t⁰(c)} + ½δ_{t¹(c)}:  first valid at rank 1, both certified objects by rank 2.

a(a+1)/2 words suffice (x y x y … covers (x,y) and (y,x); x x … covers (x,x)); ⌈a²/(k−1)⌉ are necessary.
*The objective matters:* the first-hit objective ln q(V(c)|c) has maximisers that fail on unseen words. A = {0,1},
J(x,y) = y, k = 3, T = {000, 011, 110} covers all four pairs; π = δ₀ with K correct on the cells reached from
t_1 = 0 has q(V|c) = 1 on T, leaves cell (t_{j−1}, c_{j−1}, c_j) = (0,1,0) free, and can put q(V|c) = 0 on c = 100.
(EQ) excludes it because it pays for the second object.

a = 20, k = 30: 20^30 laws, 210 certified rows; 1-local per-node rankers: mean valid mass ≤ 2^{−4};
0-local: ≤ 2^{−10}; retrieval: ≤ 210·2^{−29}.

**C5 (support) [P].** Per-node rankers live on Masks(L); retrieval lives on the transfers of training objects. On
a unit with MH(u) = 1 their yield is 0 at every budget. The weight w = 1 + ν pays exactly for those units (spec 4).

**C6 (what no theorem can give) [P].** For a finite family and any proposer q*, the lookup table c ↦ q*(·|c) is a
"simple model" with the same yield. Every separation is relative to a named class. The classes of spec 6 (per-node,
nearest-neighbour) are separated above. The next class, a tabular sequential model with features
(t_{j−1}, c_{j−1}, c_j), solves family C4 as well: it must be added to the registered controls ("AR-LOGREG"). The
adapter earns credit over it only where the pieces and their interactions are not given as features.

**Why the real domain may contain such structure [M: F1 Theorem 4, not a proof here].** A mask is valid when it
contains every node that can fire under it (canfire_k(M) ⊆ M), and the head depends on the whole mask: bits are
coupled through the head. Multi-clause validity is a covering condition between clauses (F1 §13, C1). Whether hard
laws are coupled in the sense of C4 is hypothesis H_dom.

---

## 7. What it changes in the LoRA (training script unchanged)

The gradient of (EQ) is a non-negative combination of ∇ ln q_θ(p|L) over certified rows, so it is realised by the
row-sampling distribution alone. Round t, adapter θ_t:

    ρ_t(L,p) ∝ Σ_{u : p ∈ Ŝ_u(L)} w(u) · m̂_u · N_L/(1 − Q̂_u(L)) · q_{θ_t}(p|L),
    E_{(L,p)~ρ_t}[ ∇ ln q_θ(p|L) ]  ∥  ∇_θ E Y   at θ = θ_t.

Home units only: ρ_t(L,p) ∝ w(L)·N·(1 − Q̂_L)^{N−1}·q_{θ_t}(p|L), Q̂_L = Σ_{p ∈ Ŝ(L)} e^{−loss_t(L,p)} from one scoring pass.
Rows of laws solved in one draw leave the file; laws near Q = 1/N dominate; units with MH = 1 weigh 1 + ν.
Target text = the program in the full grammar (clause sets, rule sets), never mask bits (Theorem 0).
Allocation of draws at budget B: next draw to the law with the largest Σ_u w(u)·m_u·Q_u(L) / c̄_L.

---

## 8. The registered test (specs 9, 10): what has to be true

Set D, n = 253. D_c = laws no control settles (fixed by the control runs). X = LoRA-only laws.

    E X = Σ_{L ∈ D_c} f_N(Q_L) ≤ |D_c| · f_N(Q̄_c)          (Jensen; Q̄_c = mean valid mass on D_c)
    E X ≥ 31  ⇒  Q̄_c ≥ 1 − (1 − 31/|D_c|)^{1/N}.

[M] E2: symbolic search settles 16 of 66 at the default budget, so |D_c| ≤ 192, less at 10×. Thresholds at
|D_c| = 192:

    N = 4:  Q̄_c ≥ 0.043        N = 16:  ≥ 0.011        N = 64:  ≥ 0.0027       (generation cost grows with N)

- Mask format: X = 0 (Theorem 0).
- Any format: the bar is unreachable in expectation unless the adapter puts, on the laws where every control
  fails, a mean certified mass above the threshold. This number is measurable on held-out development laws before
  any registered run.
- Spec 9: Δ_sys > 0 iff P(A ∖ S₁) > P(S₁ ∖ (A ∪ S₀)) (A6).

---

## 9. Predictions, written before any run

**P30 (theorems; a run can only expose an implementation error).** Family C4 with A = {0,1,2,3},
J(x,y) = ⌊y/2⌋ ⊕ (x mod 2)(y mod 2), k = 24, 32 random training words:
per-node logistic control with features (j, c_{j−1}, c_j, c_{j+1}): mean valid mass on held-out words ≤ 0.125;
retrieval: 0 held-out words settled (probability per word ≤ 32·2^{−23}).

**P31 (hypothesis H_AR).** The adapter (smallest model first), trained on those 32 rows with the sampling rule of
section 7 (both objects per word, N = 4): on 500 held-out words, a valid mask within 2 distinct proposals on ≥ 90 %;
both objects within 4 on ≥ 80 %. Tabular AR-LOGREG: ≥ 95 %.
*Refuted* if the adapter is below 50 % at 2 proposals: then composition of certified pieces is not available to the
adapter at this data size, and no claim of spec 6 for the adapter may be made.

**P32 (mask format, registered test).** LoRA-only laws on D: exactly 0. *Refuted* by one mask-format LoRA-only law
under E2's rule (it would mean a control did not enumerate the masks within its budget).

**P33 (kill test for any registered run).** A format beyond masks goes to the registered test only if, on held-out
development laws where every control fails, the certified fraction within N = 4 draws has a 95 % lower bound above
31/192 = 0.16. No prediction of ≥ 31 is made before that number exists.

---

## 10. Specs

| spec | status |
|---|---|
| 1 certified only | by construction: χ, ⪯, ℛ, MH, c are checker outputs or frozen tables; gradient over certified rows only |
| 2 the valid set | (EQ) depends on q only through hit-set masses Q_u |
| 3 serendipity exact | max_⪯ outside ↓(ℛ ∪ {L}); Lemma 1.1 [P] |
| 4 novelty checkable | w = 1 + ν·MH; C5 shows these are the units no mask ranker can earn |
| 5 cost bound | A1–A5 [K], A3, A4, A6 [P] |
| 6 beyond simple models | C0–C2 [K], C4(iii) [K, N = 2], C3, C4(i)(ii), C5 [P]; limits in C6; adapter side is H_AR (P31) |
| 7 diversity | B1–B4; collision entropy of certified units replaces H₀ |
| 8 output space | Theorem 0: masks give zero credit; target text is the full grammar |
| 9 ledger | E C in the denominator; A6 |
| 10 credit test | NOT proved; reduced to Q̄_c ≥ 0.043 at N = 4 (section 8) |
| 11 where search fails | ω_N weights; units with MH = 1; D_c in section 8 |
| 12 learnable | C4(iii): a(a+1)/2 rows for a² interaction cells; real-domain count unknown |
| 13 firewall | closure table and MH are computed from law texts and frozen; training on development laws |
| 14 falsifiable | P30–P33 |
| 15 proved | `proofs/phase8/CoverageObjective.lean` (see its header); the rest [P] above |
| 16 inside the system | proposer proposes, χ accepts, Level-3 ledger defines S_u(L); script unchanged (section 7) |

## 11. Not proved

- That a LoRA on Qwen realises the sequential class (H_AR): P31.
- That hard-tier laws have C4-type coupling (H_dom): no test designed yet beyond P33.
- Any transfer of Q from development laws to targets.
- C4(i) is not tight: for r = 0 and the running-parity family the true mean valid mass is about 2^{−k/2}.
