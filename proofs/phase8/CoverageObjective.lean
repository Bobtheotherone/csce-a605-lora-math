import Mathlib

/-!
# The certified-coverage objective: cost and separation theorems (lab phase 8, 2026-11-22)

Statements of `research/PHASE8_COVERAGE_OBJECTIVE.md` that are checked here.

Objective.  A unit `u` (an open entry modulo trivial closure) has a certified hit set `S u` of proposals and a
weight `w u`.  With `Q u = q (S u)` the mass the proposer puts on the hit set, the expected weighted number of
distinct units certified by `N` independent draws is `∑ u, w u * (1 - (1 - Q u)^N)`.

A. Cost (spec 5)
* `tuples_weight`, `miss_weight`, `hit_weight` : `P(some of N draws lands in S) = 1 - (1 - q S)^N`
* `expected_yield`       : the yield identity, for any weights and any (overlapping) hit sets
* `hit_le_linear`        : `1 - (1-x)^N ≤ N x`
* `hit_ge_exp`           : `1 - e^{-N x} ≤ 1 - (1-x)^N`
* `hit_sandwich_lower`   : `(1 - e^{-1}) min(1, N x) ≤ 1 - (1-x)^N`
* `hit_ge_bonferroni`    : `N x - (N (N-1)/2) x^2 ≤ 1 - (1-x)^N`   (distinct units per draw, spec 7)
* `cost_Jc_le`, `prefix_cost_le`, `prefix_cost_sharp` : enumeration by non-increasing mass per cost; the charged
  cost of every check before the first valid candidate is at most `c a0 (1 - q V) / q a0`.  With `c = 1` this is
  `EffortSharp.first_valid_rank_sharp`.

B. Separation (spec 6): what every per-node (product-form) ranker must do
* `log_product_measure`  : the order of a product measure is the order of a linear score `∑ a i [m i]`
* `hamming_ball`, `strictly_above_ge` : a mask with `k` strictly disfavoured coordinates has at least `2^k`
  masks at or above it and at least `2^k - 1` strictly above it
* `reversal_count`, `product_reversal`, `product_reversal_strict` : complementary masks have reversed ranks;
  without ties `rank m + rank (not m) = 2^d + 1`
* `subcube_reversal`, `far_pair_rank` : two masks that differ exactly on `D` satisfy
  `rank m + rank m' ≥ 2^|D| + 1` (no tie with `m` inside the subcube)

C. The composition family: algebraic core of the uniqueness proof
* `two_point_cover`, `two_point_cover_eq` : with two certified objects per law, the coverage value is maximal
  only at mass 1/2 on each
* `prod_eq_one_of_le_one`, `ar_identify` : mass 1/2 on both objects forces the uniform start and every transition
  cell on both paths
* `cells_of_paths`, `pathFrom_eq_one_of_cells`, `chain_generalises` : a sequential proposer that reaches the
  maximal two-draw coverage on training words containing every ordered letter pair puts mass exactly 1/2 on
  each of the two certified objects of EVERY word over the alphabet
* `hidden_coin` : the one-block step of the lower bound for per-node rankers (probability exactly 1/2)

Not checked here (proved on paper in the research file): the product over independent blocks that turns
`hidden_coin` into `2^{-⌊k/(4r+3)⌋}`, the retrieval count, the optimum for general weights and `N > 2`.

D. A counterexample
* `expected_ratio_misranks` : `E[r/c]` and `E r / E c` rank two proposers in opposite order
-/

open Finset

namespace MDLab.Coverage

/-! ## A1. The yield identity -/

section Yield

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Total weight of all `N`-tuples of independent draws. -/
theorem tuples_weight (q : α → ℝ) (N : ℕ) :
    ∑ x : Fin N → α, ∏ i, q (x i) = (∑ a, q a) ^ N := by
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset α)) (fun _ a => q a)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp

/-- Weight of the `N`-tuples that miss `S` entirely. -/
theorem miss_weight (q : α → ℝ) (S : Finset α) (N : ℕ) :
    ∑ x : Fin N → α, (if ∀ i, x i ∉ S then ∏ i, q (x i) else 0) = (∑ a ∈ Sᶜ, q a) ^ N := by
  have h := Finset.prod_univ_sum (fun _ : Fin N => Sᶜ) (fun _ a => q a)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext x
    simp [Fintype.mem_piFinset]
  · intro x _
    rfl

/-- Probability that at least one of `N` independent draws lands in `S`. -/
theorem hit_weight (q : α → ℝ) (hsum : ∑ a, q a = 1) (S : Finset α) (N : ℕ) :
    ∑ x : Fin N → α, (if ∃ i, x i ∈ S then ∏ i, q (x i) else 0)
      = 1 - (1 - ∑ a ∈ S, q a) ^ N := by
  have hall := tuples_weight q N
  have hmiss := miss_weight q S N
  have hc : ∑ a ∈ Sᶜ, q a = 1 - ∑ a ∈ S, q a := by
    have := Finset.sum_add_sum_compl S q
    linarith
  rw [hsum, one_pow] at hall
  rw [hc] at hmiss
  have hsplit : ∀ x : Fin N → α, (if ∃ i, x i ∈ S then ∏ i, q (x i) else 0)
      = ∏ i, q (x i) - (if ∀ i, x i ∉ S then ∏ i, q (x i) else 0) := by
    intro x
    by_cases h : ∃ i, x i ∈ S
    · have h' : ¬ ∀ i, x i ∉ S := by
        push_neg
        exact h
      rw [if_pos h, if_neg h', sub_zero]
    · have h' : ∀ i, x i ∉ S := by
        push_neg at h
        exact h
      rw [if_neg h, if_pos h', sub_self]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_sub_distrib, hall, hmiss]

/-- **Yield identity.**  The expected weighted number of distinct units earned by `N` independent draws is
`∑ u, w u * (1 - (1 - Q u)^N)`, `Q u = ∑ a ∈ S u, q a`.  No assumption on the hit sets (they may overlap). -/
theorem expected_yield {υ : Type*} [Fintype υ] (q : α → ℝ) (hsum : ∑ a, q a = 1) (w : υ → ℝ)
    (S : υ → Finset α) (N : ℕ) :
    ∑ x : Fin N → α, (∏ i, q (x i)) * (∑ u, if ∃ i, x i ∈ S u then w u else 0)
      = ∑ u, w u * (1 - (1 - ∑ a ∈ S u, q a) ^ N) := by
  have h1 : ∀ x : Fin N → α, (∏ i, q (x i)) * (∑ u, if ∃ i, x i ∈ S u then w u else 0)
      = ∑ u, w u * (if ∃ i, x i ∈ S u then ∏ i, q (x i) else 0) := by
    intro x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : ∃ i, x i ∈ S u
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h]
      ring
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_sum, hit_weight q hsum (S u) N]

end Yield

/-! ## A2. Bounds on `1 - (1 - x)^N` -/

/-- Upper half of the sandwich (Bernoulli): `1 - (1-x)^N ≤ N x`. -/
theorem hit_le_linear (x : ℝ) (hx1 : x ≤ 1) (N : ℕ) : 1 - (1 - x) ^ N ≤ N * x := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) N
  have e : (1 : ℝ) + -x = 1 - x := by ring
  rw [e] at h
  linarith

/-- `1 - e^{-N x} ≤ 1 - (1-x)^N`. -/
theorem hit_ge_exp (x : ℝ) (hx1 : x ≤ 1) (N : ℕ) :
    1 - Real.exp (-(N * x)) ≤ 1 - (1 - x) ^ N := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have h2 : (1 - x) ^ N ≤ Real.exp (-x) ^ N := pow_le_pow_left₀ (by linarith) h1 N
  have h3 : Real.exp (-x) ^ N = Real.exp (-(N * x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

/-- `1 - e^{-y} ≥ (1 - e^{-1}) y` on `[0, 1]` (chord of a concave function). -/
theorem one_sub_exp_ge (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - Real.exp (-1)) * y ≤ 1 - Real.exp (-y) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show (0 : ℝ) ≤ 1 - y by linarith) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at h
  linarith

/-- Lower half of the sandwich: `(1 - e^{-1}) min(1, N x) ≤ 1 - (1-x)^N`. -/
theorem hit_sandwich_lower (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    (1 - Real.exp (-1)) * min 1 (N * x) ≤ 1 - (1 - x) ^ N := by
  have hN : (0 : ℝ) ≤ N * x := mul_nonneg (Nat.cast_nonneg N) hx0
  have he := hit_ge_exp x hx1 N
  rcases le_total (N * x : ℝ) 1 with h | h
  · rw [min_eq_right h]
    have := one_sub_exp_ge (N * x) hN h
    linarith
  · rw [min_eq_left h, mul_one]
    have : Real.exp (-(N * x)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    linarith

/-- Second-order Bonferroni bound: `N x - (N (N-1)/2) x^2 ≤ 1 - (1-x)^N`. -/
theorem hit_ge_bonferroni (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    N * x - (N * (N - 1) / 2) * x ^ 2 ≤ 1 - (1 - x) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hb : 1 - n * x ≤ (1 - x) ^ n := by
      have := hit_le_linear x hx1 n
      linarith
    have hx : x * (1 - n * x) ≤ x * (1 - x) ^ n := mul_le_mul_of_nonneg_left hb hx0
    have e : (1 - x) ^ (n + 1) = (1 - x) ^ n - x * (1 - x) ^ n := by ring
    rw [e]
    push_cast
    nlinarith [ih, hx]

/-! ## A5. Charged cost of an enumeration by mass per cost -/

section Cost

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Invalid candidates whose mass per cost is at least that of `a0`
(`q a0 / c a0 ≤ q a / c a`, written without division). -/
noncomputable def Jc (q c : α → ℝ) (V : Finset α) (a0 : α) : Finset α :=
  Vᶜ.filter (fun a => q a0 * c a ≤ q a * c a0)

/-- The candidates of `Jc` cost at most `c a0 (1 - q V) / q a0` in total. -/
theorem cost_Jc_le (q c : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a ≤ 1) (V : Finset α) (a0 : α)
    (hc0 : 0 ≤ c a0) (hpos : 0 < q a0) :
    ∑ a ∈ Jc q c V a0, c a ≤ c a0 * (1 - ∑ a ∈ V, q a) / q a0 := by
  rw [le_div_iff₀ hpos]
  have hcompl : ∑ a ∈ Vᶜ, q a ≤ 1 - ∑ a ∈ V, q a := by
    have := Finset.sum_add_sum_compl V q
    linarith
  calc (∑ a ∈ Jc q c V a0, c a) * q a0 = ∑ a ∈ Jc q c V a0, q a0 * c a := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
    _ ≤ ∑ a ∈ Jc q c V a0, q a * c a0 :=
        Finset.sum_le_sum (fun a ha => (Finset.mem_filter.1 ha).2)
    _ ≤ ∑ a ∈ Vᶜ, q a * c a0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a _ _ => mul_nonneg (hq a) hc0)
    _ = (∑ a ∈ Vᶜ, q a) * c a0 := by rw [Finset.sum_mul]
    _ ≤ (1 - ∑ a ∈ V, q a) * c a0 := mul_le_mul_of_nonneg_right hcompl hc0
    _ = c a0 * (1 - ∑ a ∈ V, q a) := mul_comm _ _

/-- In a duplicate-free enumeration sorted by non-increasing mass per cost, every candidate checked before the
first valid one lies in `Jc q c V a0`, for any valid `a0` of the enumeration. -/
theorem prefix_cost_le (q c : α → ℝ) (hc : ∀ a, 0 ≤ c a) (V : Finset α) (enum : List α)
    (hnd : enum.Nodup) (hsort : enum.Pairwise (fun a b => q b * c a ≤ q a * c b)) (a0 : α)
    (ha0 : a0 ∈ enum) (hv : a0 ∈ V) :
    ((enum.takeWhile (fun x => decide (x ∉ V))).map c).sum ≤ ∑ a ∈ Jc q c V a0, c a := by
  have hsplit : enum.takeWhile (fun x => decide (x ∉ V)) ++ enum.dropWhile (fun x => decide (x ∉ V))
      = enum := List.takeWhile_append_dropWhile
  have hsort' := hsort
  rw [← hsplit, List.pairwise_append] at hsort'
  have hnd' : (enum.takeWhile (fun x => decide (x ∉ V))).Nodup :=
    hnd.sublist (List.takeWhile_prefix _).sublist
  have ha0dw : a0 ∈ enum.dropWhile (fun x => decide (x ∉ V)) := by
    have h : a0 ∈ enum.takeWhile (fun x => decide (x ∉ V)) ++ enum.dropWhile (fun x => decide (x ∉ V)) := by
      rw [hsplit]
      exact ha0
    rcases List.mem_append.1 h with h | h
    · have := List.mem_takeWhile_imp h
      simp only [decide_eq_true_eq] at this
      exact absurd hv this
    · exact h
  rw [← List.sum_toFinset c hnd']
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hxV : x ∉ V := by
      have := List.mem_takeWhile_imp hx
      simpa using this
    have hqx : q a0 * c x ≤ q x * c a0 := hsort'.2.2 x hx a0 ha0dw
    simp only [Jc, Finset.mem_filter, Finset.mem_compl]
    exact ⟨hxV, hqx⟩
  · intro a _ _
    exact hc a

/-- **Charged-cost form of EffortSharp.**  Enumerating by non-increasing mass per cost, the charged cost of all
checks before the first valid candidate is at most `c a0 (1 - q V) / q a0`, for every valid `a0` of the
enumeration. -/
theorem prefix_cost_sharp (q c : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a ≤ 1) (hc : ∀ a, 0 ≤ c a)
    (V : Finset α) (enum : List α) (hnd : enum.Nodup)
    (hsort : enum.Pairwise (fun a b => q b * c a ≤ q a * c b)) (a0 : α) (ha0 : a0 ∈ enum) (hv : a0 ∈ V)
    (hpos : 0 < q a0) :
    ((enum.takeWhile (fun x => decide (x ∉ V))).map c).sum ≤ c a0 * (1 - ∑ a ∈ V, q a) / q a0 :=
  (prefix_cost_le q c hc V enum hnd hsort a0 ha0 hv).trans (cost_Jc_le q c hq hsum V a0 (hc a0) hpos)

end Cost

/-! ## B. Per-node rankers are linear orders on the cube -/

section Product

variable {d : ℕ}

/-- Linear score of a mask.  For a product measure with marginals `p i`, `log q m` is this score with
`a i = log (p i / (1 - p i))`, up to a constant (`log_product_measure`). -/
def score (a : Fin d → ℝ) (m : Fin d → Bool) : ℝ := ∑ i, if m i then a i else 0

/-- Flip the coordinates in `T`. -/
def flipOn (T : Finset (Fin d)) (m : Fin d → Bool) : Fin d → Bool := fun i => if i ∈ T then !m i else m i

/-- The log-probability of a product measure is a linear score plus a constant. -/
theorem log_product_measure (p : Fin d → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (m : Fin d → Bool) :
    Real.log (∏ i, if m i then p i else 1 - p i)
      = ∑ i, Real.log (1 - p i) + score (fun i => Real.log (p i / (1 - p i))) m := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin d)), (if m i then p i else 1 - p i) ≠ 0 := by
    intro i _
    by_cases h : m i = true
    · rw [if_pos h]
      exact ne_of_gt (hp0 i)
    · rw [if_neg h]
      exact ne_of_gt (sub_pos.2 (hp1 i))
  rw [Real.log_prod hne]
  unfold score
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : m i = true
  · rw [if_pos h, if_pos h]
    show Real.log (p i) = Real.log (1 - p i) + Real.log (p i / (1 - p i))
    rw [Real.log_div (ne_of_gt (hp0 i)) (ne_of_gt (sub_pos.2 (hp1 i)))]
    ring
  · rw [if_neg h, if_neg h, add_zero]

theorem score_flipOn (a : Fin d → ℝ) (m : Fin d → Bool) (T : Finset (Fin d)) :
    score a (flipOn T m) = score a m + ∑ i ∈ T, (if m i then -a i else a i) := by
  have hT : ∑ i ∈ T, (if m i then -a i else a i)
      = ∑ i, (if i ∈ T then (if m i then -a i else a i) else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  unfold score flipOn
  rw [hT, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T <;> cases hm : m i <;> simp [hi]

theorem flipOn_injective (m : Fin d → Bool) :
    Function.Injective (fun T : Finset (Fin d) => flipOn T m) := by
  intro T T' h
  ext i
  have hi := congrFun h i
  simp only [flipOn] at hi
  by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ T' <;> simp_all

/-- **Hamming ball.**  If `m` takes the strictly less likely value on `k` coordinates, at least `2^k` masks
score at least as much as `m`.  So a strict per-node order puts `m` at rank at least `2^k`: the first `T`
proposals of a per-node ranker lie within `log₂ T` flips of its mode. -/
theorem hamming_ball (a : Fin d → ℝ) (m : Fin d → Bool) :
    2 ^ (univ.filter (fun i => (m i = true ∧ a i < 0) ∨ (m i = false ∧ 0 < a i))).card
      ≤ (univ.filter (fun y : Fin d → Bool => score a m ≤ score a y)).card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun T => flipOn T m) ?_ ?_
  · intro T hT
    have hT' : T ⊆ univ.filter (fun i => (m i = true ∧ a i < 0) ∨ (m i = false ∧ 0 < a i)) :=
      Finset.mem_powerset.1 (Finset.mem_coe.1 hT)
    have hnn : 0 ≤ ∑ i ∈ T, (if m i then -a i else a i) := by
      apply Finset.sum_nonneg
      intro i hi
      have hi' := (Finset.mem_filter.1 (hT' hi)).2
      rcases hi' with ⟨hm, ha⟩ | ⟨hm, ha⟩
      · rw [if_pos hm]
        linarith
      · rw [if_neg (by simp [hm])]
        linarith
    have key : score a m ≤ score a (flipOn T m) := by
      rw [score_flipOn]
      linarith
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, key⟩)
  · intro T _ T' _ h
    exact flipOn_injective m h

/-- **Reversal lemma.**  On a finite set `Q` carrying an involution `ι` with `s x + s (ι x)` constant, the
elements strictly above `m`, those strictly above `ι m`, and those tied with `m` partition `Q`. -/
theorem reversal_count {β : Type*} [DecidableEq β] (Q : Finset β) (s : β → ℝ) (ι : β → β)
    (hmap : ∀ x ∈ Q, ι x ∈ Q) (hinv : ∀ x ∈ Q, ι (ι x) = x) (κ : ℝ)
    (hsum : ∀ x ∈ Q, s x + s (ι x) = κ) (m : β) (hm : m ∈ Q) :
    (Q.filter (fun y => s m < s y)).card + (Q.filter (fun y => s (ι m) < s y)).card
      + (Q.filter (fun y => s y = s m)).card = Q.card := by
  have h2 : (Q.filter (fun y => s (ι m) < s y)).card = (Q.filter (fun y => s y < s m)).card := by
    apply Finset.card_bij (fun y _ => ι y)
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hmap y hy.1, ?_⟩
      have h1 := hsum y hy.1
      have h3 := hsum m hm
      linarith [hy.2]
    · intro y1 hy1 y2 hy2 h
      have := congrArg ι h
      rw [hinv y1 (Finset.mem_filter.1 hy1).1, hinv y2 (Finset.mem_filter.1 hy2).1] at this
      exact this
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨ι y, ?_, hinv y hy.1⟩
      rw [Finset.mem_filter]
      refine ⟨hmap y hy.1, ?_⟩
      have h1 := hsum y hy.1
      have h3 := hsum m hm
      linarith [hy.2]
  rw [h2]
  have hpart : ∀ y ∈ Q, (if s m < s y then 1 else 0) + (if s y < s m then 1 else 0)
      + (if s y = s m then 1 else 0) = (1 : ℕ) := by
    intro y _
    rcases lt_trichotomy (s m) (s y) with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), if_neg (ne_of_gt h)]
    · rw [if_neg (by rw [h]; exact lt_irrefl _), if_neg (by rw [h]; exact lt_irrefl _), if_pos h.symm]
    · rw [if_neg (not_lt.2 h.le), if_pos h, if_neg (ne_of_lt h)]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl hpart]
  simp

theorem score_add_compl (a : Fin d → ℝ) (m : Fin d → Bool) :
    score a m + score a (fun i => !m i) = ∑ i, a i := by
  unfold score
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hm : m i <;> simp [hm]

/-- **Product reversal.**  For every per-node ranker (every logit vector `a`) and every mask `m`: the masks
strictly above `m`, the masks strictly above the complement of `m`, and the masks tied with `m` number `2^d`. -/
theorem product_reversal (a : Fin d → ℝ) (m : Fin d → Bool) :
    (univ.filter (fun y : Fin d → Bool => score a m < score a y)).card
      + (univ.filter (fun y : Fin d → Bool => score a (fun i => !m i) < score a y)).card
      + (univ.filter (fun y : Fin d → Bool => score a y = score a m)).card = 2 ^ d := by
  have h := reversal_count (Finset.univ : Finset (Fin d → Bool)) (score a) (fun y i => !y i)
    (fun _ _ => Finset.mem_univ _) (fun x _ => by funext i; simp) (∑ i, a i)
    (fun x _ => score_add_compl a x) m (Finset.mem_univ m)
  refine h.trans ?_
  simp

/-- Without ties at `m`: `rank m + rank (complement of m) = 2^d + 1`, where the rank of a mask is one plus
the number of masks strictly above it.  No per-node ranker can place two complementary masks both early. -/
theorem product_reversal_strict (a : Fin d → ℝ) (m : Fin d → Bool)
    (hinj : ∀ y : Fin d → Bool, score a y = score a m → y = m) :
    ((univ.filter (fun y : Fin d → Bool => score a m < score a y)).card + 1)
      + ((univ.filter (fun y : Fin d → Bool => score a (fun i => !m i) < score a y)).card + 1)
      = 2 ^ d + 1 := by
  have h := product_reversal a m
  have h1 : (univ.filter (fun y : Fin d → Bool => score a y = score a m)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨m, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hinj y, fun h => by rw [h]⟩
  omega

/-- **Hamming ball, strict form.**  If `m` takes the strictly less likely value on every coordinate of `S`,
at least `2^|S| - 1` masks score strictly more than `m`: `rank m ≥ 2^|S|` under every tie-breaking rule. -/
theorem strictly_above_ge (a : Fin d → ℝ) (m : Fin d → Bool) (S : Finset (Fin d))
    (hS : ∀ i ∈ S, (m i = true ∧ a i < 0) ∨ (m i = false ∧ 0 < a i)) :
    2 ^ S.card ≤ (univ.filter (fun y : Fin d → Bool => score a m < score a y)).card + 1 := by
  have hcard : (S.powerset.erase ∅).card + 1 = 2 ^ S.card := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset]
    have := Nat.one_le_two_pow (n := S.card)
    omega
  have hle : (S.powerset.erase ∅).card
      ≤ (univ.filter (fun y : Fin d → Bool => score a m < score a y)).card := by
    refine Finset.card_le_card_of_injOn (fun T => flipOn T m) ?_ ?_
    · intro T hT
      have hT1 := Finset.mem_erase.1 (Finset.mem_coe.1 hT)
      have hT' : T ⊆ S := Finset.mem_powerset.1 hT1.2
      have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hT1.1
      have hpos : 0 < ∑ i ∈ T, (if m i then -a i else a i) := by
        apply Finset.sum_pos _ hne
        intro i hi
        rcases hS i (hT' hi) with ⟨hm, ha⟩ | ⟨hm, ha⟩
        · rw [if_pos hm]
          linarith
        · rw [if_neg (by simp [hm])]
          linarith
      have key : score a m < score a (flipOn T m) := by
        rw [score_flipOn]
        linarith
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, key⟩)
    · intro T _ T' _ h
      exact flipOn_injective m h
  omega

/-! ### Two masks at Hamming distance `|D|` -/

/-- The subcube of masks that agree with `m` outside `D`. -/
def subcube (D : Finset (Fin d)) (m : Fin d → Bool) : Finset (Fin d → Bool) :=
  univ.filter (fun y => ∀ i, i ∉ D → y i = m i)

theorem self_mem_subcube (D : Finset (Fin d)) (m : Fin d → Bool) : m ∈ subcube D m := by
  simp [subcube]

theorem flipOn_flipOn (T : Finset (Fin d)) (y : Fin d → Bool) : flipOn T (flipOn T y) = y := by
  funext i
  by_cases h : i ∈ T <;> simp [flipOn, h]

theorem flipOn_mem_subcube (D : Finset (Fin d)) (m y : Fin d → Bool) (hy : y ∈ subcube D m) :
    flipOn D y ∈ subcube D m := by
  simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  intro i hi
  simp [flipOn, hi, hy i hi]

theorem score_add_flipOn (a : Fin d → ℝ) (D : Finset (Fin d)) (m y : Fin d → Bool)
    (hy : y ∈ subcube D m) :
    score a y + score a (flipOn D y) = ∑ i, (if i ∈ D then a i else 2 * (if m i then a i else 0)) := by
  simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  unfold score flipOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ D
  · cases hyi : y i <;> simp [hi, hyi]
  · have hym := hy i hi
    cases hmi : m i <;> simp [hi, hym, hmi, two_mul]

theorem subcube_eq_image (D : Finset (Fin d)) (m : Fin d → Bool) :
    subcube D m = D.powerset.image (fun T => flipOn T m) := by
  ext y
  simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_powerset]
  constructor
  · intro hy
    refine ⟨D.filter (fun i => y i ≠ m i), Finset.filter_subset _ _, ?_⟩
    funext i
    by_cases hi : i ∈ D
    · cases hyi : y i <;> cases hmi : m i <;> simp [flipOn, hi, hyi, hmi]
    · have hym := hy i hi
      simp [flipOn, hi, hym]
  · rintro ⟨T, hT, rfl⟩ i hi
    have hiT : i ∉ T := fun h => hi (hT h)
    simp [flipOn, hiT]

theorem card_subcube (D : Finset (Fin d)) (m : Fin d → Bool) : (subcube D m).card = 2 ^ D.card := by
  rw [subcube_eq_image, Finset.card_image_of_injective _ (flipOn_injective m), Finset.card_powerset]

/-- **Reversal for two masks that differ exactly on `D`.**  Inside the subcube spanned by `D`: the masks
strictly above `m`, those strictly above `flipOn D m`, and those tied with `m` number `2^|D|`. -/
theorem subcube_reversal (a : Fin d → ℝ) (D : Finset (Fin d)) (m : Fin d → Bool) :
    ((subcube D m).filter (fun y => score a m < score a y)).card
      + ((subcube D m).filter (fun y => score a (flipOn D m) < score a y)).card
      + ((subcube D m).filter (fun y => score a y = score a m)).card = 2 ^ D.card := by
  have h := reversal_count (subcube D m) (score a) (flipOn D)
    (fun y hy => flipOn_mem_subcube D m y hy) (fun y _ => flipOn_flipOn D y)
    (∑ i, (if i ∈ D then a i else 2 * (if m i then a i else 0)))
    (fun y hy => score_add_flipOn a D m y hy) m (self_mem_subcube D m)
  rw [h, card_subcube]

/-- **No per-node ranker ranks two far masks both early.**  Let `m` and `m' = flipOn D m` differ exactly on
`D`, and let the score have no tie with `m` inside the subcube.  With `rank = 1 + number of masks strictly
above` (a lower bound of the position in every enumeration consistent with the score),
`rank m + rank m' ≥ 2^|D| + 1`. -/
theorem far_pair_rank (a : Fin d → ℝ) (D : Finset (Fin d)) (m : Fin d → Bool)
    (hinj : ∀ y ∈ subcube D m, score a y = score a m → y = m) :
    2 ^ D.card + 1 ≤ ((univ.filter (fun y : Fin d → Bool => score a m < score a y)).card + 1)
      + ((univ.filter (fun y : Fin d → Bool => score a (flipOn D m) < score a y)).card + 1) := by
  have h := subcube_reversal a D m
  have h1 : ((subcube D m).filter (fun y => score a y = score a m)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨m, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, he⟩
      exact hinj y hy he
    · intro hym
      rw [hym]
      exact ⟨self_mem_subcube D m, rfl⟩
  have h2 : ((subcube D m).filter (fun y => score a m < score a y)).card
      ≤ (univ.filter (fun y : Fin d → Bool => score a m < score a y)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h3 : ((subcube D m).filter (fun y => score a (flipOn D m) < score a y)).card
      ≤ (univ.filter (fun y : Fin d → Bool => score a (flipOn D m) < score a y)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  omega

end Product

/-! ## C. The composition family: algebraic core of the uniqueness proof -/

/-- With two certified objects of masses `x`, `y` (`x + y ≤ 1`), the two-draw coverage value is at most `3/2`. -/
theorem two_point_cover (x y : ℝ) (hxy : x + y ≤ 1) :
    (1 - (1 - x) ^ 2) + (1 - (1 - y) ^ 2) ≤ 3 / 2 := by
  nlinarith [sq_nonneg (x - y), mul_nonneg (show (0 : ℝ) ≤ 1 - (x + y) by linarith)
    (show (0 : ℝ) ≤ 3 - (x + y) by linarith)]

/-- The value `3/2` is reached only at mass `1/2` on each object: the coverage optimum is unique. -/
theorem two_point_cover_eq (x y : ℝ) (hxy : x + y ≤ 1)
    (h : (1 - (1 - x) ^ 2) + (1 - (1 - y) ^ 2) = 3 / 2) : x = 1 / 2 ∧ y = 1 / 2 := by
  have key : (1 - (x + y)) * (3 - (x + y)) + (x - y) ^ 2 = 0 := by linear_combination (-2) * h
  have h1 : 0 ≤ (1 - (x + y)) * (3 - (x + y)) := mul_nonneg (by linarith) (by linarith)
  have h2 : (x - y) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have h3 : x - y = 0 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    exact this
  have h4 : (1 - (x + y)) * (3 - (x + y)) = 0 := by linarith
  have h5 : x + y = 1 := by
    rcases mul_eq_zero.1 h4 with h | h <;> linarith
  constructor <;> linarith

/-- For any number of draws `N`: two objects of total mass at most 1 never beat mass `1/2` on each. -/
theorem two_point_cover_general (N : ℕ) (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) (hxy : x + y ≤ 1) :
    (1 - (1 - x) ^ N) + (1 - (1 - y) ^ N) ≤ 2 * (1 - (1 / 2 : ℝ) ^ N) := by
  have hu : (0 : ℝ) ≤ 1 - x := by linarith
  have hv : (0 : ℝ) ≤ 1 - y := by linarith
  have h := (convexOn_pow N).2 (Set.mem_Ici.2 hu) (Set.mem_Ici.2 hv)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : (1 / 2 : ℝ) ^ N ≤ ((1 / 2) * (1 - x) + (1 / 2) * (1 - y)) ^ N :=
    pow_le_pow_left₀ (by norm_num) (by linarith) N
  linarith

/-- A product of factors in `[0, 1]` lies in `[0, 1]`. -/
theorem prod_mem_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  apply Finset.prod_induction f (fun x => 0 ≤ x ∧ x ≤ 1)
  · intro x y hx hy
    refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
    have := mul_le_mul_of_nonneg_left hy.2 hx.1
    linarith [hx.2]
  · exact ⟨zero_le_one, le_refl 1⟩
  · intro x hx
    exact ⟨h0 x hx, h1 x hx⟩

/-- A product of factors in `[0, 1]` equals 1 only if every factor equals 1. -/
theorem prod_eq_one_of_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) (hprod : ∏ i ∈ s, f i = 1) :
    ∀ i ∈ s, f i = 1 := by
  intro i hi
  by_contra hne
  have hlt : f i < 1 := lt_of_le_of_ne (h1 i hi) hne
  have hrest : ∏ j ∈ s.erase i, f j ≤ 1 :=
    (prod_mem_unit (s.erase i) f (fun j hj => h0 j (Finset.mem_of_mem_erase hj))
      (fun j hj => h1 j (Finset.mem_of_mem_erase hj))).2
  have hlt' : ∏ j ∈ s, f j < 1 := by
    rw [← Finset.mul_prod_erase s f hi]
    calc f i * ∏ j ∈ s.erase i, f j ≤ f i * 1 := mul_le_mul_of_nonneg_left hrest (h0 i hi)
      _ = f i := mul_one _
      _ < 1 := hlt
  linarith

/-- **Identification.**  A sequential proposer starts with `p0 + p1 = 1` and multiplies transition
probabilities along a path (`P0`, `P1` are the two path products, each at most 1).  If both certified objects
have mass `1/2`, the start is uniform and both path products equal 1; by `prod_eq_one_of_le_one` every
transition cell on both paths is then deterministic and correct. -/
theorem ar_identify (p0 p1 P0 P1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp : p0 + p1 = 1)
    (hP0 : P0 ≤ 1) (hP1 : P1 ≤ 1) (h0 : p0 * P0 = 1 / 2) (h1 : p1 * P1 = 1 / 2) :
    p0 = 1 / 2 ∧ p1 = 1 / 2 ∧ P0 = 1 ∧ P1 = 1 := by
  have a0 : (1 : ℝ) / 2 ≤ p0 := by
    have := mul_le_mul_of_nonneg_left hP0 hp0
    linarith
  have a1 : (1 : ℝ) / 2 ≤ p1 := by
    have := mul_le_mul_of_nonneg_left hP1 hp1
    linarith
  have e0 : p0 = 1 / 2 := by linarith
  have e1 : p1 = 1 / 2 := by linarith
  refine ⟨e0, e1, ?_, ?_⟩
  · rw [e0] at h0
    linarith
  · rw [e1] at h1
    linarith

/-! ### The sequential class on the composition family

A law is a word `x :: tail` over an alphabet `A`.  Its two certified objects are the masks
`t_1 = b`, `t_j = t_{j-1} xor J c_{j-1} c_j` for `b = false, true`.  A sequential proposer has a start
distribution `(p0, p1)` and one shared table `K b x y t` = probability of the bit `t` after the bit `b` at the
letter pair `(x, y)`.  `pathFrom K J b x tail` is the product of its transition probabilities along the valid
path that starts with `b`, so the mass of the two certified objects is `p0 * pathFrom K J false x tail` and
`p1 * pathFrom K J true x tail`. -/

section Chain

variable {A : Type*}

/-- Product of the transition probabilities along the valid path starting with bit `b` at letter `x`. -/
def pathFrom (K : Bool → A → A → Bool → ℝ) (J : A → A → Bool) : Bool → A → List A → ℝ
  | _, _, [] => 1
  | b, x, y :: rest => K b x y (Bool.xor b (J x y)) * pathFrom K J (Bool.xor b (J x y)) y rest

/-- The adjacent letter pairs of the word `x :: tail`. -/
def adjPairs : A → List A → List (A × A)
  | _, [] => []
  | x, y :: rest => (x, y) :: adjPairs y rest

theorem pathFrom_mem_unit (K : Bool → A → A → Bool → ℝ) (J : A → A → Bool)
    (hK0 : ∀ b x y t, 0 ≤ K b x y t) (hK1 : ∀ b x y t, K b x y t ≤ 1) :
    ∀ (tail : List A) (b : Bool) (x : A), 0 ≤ pathFrom K J b x tail ∧ pathFrom K J b x tail ≤ 1 := by
  intro tail
  induction tail with
  | nil =>
    intro b x
    simp [pathFrom]
  | cons y rest ih =>
    intro b x
    have h := ih (Bool.xor b (J x y)) y
    simp only [pathFrom]
    refine ⟨mul_nonneg (hK0 _ _ _ _) h.1, ?_⟩
    have := mul_le_mul_of_nonneg_left h.2 (hK0 b x y (Bool.xor b (J x y)))
    linarith [hK1 b x y (Bool.xor b (J x y))]

/-- Two numbers of `[0, 1]` with product 1 are both 1. -/
theorem mul_eq_one_unit (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : u * v = 1) : u = 1 ∧ v = 1 := by
  have h1 : u * v ≤ u := by
    have := mul_le_mul_of_nonneg_left hv1 hu0
    linarith
  have h2 : u * v ≤ v := by
    have := mul_le_mul_of_nonneg_right hu1 hv0
    linarith
  constructor <;> linarith

/-- **Identification of the table.**  If both valid paths of a word have transition product 1, then for
every adjacent pair `(x, y)` of the word BOTH cells `(false, x, y)` and `(true, x, y)` follow the true rule.
The two paths are complementary, so together they visit both values of the previous bit at every position. -/
theorem cells_of_paths (K : Bool → A → A → Bool → ℝ) (J : A → A → Bool)
    (hK0 : ∀ b x y t, 0 ≤ K b x y t) (hK1 : ∀ b x y t, K b x y t ≤ 1) :
    ∀ (tail : List A) (x : A), pathFrom K J false x tail = 1 → pathFrom K J true x tail = 1 →
      ∀ p ∈ adjPairs x tail, ∀ b : Bool, K b p.1 p.2 (Bool.xor b (J p.1 p.2)) = 1 := by
  intro tail
  induction tail with
  | nil =>
    intro x _ _ p hp
    simp [adjPairs] at hp
  | cons y rest ih =>
    intro x hf ht p hp b
    simp only [pathFrom] at hf ht
    have uf := pathFrom_mem_unit K J hK0 hK1 rest (Bool.xor false (J x y)) y
    have ut := pathFrom_mem_unit K J hK0 hK1 rest (Bool.xor true (J x y)) y
    obtain ⟨kf, pf⟩ := mul_eq_one_unit _ _ (hK0 _ _ _ _) (hK1 _ _ _ _) uf.1 uf.2 hf
    obtain ⟨kt, pt⟩ := mul_eq_one_unit _ _ (hK0 _ _ _ _) (hK1 _ _ _ _) ut.1 ut.2 ht
    simp only [adjPairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases b
      · exact kf
      · exact kt
    · cases hJ : J x y
      · rw [hJ] at pf pt
        exact ih y pf pt p hp b
      · rw [hJ] at pf pt
        exact ih y pt pf p hp b

/-- If every cell follows the true rule, every valid path has transition product 1, on every word. -/
theorem pathFrom_eq_one_of_cells (K : Bool → A → A → Bool → ℝ) (J : A → A → Bool)
    (hcell : ∀ b x y, K b x y (Bool.xor b (J x y)) = 1) :
    ∀ (tail : List A) (b : Bool) (x : A), pathFrom K J b x tail = 1 := by
  intro tail
  induction tail with
  | nil =>
    intro b x
    simp [pathFrom]
  | cons y rest ih =>
    intro b x
    simp only [pathFrom]
    rw [hcell b x y, ih, one_mul]

/-- **The objective succeeds on the composition family (two draws).**  Let a sequential proposer reach the
maximal two-draw coverage value `3/2` on every training word (`two_point_cover` shows `3/2` is the maximum),
and let the training words contain every ordered letter pair as an adjacent pair.  Then the start is uniform
and, for EVERY word over the alphabet, seen or not, each of its two certified objects has mass exactly `1/2`:
a valid object at the first proposal, both by the second. -/
theorem chain_generalises [Inhabited A] (K : Bool → A → A → Bool → ℝ) (J : A → A → Bool) (p0 p1 : ℝ)
    (hK0 : ∀ b x y t, 0 ≤ K b x y t) (hK1 : ∀ b x y t, K b x y t ≤ 1)
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp : p0 + p1 = 1) (T : List (A × List A))
    (hopt : ∀ c ∈ T, (1 - (1 - p0 * pathFrom K J false c.1 c.2) ^ 2)
        + (1 - (1 - p1 * pathFrom K J true c.1 c.2) ^ 2) = 3 / 2)
    (hcover : ∀ x y : A, ∃ c ∈ T, (x, y) ∈ adjPairs c.1 c.2) :
    p0 = 1 / 2 ∧ p1 = 1 / 2 ∧ ∀ (x : A) (tail : List A),
      p0 * pathFrom K J false x tail = 1 / 2 ∧ p1 * pathFrom K J true x tail = 1 / 2 := by
  have hword : ∀ c ∈ T, p0 = 1 / 2 ∧ p1 = 1 / 2
      ∧ pathFrom K J false c.1 c.2 = 1 ∧ pathFrom K J true c.1 c.2 = 1 := by
    intro c hc
    have u0 := pathFrom_mem_unit K J hK0 hK1 c.2 false c.1
    have u1 := pathFrom_mem_unit K J hK0 hK1 c.2 true c.1
    have hxy : p0 * pathFrom K J false c.1 c.2 + p1 * pathFrom K J true c.1 c.2 ≤ 1 := by
      have ha := mul_le_mul_of_nonneg_left u0.2 hp0
      have hb := mul_le_mul_of_nonneg_left u1.2 hp1
      linarith
    obtain ⟨e0, e1⟩ := two_point_cover_eq _ _ hxy (hopt c hc)
    exact ar_identify p0 p1 _ _ hp0 hp1 hp u0.2 u1.2 e0 e1
  obtain ⟨c0, hc0, -⟩ := hcover default default
  obtain ⟨e0, e1, -, -⟩ := hword c0 hc0
  have hcell : ∀ b x y, K b x y (Bool.xor b (J x y)) = 1 := by
    intro b x y
    obtain ⟨c, hc, hmem⟩ := hcover x y
    obtain ⟨-, -, P0, P1⟩ := hword c hc
    exact cells_of_paths K J hK0 hK1 c.2 c.1 P0 P1 (x, y) hmem b
  refine ⟨e0, e1, ?_⟩
  intro x tail
  rw [pathFrom_eq_one_of_cells K J hcell tail false x, pathFrom_eq_one_of_cells K J hcell tail true x,
    e0, e1]
  constructor <;> norm_num

end Chain

/-- **Hidden letter (the step behind the per-node lower bound).**  A per-node ranker fixes the probability
`e` that its two bits have even parity without seeing the hidden letter `y`; the required parity `g y` is
balanced over `y`.  Then the two bits have the required parity with probability exactly `1/2`, whatever `e`. -/
theorem hidden_coin {Y : Type*} [Fintype Y] (g : Y → Bool)
    (hbal : ∑ y, (if g y = true then (1 : ℝ) else -1) = 0) (e : ℝ) :
    ∑ y, (if g y = true then 1 - e else e) = (Fintype.card Y : ℝ) / 2 := by
  have hpt : ∀ y, (if g y = true then 1 - e else e)
      = 1 / 2 + (1 / 2 - e) * (if g y = true then (1 : ℝ) else -1) := by
    intro y
    by_cases h : g y = true
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h]
      ring
  rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, ← Finset.mul_sum, hbal,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ## D. A counterexample to the expectation of the ratio -/

/-- Proposer A: reward 1 with probability 1/10 at cost 1.  Proposer B: with probability 1/100 reward 1 at cost
1/100, otherwise reward 0 at cost 100.  `E[r/c]` prefers B (1 against 1/10); the certified yield per unit of
charged cost `E r / E c` prefers A by a factor of more than 900. -/
theorem expected_ratio_misranks :
    ((1 : ℝ) / 10) * (1 / 1) < (1 / 100) * (1 / (1 / 100))
      ∧ 900 * (((1 : ℝ) / 100) / ((1 / 100) * (1 / 100) + (99 / 100) * 100)) < (1 / 10) / 1 := by
  constructor <;> norm_num

end MDLab.Coverage

#print axioms MDLab.Coverage.expected_yield
#print axioms MDLab.Coverage.hit_le_linear
#print axioms MDLab.Coverage.hit_sandwich_lower
#print axioms MDLab.Coverage.hit_ge_bonferroni
#print axioms MDLab.Coverage.prefix_cost_sharp
#print axioms MDLab.Coverage.log_product_measure
#print axioms MDLab.Coverage.hamming_ball
#print axioms MDLab.Coverage.reversal_count
#print axioms MDLab.Coverage.product_reversal_strict
#print axioms MDLab.Coverage.strictly_above_ge
#print axioms MDLab.Coverage.subcube_reversal
#print axioms MDLab.Coverage.far_pair_rank
#print axioms MDLab.Coverage.two_point_cover_eq
#print axioms MDLab.Coverage.two_point_cover_general
#print axioms MDLab.Coverage.prod_eq_one_of_le_one
#print axioms MDLab.Coverage.ar_identify
#print axioms MDLab.Coverage.cells_of_paths
#print axioms MDLab.Coverage.chain_generalises
#print axioms MDLab.Coverage.hidden_coin
#print axioms MDLab.Coverage.expected_ratio_misranks
