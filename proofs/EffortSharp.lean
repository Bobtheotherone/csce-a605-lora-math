import Mathlib

/-!
# Sharpened mass ⇒ effort bound (lab S-track, Lemma S1 / Corollary S2)

Paper T12.3(b) (`MD.Search.rank_le_inv_prob`): rank of the first valid candidate ≤ ⌊1 / max_V q⌋.
Here: with `J = {a ∉ V : q a0 ≤ q a}` (invalid candidates of mass ≥ q a0, i.e. the candidates a
decreasing-q enumeration may check before a0 under pessimistic tie-breaking),
* (S1)   #J ≤ (1 − q(V)) / q a0       and   #J ≤ |Vᶜ|
* (S1')  1 + (1 − q(V)) / q a0 ≤ 1 / q a0  whenever q a0 ≤ q(V)   (never worse than the paper bound)
* (S2)   if a0 maximises q on V:  #J ≤ |V| (1 − q(V)) / q(V)  (effort controlled by the trained loss −ln q(V))
* (enum) in any duplicate-free enumeration sorted by non-increasing q, the number of checks before the
         first valid candidate is ≤ #J, so  rank ≤ 1 + min(|Vᶜ|, (1 − q(V)) / q a0).
-/

open Finset

namespace MDLab.Effort

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Invalid candidates whose mass is at least `q a0`. -/
noncomputable def J (q : α → ℝ) (V : Finset α) (a0 : α) : Finset α := Vᶜ.filter (fun a => q a0 ≤ q a)

theorem card_J_mul_le (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (V : Finset α) (a0 : α) :
    ((J q V a0).card : ℝ) * q a0 ≤ ∑ a ∈ Vᶜ, q a := by
  calc ((J q V a0).card : ℝ) * q a0 = ∑ _a ∈ J q V a0, q a0 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ J q V a0, q a := Finset.sum_le_sum (fun a ha => (Finset.mem_filter.1 ha).2)
    _ ≤ ∑ a ∈ Vᶜ, q a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hq a)

theorem sum_compl_eq (q : α → ℝ) (V : Finset α) : ∑ a ∈ Vᶜ, q a = ∑ a, q a - ∑ a ∈ V, q a := by
  rw [← Finset.sum_add_sum_compl V q]
  ring

/-- (S1) `#J ≤ (1 − q(V)) / q a0`. -/
theorem card_J_le (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a ≤ 1) (V : Finset α) (a0 : α)
    (hpos : 0 < q a0) : ((J q V a0).card : ℝ) ≤ (1 - ∑ a ∈ V, q a) / q a0 := by
  rw [le_div_iff₀ hpos]
  have h1 := card_J_mul_le q hq V a0
  rw [sum_compl_eq] at h1
  linarith

/-- (S1) `#J ≤ |Vᶜ|`. -/
theorem card_J_le_compl (q : α → ℝ) (V : Finset α) (a0 : α) :
    (J q V a0).card ≤ Fintype.card α - V.card := by
  calc (J q V a0).card ≤ Vᶜ.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Fintype.card α - V.card := Finset.card_compl V

/-- (S1') the sharpened bound is never worse than the paper's `1 / q a0`. -/
theorem sharp_le_paper (qV m : ℝ) (hm : 0 < m) (hmV : m ≤ qV) : 1 + (1 - qV) / m ≤ 1 / m := by
  rw [le_div_iff₀ hm]
  have hm' : m ≠ 0 := ne_of_gt hm
  have h : (1 + (1 - qV) / m) * m = m + (1 - qV) := by field_simp
  rw [h]
  linarith

omit [Fintype α] [DecidableEq α] in
theorem mass_le_card_mul_max (q : α → ℝ) (V : Finset α) (a0 : α) (hmax : ∀ a ∈ V, q a ≤ q a0) :
    ∑ a ∈ V, q a ≤ V.card * q a0 := by
  calc ∑ a ∈ V, q a ≤ ∑ _a ∈ V, q a0 := Finset.sum_le_sum hmax
    _ = V.card * q a0 := by rw [Finset.sum_const, nsmul_eq_mul]

/-- (S2) for a mass-maximising valid `a0`, `#J ≤ |V| (1 − q(V)) / q(V)`. -/
theorem card_J_le_loss (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a ≤ 1) (V : Finset α)
    (a0 : α) (ha0 : a0 ∈ V) (hmax : ∀ a ∈ V, q a ≤ q a0) (hpos : 0 < q a0) :
    ((J q V a0).card : ℝ) ≤ V.card * (1 - ∑ a ∈ V, q a) / ∑ a ∈ V, q a := by
  have hV : 0 < ∑ a ∈ V, q a := lt_of_lt_of_le hpos (Finset.single_le_sum (fun a _ => hq a) ha0)
  have h1 := card_J_le q hq hsum V a0 hpos
  have h2 := mass_le_card_mul_max q V a0 hmax
  have hsub : ∑ a ∈ V, q a ≤ ∑ a, q a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) (fun a _ _ => hq a)
  have hnn : 0 ≤ 1 - ∑ a ∈ V, q a := by linarith
  calc ((J q V a0).card : ℝ) ≤ (1 - ∑ a ∈ V, q a) / q a0 := h1
    _ ≤ V.card * (1 - ∑ a ∈ V, q a) / ∑ a ∈ V, q a := by
      rw [div_le_div_iff₀ hpos hV]
      nlinarith [mul_le_mul_of_nonneg_left h2 hnn]

/-- (enum) in a duplicate-free enumeration sorted by non-increasing `q`, every candidate checked before
the first valid one lies in `J q V a0`, for any valid `a0` of the enumeration. -/
theorem checks_before_first_valid_le (q : α → ℝ) (V : Finset α) (enum : List α) (hnd : enum.Nodup)
    (hsort : enum.Pairwise (fun a b => q b ≤ q a)) (a0 : α) (ha0 : a0 ∈ enum) (hv : a0 ∈ V) :
    (enum.takeWhile (fun x => decide (x ∉ V))).length ≤ (J q V a0).card := by
  have hsplit : enum.takeWhile (fun x => decide (x ∉ V)) ++ enum.dropWhile (fun x => decide (x ∉ V))
      = enum := List.takeWhile_append_dropWhile
  have hsort' := hsort
  rw [← hsplit, List.pairwise_append] at hsort'
  have hnd' : (enum.takeWhile (fun x => decide (x ∉ V))).Nodup :=
    hnd.sublist (List.takeWhile_prefix _).sublist
  have ha0dw : a0 ∈ enum.dropWhile (fun x => decide (x ∉ V)) := by
    have h : a0 ∈ enum.takeWhile (fun x => decide (x ∉ V)) ++ enum.dropWhile (fun x => decide (x ∉ V)) := by
      rw [hsplit]; exact ha0
    rcases List.mem_append.1 h with h | h
    · have := List.mem_takeWhile_imp h
      simp only [decide_eq_true_eq] at this
      exact absurd hv this
    · exact h
  calc (enum.takeWhile (fun x => decide (x ∉ V))).length
      = (enum.takeWhile (fun x => decide (x ∉ V))).toFinset.card :=
        (List.toFinset_card_of_nodup hnd').symm
    _ ≤ (J q V a0).card := by
      apply Finset.card_le_card
      intro x hx
      rw [List.mem_toFinset] at hx
      have hxV : x ∉ V := by
        have := List.mem_takeWhile_imp hx
        simpa using this
      have hqx : q a0 ≤ q x := hsort'.2.2 x hx a0 ha0dw
      simp only [J, Finset.mem_filter, Finset.mem_compl]
      exact ⟨hxV, hqx⟩

/-- Sharpened T12.3(b): `rank ≤ 1 + min(|Vᶜ|, (1 − q(V)) / q a0)` for the first valid candidate of a sorted
enumeration (rank = number of checks before it + 1). -/
theorem first_valid_rank_sharp (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a ≤ 1) (V : Finset α)
    (enum : List α) (hnd : enum.Nodup) (hsort : enum.Pairwise (fun a b => q b ≤ q a)) (a0 : α)
    (ha0 : a0 ∈ enum) (hv : a0 ∈ V) (hpos : 0 < q a0) :
    ((enum.takeWhile (fun x => decide (x ∉ V))).length : ℝ) + 1
      ≤ 1 + min ((Fintype.card α - V.card : ℕ) : ℝ) ((1 - ∑ a ∈ V, q a) / q a0) := by
  have h1 := checks_before_first_valid_le q V enum hnd hsort a0 ha0 hv
  have h2 := card_J_le q hq hsum V a0 hpos
  have h3 := card_J_le_compl q V a0
  have h4 : ((enum.takeWhile (fun x => decide (x ∉ V))).length : ℝ) ≤ ((J q V a0).card : ℝ) := by
    exact_mod_cast h1
  have h5 : (((J q V a0).card : ℕ) : ℝ) ≤ ((Fintype.card α - V.card : ℕ) : ℝ) := by exact_mod_cast h3
  have h6 := le_min (h4.trans h5) (h4.trans h2)
  linarith

end MDLab.Effort
