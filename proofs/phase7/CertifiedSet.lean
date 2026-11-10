import Mathlib

/-!
# Protecting only the certified set (lab phase 7, mathematics session after the validation)

A proposer samples from `p`; an adapter shifts the logits by `Δ`; the new law is
`tilt p Δ i = p i * exp (Δ i) / ∑ j, p j * exp (Δ j)`. Here only the mass of a certified set `V` is protected,
not every event.

* `tilt_mass_ge_of_sep`   : if every logit shift on `V` is at least `θ` and every shift off `V` is at most `θ`,
                            the mass of `V` does not fall. So the feasible set contains a whole convex cone of
                            "pure improvement" directions and is unbounded.
* `sum_indicator_shift`   : unnormalised mass of a set `S` after the shift `t · 1_W`.
* `certset_cross_indicator`: for the shift `t · 1_W`, with a = p(V ∩ W), b = p(V \ W), c = p(Vᶜ ∩ W), e = p(Vᶜ \ W):
                            S'_V · p(Vᶜ) − p(V) · S'_{Vᶜ} = (e^t − 1)(a·e − b·c).
                            The odds of `V` therefore move monotonically in `t`, in the direction of the sign of
                            a·e − b·c, so the retention constraint on `V` is one-sided.
* `odds_ge_of_cross`      : the same statement in quotient form.
-/

open Finset

namespace MDLab.CertSet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def Z (p Δ : ι → ℝ) : ℝ := ∑ j, p j * Real.exp (Δ j)

noncomputable def tilt (p Δ : ι → ℝ) (i : ι) : ℝ := p i * Real.exp (Δ i) / Z p Δ

omit [DecidableEq ι] in
theorem Z_pos (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) : 0 < Z p Δ := by
  unfold Z
  have hex : ∃ i, 0 < p i := by
    by_contra h
    have h0 : ∀ i, p i = 0 := fun i => le_antisymm (not_lt.1 (fun hi => h ⟨i, hi⟩)) (hp i)
    have : ∑ i, p i = 0 := Finset.sum_eq_zero (fun i _ => h0 i)
    linarith
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos _)⟩

/-- Pure improvement: shifts on `V` at least `θ`, shifts off `V` at most `θ` ⇒ the mass of `V` does not fall. -/
theorem tilt_mass_ge_of_sep (p Δ : ι → ℝ) (V : Finset ι) (θ : ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hV : ∀ i ∈ V, θ ≤ Δ i) (hVc : ∀ i, i ∉ V → Δ i ≤ θ) :
    ∑ i ∈ V, p i ≤ ∑ i ∈ V, tilt p Δ i := by
  have hZ := Z_pos p Δ hp hsum
  have hsplit : Z p Δ = ∑ i ∈ V, p i * Real.exp (Δ i) + ∑ i ∈ Vᶜ, p i * Real.exp (Δ i) := by
    unfold Z
    rw [Finset.sum_add_sum_compl]
  have hS : Real.exp θ * ∑ i ∈ V, p i ≤ ∑ i ∈ V, p i * Real.exp (Δ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h1 := Real.exp_le_exp.2 (hV i hi)
    nlinarith [hp i]
  have hT : ∑ i ∈ Vᶜ, p i * Real.exp (Δ i) ≤ Real.exp θ * ∑ i ∈ Vᶜ, p i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h1 := Real.exp_le_exp.2 (hVc i (Finset.mem_compl.1 hi))
    nlinarith [hp i]
  have hc : ∑ i ∈ Vᶜ, p i = 1 - ∑ i ∈ V, p i := by
    have := Finset.sum_add_sum_compl V p
    linarith
  have ha : 0 ≤ ∑ i ∈ V, p i := Finset.sum_nonneg (fun i _ => hp i)
  have hb : 0 ≤ ∑ i ∈ Vᶜ, p i := Finset.sum_nonneg (fun i _ => hp i)
  have h1 : (∑ i ∈ V, p i) * (∑ i ∈ Vᶜ, p i * Real.exp (Δ i)) ≤ (∑ i ∈ V, p i) * (Real.exp θ * ∑ i ∈ Vᶜ, p i) :=
    mul_le_mul_of_nonneg_left hT ha
  have h2 : Real.exp θ * (∑ i ∈ V, p i) * (∑ i ∈ Vᶜ, p i) ≤ (∑ i ∈ V, p i * Real.exp (Δ i)) * (∑ i ∈ Vᶜ, p i) :=
    mul_le_mul_of_nonneg_right hS hb
  rw [hc] at h1 h2
  unfold tilt
  rw [← Finset.sum_div, le_div_iff₀ hZ, hsplit]
  nlinarith [h1, h2]

omit [Fintype ι] in
/-- Unnormalised mass of `S` after the shift `t · 1_W`. -/
theorem sum_indicator_shift (p : ι → ℝ) (W S : Finset ι) (t : ℝ) :
    ∑ i ∈ S, p i * Real.exp (if i ∈ W then t else 0) =
      Real.exp t * ∑ i ∈ S.filter (· ∈ W), p i + ∑ i ∈ S.filter (· ∉ W), p i := by
  rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ W), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hW : i ∈ W := (Finset.mem_filter.1 hi).2
    simp [hW, mul_comm]
  · apply Finset.sum_congr rfl
    intro i hi
    have hW : i ∉ W := (Finset.mem_filter.1 hi).2
    simp [hW]

omit [Fintype ι] in
theorem sum_filter_split (p : ι → ℝ) (W S : Finset ι) :
    ∑ i ∈ S, p i = ∑ i ∈ S.filter (· ∈ W), p i + ∑ i ∈ S.filter (· ∉ W), p i :=
  (Finset.sum_filter_add_sum_filter_not S (· ∈ W) p).symm

/-- One-sidedness. For the shift `t · 1_W` the cross-multiplied odds of `V` against `Vᶜ` change by exactly
`(e^t − 1)(a·e − b·c)`, where a, b are the masses of `V` inside and outside `W`, and c, e those of `Vᶜ`. -/
theorem certset_cross_indicator (p : ι → ℝ) (V W : Finset ι) (t : ℝ) :
    (∑ i ∈ V, p i * Real.exp (if i ∈ W then t else 0)) * (∑ i ∈ Vᶜ, p i)
      - (∑ i ∈ V, p i) * (∑ i ∈ Vᶜ, p i * Real.exp (if i ∈ W then t else 0)) =
    (Real.exp t - 1) *
      ((∑ i ∈ V.filter (· ∈ W), p i) * (∑ i ∈ Vᶜ.filter (· ∉ W), p i)
        - (∑ i ∈ V.filter (· ∉ W), p i) * (∑ i ∈ Vᶜ.filter (· ∈ W), p i)) := by
  rw [sum_indicator_shift p W V t, sum_indicator_shift p W Vᶜ t, sum_filter_split p W V, sum_filter_split p W Vᶜ]
  ring

/-- Quotient form: if `(r − 1)(a·e − b·c) ≥ 0` the odds do not fall. -/
theorem odds_ge_of_cross (a b c e r : ℝ) (hce : 0 < c + e) (hcre : 0 < c * r + e)
    (h : 0 ≤ (r - 1) * (a * e - b * c)) : (a + b) / (c + e) ≤ (a * r + b) / (c * r + e) := by
  rw [div_le_div_iff₀ hce hcre]
  nlinarith

end MDLab.CertSet

#print axioms MDLab.CertSet.tilt_mass_ge_of_sep
#print axioms MDLab.CertSet.certset_cross_indicator
#print axioms MDLab.CertSet.odds_ge_of_cross
