import Mathlib

/-!
# Effort with certified cones: the chain of bounds (lab phase 8, 2026-11-17)

Closed forms of `research/PHASE8_CONE_CALCULUS.md`, E5, for a menu with certified set `V`, certified-collapsed set
`Z` and proposer masses `q`:
  calls(cones)  = 1 + ∑_{a ∈ U} q a / (q a + Q) + ∑_{a ∈ Z} q a / (Q + D a),   D a = mass of Z at or below a
  calls(points) = 1 + ∑_{a ∉ V} q a / (q a + Q)
  calls(none)   = 1 / Q                                                         (T12.3(a))
Checked here: the inequalities between them (the identity E5 itself is checked by exact computation, not in Lean).
* `self_le_down`        q a ≤ D a
* `cones_le_points`     the cone sum is at most the point sum
* `sum_points_le`       ∑ q a / (q a + Q) ≤ (∑ q a) / Q
* `points_le_inv_mass`  calls(points) ≤ 1 / Q, the bound of T12.3(a)
-/

open Finset

namespace MDLab.ConeEffort

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- an element of `Z` is in its own down-set, so its mass is at most the mass of that down-set -/
theorem self_le_down (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (Z : Finset α) (le : α → α → Prop) [DecidableRel le]
    (hrefl : ∀ a, le a a) (a : α) (ha : a ∈ Z) :
    q a ≤ ∑ b ∈ Z.filter (fun b => le b a), q b :=
  Finset.single_le_sum (f := q) (fun b _ => hq b) (Finset.mem_filter.2 ⟨ha, hrefl a⟩)

/-- cone inference never costs more than point memory -/
theorem cones_le_points (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (Z : Finset α) (Q : ℝ) (hQ : 0 < Q)
    (D : α → ℝ) (hD : ∀ a ∈ Z, q a ≤ D a) :
    ∑ a ∈ Z, q a / (Q + D a) ≤ ∑ a ∈ Z, q a / (Q + q a) := by
  apply Finset.sum_le_sum
  intro a ha
  have h1 : 0 < Q + D a := by linarith [hq a, hD a ha]
  have h2 : 0 < Q + q a := by linarith [hq a]
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_le_mul_of_nonneg_left (hD a ha) (hq a)]

theorem sum_points_le (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (S : Finset α) (Q : ℝ) (hQ : 0 < Q) :
    ∑ a ∈ S, q a / (q a + Q) ≤ (∑ a ∈ S, q a) / Q := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro a _
  have h1 : 0 < q a + Q := by linarith [hq a]
  rw [div_le_div_iff₀ h1 hQ]
  nlinarith [hq a, mul_nonneg (hq a) (hq a)]

/-- point memory never costs more than sampling with replacement: `calls(points) ≤ 1 / q(V)` -/
theorem points_le_inv_mass (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a ≤ 1) (V : Finset α)
    (hQ : 0 < ∑ a ∈ V, q a) :
    1 + ∑ a ∈ Vᶜ, q a / (q a + ∑ b ∈ V, q b) ≤ 1 / ∑ a ∈ V, q a := by
  have h1 := sum_points_le q hq Vᶜ (∑ b ∈ V, q b) hQ
  have h2 : ∑ a ∈ Vᶜ, q a ≤ 1 - ∑ a ∈ V, q a := by
    have := Finset.sum_add_sum_compl V q
    linarith
  have h3 : (∑ a ∈ Vᶜ, q a) / (∑ b ∈ V, q b) ≤ (1 - ∑ a ∈ V, q a) / ∑ b ∈ V, q b := by
    rw [div_le_div_iff₀ hQ hQ]
    nlinarith [mul_le_mul_of_nonneg_right h2 hQ.le]
  have h4 : 1 + (1 - ∑ a ∈ V, q a) / ∑ b ∈ V, q b = 1 / ∑ a ∈ V, q a := by
    field_simp
    ring
  linarith

end MDLab.ConeEffort

#print axioms MDLab.ConeEffort.self_le_down
#print axioms MDLab.ConeEffort.cones_le_points
#print axioms MDLab.ConeEffort.sum_points_le
#print axioms MDLab.ConeEffort.points_le_inv_mass
