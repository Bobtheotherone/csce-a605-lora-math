/-
Phase 7, session R3 (research/PHASE7_R3_FREE_RETENTION.md), the short parts that can be machine-checked.
The agent's mathematics about adapter retention; not a LoRA-made discovery.

Two options, head adapter: psi is the shift functional, w j = (certified sign) * (activation of protected prompt j),
w0 the same for the target.  Dot products are written as explicit sums.

1. `F1_weak`        : weak duality of the certified-set frontier (R3-F1): any dual certificate y >= 0 with
                      sum_j y_j w_j = -w0 bounds the gain of every certified psi by eps * sum_j y_j.
2. `budget_weak`    : weak duality of the budgeted frontier (R3 9.2): for every y >= 0,
                      w0.psi <= eps * sum_j y_j + |psi| * |w0 + sum_j y_j w_j|   (Cauchy-Schwarz).
3. `population_law` : (a.psi)^2 <= (psi' S psi) * (a' Sinv a) whenever S * (Sinv a) = a and S is symmetric positive
                      semidefinite as a form: the gain per unit of mean-square movement is at most the Mahalanobis
                      length (R3 9.3), written for a general symmetric bilinear form B.
-/
import Mathlib

open Finset

namespace Phase7.FreeRet

variable {m n : ℕ}

/-- R3-F1, weak duality. -/
theorem F1_weak (w : Fin m → Fin n → ℝ) (w0 ψ : Fin n → ℝ) (y : Fin m → ℝ) (ε : ℝ)
    (hy : ∀ j, 0 ≤ y j) (hw : ∀ i, ∑ j, y j * w j i = -w0 i)
    (hψ : ∀ j, -ε ≤ ∑ i, w j i * ψ i) : ∑ i, w0 i * ψ i ≤ ε * ∑ j, y j := by
  have h1 : ∑ i, w0 i * ψ i = -∑ j, y j * ∑ i, w j i * ψ i := by
    have : ∀ i, w0 i * ψ i = -((∑ j, y j * w j i) * ψ i) := by
      intro i; rw [hw i]; ring
    simp_rw [this, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    ring
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin m)), -(y j * ∑ i, w j i * ψ i) ≤ ε * y j := by
    intro j _
    nlinarith [hy j, hψ j]
  calc ∑ i, w0 i * ψ i = ∑ j, -(y j * ∑ i, w j i * ψ i) := by rw [h1, Finset.sum_neg_distrib]
    _ ≤ ∑ j, ε * y j := Finset.sum_le_sum h2
    _ = ε * ∑ j, y j := by rw [Finset.mul_sum]

/-- R3 9.2, weak duality with a norm budget: `r` is the residual w0 + sum_j y_j w_j. -/
theorem budget_weak (w : Fin m → Fin n → ℝ) (w0 ψ r : Fin n → ℝ) (y : Fin m → ℝ) (ε : ℝ)
    (hy : ∀ j, 0 ≤ y j) (hr : ∀ i, r i = w0 i + ∑ j, y j * w j i)
    (hψ : ∀ j, -ε ≤ ∑ i, w j i * ψ i) :
    ∑ i, w0 i * ψ i ≤ ε * ∑ j, y j + Real.sqrt (∑ i, r i ^ 2) * Real.sqrt (∑ i, ψ i ^ 2) := by
  have hw : ∀ i, ∑ j, y j * w j i = -(w0 i - r i) := by
    intro i; rw [hr i]; ring
  have h1 := F1_weak w (fun i => w0 i - r i) ψ y ε hy hw hψ
  have hcs : ∑ i, r i * ψ i ≤ Real.sqrt (∑ i, r i ^ 2) * Real.sqrt (∑ i, ψ i ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ r ψ
  have hsplit : ∑ i, w0 i * ψ i = ∑ i, (w0 i - r i) * ψ i + ∑ i, r i * ψ i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  linarith

/-- R3 9.3, population law, for a symmetric positive-semidefinite bilinear form `B` (the second moment of the old
activations): if `B φ ψ = a(ψ)` for all ψ (i.e. φ = Sigma^{-1} a) then a(ψ)^2 <= B ψ ψ * a(φ). -/
theorem population_law {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x) (a : V →ₗ[ℝ] ℝ) (φ ψ : V)
    (hφ : ∀ x, B φ x = a x) : (a ψ) ^ 2 ≤ B ψ ψ * a φ := by
  have haφ : a φ = B φ φ := (hφ φ).symm
  have key : ∀ t : ℝ, 0 ≤ B ψ ψ - 2 * t * a ψ + t ^ 2 * a φ := by
    intro t
    have h := hpos (ψ - t • φ)
    have e : B (ψ - t • φ) (ψ - t • φ) = B ψ ψ - 2 * t * a ψ + t ^ 2 * a φ := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsymm ψ φ, hφ ψ, ← haφ]
      ring
    linarith
  by_cases h0 : a φ = 0
  · -- then a ψ = 0, otherwise t -> infinity violates `key`
    have hz : a ψ = 0 := by
      by_contra hne
      have h1 := key ((B ψ ψ + 1) / (2 * a ψ))
      rw [h0] at h1
      have : 2 * ((B ψ ψ + 1) / (2 * a ψ)) * a ψ = B ψ ψ + 1 := by field_simp
      nlinarith
    rw [hz, h0]; simp
  · have hpos' : 0 < a φ := lt_of_le_of_ne (haφ ▸ hpos φ) (Ne.symm h0)
    have h1 := key (a ψ / a φ)
    have e : B ψ ψ - 2 * (a ψ / a φ) * a ψ + (a ψ / a φ) ^ 2 * a φ = B ψ ψ - (a ψ) ^ 2 / a φ := by
      field_simp; ring
    rw [e] at h1
    have h2 : (a ψ) ^ 2 / a φ ≤ B ψ ψ := by linarith
    rwa [div_le_iff₀ hpos'] at h2

end Phase7.FreeRet

#print axioms Phase7.FreeRet.F1_weak
#print axioms Phase7.FreeRet.budget_weak
#print axioms Phase7.FreeRet.population_law
