import Mathlib

/-!
# The linear channel is closed for the public Austin law E4916 (lab phase 8, 2026-11-22)

Law E4916: `x = y*(x*(x*(y*(z*z))))`.  A linear model is `a*b = L a + W b` on a module over a ring `R`
(`L`, `W` in `R` or in an endomorphism ring; a constant term does not change the three conditions).
Expanding the right-hand side:

    coefficient of x:  W L + W² L = 1
    coefficient of y:  L + W³ L = 0
    coefficient of z:  W⁴ (L + W) = 0

`no_linear_model_E4916`: these three identities force `1 = 0`.  So no nonzero module over any ring, commutative
or not, finite or not, carries a linear (or affine) model of E4916.  "0 hits" on this law is a theorem.
-/

namespace MDLab.LinearChannel

theorem no_linear_model_E4916 {R : Type*} [Ring R] (L W : R)
    (hx : W * L + W * W * L = 1)
    (hy : L + W * W * W * L = 0)
    (hz : W * W * W * W * (L + W) = 0) :
    (1 : R) = 0 := by
  -- (a) W³ L = -L
  have h1 : W * W * W * L = -L := eq_neg_of_add_eq_zero_right hy
  -- (b) W L = W⁵
  have h2 : W * L = W * W * W * W * W := by
    have e : W * W * W * W * (L + W) = -(W * L) + W * W * W * W * W := by
      have e1 : W * W * W * W * (L + W) = W * (W * W * W * L) + W * W * W * W * W := by noncomm_ring
      rw [e1, h1]
      noncomm_ring
    rw [hz] at e
    exact neg_add_eq_zero.1 e.symm
  -- (c) W⁵ + W⁶ = 1
  have h3 : W * W * W * W * W + W * W * W * W * W * W = 1 := by
    have e : W * L + W * W * L = W * L + W * (W * L) := by noncomm_ring
    rw [e, h2] at hx
    have e3 : W * (W * W * W * W * W) = W * W * W * W * W * W := by noncomm_ring
    rw [e3] at hx
    exact hx
  -- (d) W is a unit with two-sided inverse V = W⁴ + W⁵
  obtain ⟨V, hV⟩ : ∃ V, V = W * W * W * W + W * W * W * W * W := ⟨_, rfl⟩
  have hWV : W * V = 1 := by
    rw [hV, ← h3]
    noncomm_ring
  have hVW : V * W = 1 := by
    rw [hV, ← h3]
    noncomm_ring
  have key : ∀ a : R, V * (W * a) = a := fun a => by rw [← mul_assoc, hVW, one_mul]
  -- (e) L = W⁴
  have hL : L = W * W * W * W := by
    calc L = V * (W * L) := (key L).symm
      _ = V * (W * W * W * W * W) := by rw [h2]
      _ = V * (W * (W * W * W * W)) := by noncomm_ring
      _ = W * W * W * W := key _
  -- (f) W³ = -1
  have h4 : W * W * W * W + W * W * W * (W * W * W * W) = 0 := by
    rw [hL] at hy
    exact hy
  have h5 : 1 + W * W * W = 0 := by
    have e : V * V * V * V * (W * W * W * W + W * W * W * (W * W * W * W)) = 1 + W * W * W := by
      rw [mul_add]
      simp only [mul_assoc, key, hVW]
    rw [h4, mul_zero] at e
    exact e.symm
  have hW3 : W * W * W = -1 := eq_neg_of_add_eq_zero_right h5
  -- (g) W² = 0
  have h6 : W * W = 0 := by
    have e : W * W * W * W * W + W * W * W * W * W * W
        = (W * W * W) * (W * W) + (W * W * W) * (W * W * W) := by noncomm_ring
    rw [e, hW3] at h3
    have e2 : (-1 : R) * (W * W) + -1 * -1 = -(W * W) + 1 := by noncomm_ring
    rw [e2] at h3
    have h : -(W * W) = 0 := add_right_cancel (h3.trans (zero_add (1 : R)).symm)
    exact neg_eq_zero.1 h
  -- (h) 0 = W³ = -1
  have h7 : W * W * W = 0 := by rw [h6, zero_mul]
  rw [h7] at hW3
  exact neg_eq_zero.1 hW3.symm

end MDLab.LinearChannel

#print axioms MDLab.LinearChannel.no_linear_model_E4916
