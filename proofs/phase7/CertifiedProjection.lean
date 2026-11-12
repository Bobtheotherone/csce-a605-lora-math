/-
Phase 7, analysis V7 (research/prereg/PHASE7_V7_PREREG.md, section 2).  The agent's mathematics about LoRA
retention; not a LoRA-made discovery.

1. `drift_one_sided`: the telescoped drift bound of the paper's T13.2 holds when the projected step is only
   ONE-SIDED, i.e. when the first-order term has the harmless sign instead of being zero.
   Here `ell t` is a retained loss along the iterates (for the lab: minus the certified log-odds of one protected
   prompt), `ip t` = <grad ell(theta_t), u_t>, `n2 t` = |u_t|^2, and the per-step hypothesis is the descent lemma.
2. `success_drop_B1`: if the odds of the certified set fall by at most the factor t^2 = e^(-eps), the success
   probability of one draw falls by at most (1 - t)/(1 + t) = tanh(eps/4).  The proof is one perfect square.
3. `mean_success_drop_B1`: the same for the mean over a finite set of old prompts (the retention clause of the
   paper's C14.4 at budget one, for every prompt that carries the certificate).
-/
import Mathlib

open Finset

namespace Phase7.CertProj

/-- One-sided form of the paper's T13.2 (exact-gradient drift bound). -/
theorem drift_one_sided (ell eta ip n2 U : ℕ → ℝ) (β : ℝ) (T : ℕ) (hβ : 0 ≤ β)
    (h_step : ∀ t, t < T → ell (t + 1) - ell t ≤ -(eta t) * ip t + β / 2 * (eta t) ^ 2 * n2 t)
    (h_eta : ∀ t, t < T → 0 ≤ eta t)
    (h_ip : ∀ t, t < T → 0 ≤ ip t)
    (h_n : ∀ t, t < T → n2 t ≤ (U t) ^ 2) :
    ell T - ell 0 ≤ β / 2 * ∑ t ∈ range T, (eta t) ^ 2 * (U t) ^ 2 := by
  induction T with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun t ht => h_step t (Nat.lt_succ_of_lt ht)) (fun t ht => h_eta t (Nat.lt_succ_of_lt ht))
      (fun t ht => h_ip t (Nat.lt_succ_of_lt ht)) (fun t ht => h_n t (Nat.lt_succ_of_lt ht))
    have hs := h_step n (Nat.lt_succ_self n)
    have he := h_eta n (Nat.lt_succ_self n)
    have hi := h_ip n (Nat.lt_succ_self n)
    have hn := h_n n (Nat.lt_succ_self n)
    have h1 : 0 ≤ eta n * ip n := mul_nonneg he hi
    have h2 : β / 2 * (eta n) ^ 2 * n2 n ≤ β / 2 * (eta n) ^ 2 * (U n) ^ 2 := by
      apply mul_le_mul_of_nonneg_left hn
      positivity
    rw [sum_range_succ, mul_add]
    nlinarith [h1, h2, hs, ih']

/-- Success of one draw under a one-sided bound on the certified odds.
`Q`, `Q'`: mass of the certified set before and after; hypothesis `h` says odds' >= t^2 * odds, cleared of
denominators.  With t = exp(-eps/2) the bound (1 - t)/(1 + t) equals tanh(eps/4). -/
theorem success_drop_B1 (Q Q' t : ℝ) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h : t ^ 2 * Q ≤ Q' * (1 - Q + t ^ 2 * Q)) : Q - Q' ≤ (1 - t) / (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hw : 0 < 1 - Q + t ^ 2 * Q := by
    nlinarith [mul_nonneg (sub_nonneg.2 hQ1) (sub_nonneg.2 ht2), sq_pos_of_pos ht0]
  have key : (Q * (1 - Q + t ^ 2 * Q) - t ^ 2 * Q) * (1 + t) ≤ (1 - t) * (1 - Q + t ^ 2 * Q) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sq_nonneg (1 - Q * (1 + t)))]
  have h2 : (Q - Q') * (1 + t) * (1 - Q + t ^ 2 * Q) ≤ (1 - t) * (1 - Q + t ^ 2 * Q) := by
    nlinarith [mul_le_mul_of_nonneg_right h h1t.le, key]
  rw [le_div_iff₀ h1t]
  exact le_of_mul_le_mul_right h2 hw

/-- The same for the mean over a finite set of old prompts: the retention clause at budget one. -/
theorem mean_success_drop_B1 {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Q Q' : ι → ℝ) (t : ℝ)
    (hQ0 : ∀ j ∈ s, 0 ≤ Q j) (hQ1 : ∀ j ∈ s, Q j ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h : ∀ j ∈ s, t ^ 2 * Q j ≤ Q' j * (1 - Q j + t ^ 2 * Q j)) :
    (∑ j ∈ s, (Q j - Q' j)) / s.card ≤ (1 - t) / (1 + t) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 hs
  rw [div_le_iff₀ hc]
  calc ∑ j ∈ s, (Q j - Q' j) ≤ ∑ _j ∈ s, (1 - t) / (1 + t) :=
        Finset.sum_le_sum (fun j hj => success_drop_B1 (Q j) (Q' j) t (hQ0 j hj) (hQ1 j hj) ht0 ht1 (h j hj))
    _ = (1 - t) / (1 + t) * s.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Phase7.CertProj

#print axioms Phase7.CertProj.drift_one_sided
#print axioms Phase7.CertProj.success_drop_B1
#print axioms Phase7.CertProj.mean_success_drop_B1
