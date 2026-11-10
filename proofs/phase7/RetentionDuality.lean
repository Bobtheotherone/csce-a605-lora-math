import Mathlib

/-!
# Retention under sampling: oscillation certificate, odds–effort law, weak duality (lab phase 7, R1)

Setting. A proposer samples from `p = softmax z`. An adapter shifts the logits by `Δ`, so the new law is
`tilt p Δ i = p i * exp (Δ i) / ∑ j, p j * exp (Δ j)`. `OscLE Δ ω` says max Δ − min Δ ≤ ω.

* (A1) `tilt_mass_floor`      : OscLE Δ ω ⇒ e^{-ω} p(E) ≤ p'(E) ≤ e^{ω} p(E) for every event E.
* (A2) `tilt_odds_le`         : odds p'(F)/p'(E) ≤ e^{hi-lo} · p(F)/p(E) (cross-multiplied form).
* (A3) `effort_odds_exact`    : a shift c on E and 0 off E multiplies (1 − Q)/Q, the expected number of
                                failed draws before the first certified one, by exactly e^{-c}.
* (B1) `osc_target_le`        : weak duality. For ANY linear adapter response M (any rank) with
                                OscLE (M (u k)) (ε k) on protected activations, and target a = ∑ λ_k u_k:
                                OscLE (M a) (∑ |λ_k| ε k).
* (B2) `rankOne_feasible`, `rankOne_effort` : a rank-one response x ↦ φ x • 1_E with |φ (u k)| ≤ ε k meets the
                                protected certificates and moves the target's excess effort by exactly e^{-φ a}.
* (C)  `budget_success_retention` : ρ (1 − (1 − Q)^n) ≤ 1 − (1 − ρ Q)^n for 0 ≤ ρ ≤ 1 (budgeted success is retained
                                at least in proportion to the success mass).
* (D)  `mass_eq_sum_ratio`    : importance identity q'(V) = ∑_{a ∈ V} q a · (q' a / q a).

Not proved here: strong duality (existence of φ with φ a = min ∑ |λ_k| ε k), which is finite-dimensional LP duality.
-/

open Finset

namespace MDLab.Retention

section Tilt

variable {ι : Type*} [Fintype ι]

/-- Normaliser of the shifted law. -/
noncomputable def Z (p Δ : ι → ℝ) : ℝ := ∑ j, p j * Real.exp (Δ j)

/-- The law after a logit shift `Δ`, written from the base probabilities `p`. -/
noncomputable def tilt (p Δ : ι → ℝ) (i : ι) : ℝ := p i * Real.exp (Δ i) / Z p Δ

omit [Fintype ι] in
theorem sum_exp_le (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hi : ℝ) (hhi : ∀ i, Δ i ≤ hi) (E : Finset ι) :
    ∑ i ∈ E, p i * Real.exp (Δ i) ≤ Real.exp hi * ∑ i ∈ E, p i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc p i * Real.exp (Δ i) ≤ p i * Real.exp hi :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hhi i)) (hp i)
    _ = Real.exp hi * p i := mul_comm _ _

omit [Fintype ι] in
theorem le_sum_exp (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (lo : ℝ) (hlo : ∀ i, lo ≤ Δ i) (E : Finset ι) :
    Real.exp lo * ∑ i ∈ E, p i ≤ ∑ i ∈ E, p i * Real.exp (Δ i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc Real.exp lo * p i = p i * Real.exp lo := mul_comm _ _
    _ ≤ p i * Real.exp (Δ i) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hlo i)) (hp i)

theorem Z_le (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hi : ℝ) (hhi : ∀ i, Δ i ≤ hi) :
    Z p Δ ≤ Real.exp hi := by
  have h := sum_exp_le p Δ hp hi hhi Finset.univ
  rw [hsum, mul_one] at h
  exact h

theorem le_Z (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (lo : ℝ) (hlo : ∀ i, lo ≤ Δ i) :
    Real.exp lo ≤ Z p Δ := by
  have h := le_sum_exp p Δ hp lo hlo Finset.univ
  rw [hsum, mul_one] at h
  exact h

theorem tilt_sum (p Δ : ι → ℝ) (E : Finset ι) :
    ∑ i ∈ E, tilt p Δ i = (∑ i ∈ E, p i * Real.exp (Δ i)) / Z p Δ := by
  unfold tilt
  rw [Finset.sum_div]

/-- Upper half of (A1) with explicit bounds lo ≤ Δ ≤ hi. -/
theorem tilt_mass_le (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ Δ i) (hhi : ∀ i, Δ i ≤ hi) (E : Finset ι) :
    ∑ i ∈ E, tilt p Δ i ≤ Real.exp (hi - lo) * ∑ i ∈ E, p i := by
  have hZ : Real.exp lo ≤ Z p Δ := le_Z p Δ hp hsum lo hlo
  have hZpos : 0 < Z p Δ := lt_of_lt_of_le (Real.exp_pos lo) hZ
  have hS := sum_exp_le p Δ hp hi hhi E
  have hP : 0 ≤ ∑ i ∈ E, p i := Finset.sum_nonneg (fun i _ => hp i)
  have hexp : Real.exp (hi - lo) * Real.exp lo = Real.exp hi := by
    rw [← Real.exp_add]; congr 1; ring
  rw [tilt_sum, div_le_iff₀ hZpos]
  calc ∑ i ∈ E, p i * Real.exp (Δ i) ≤ Real.exp hi * ∑ i ∈ E, p i := hS
    _ = Real.exp (hi - lo) * (∑ i ∈ E, p i) * Real.exp lo := by rw [← hexp]; ring
    _ ≤ Real.exp (hi - lo) * (∑ i ∈ E, p i) * Z p Δ :=
        mul_le_mul_of_nonneg_left hZ (mul_nonneg (Real.exp_pos _).le hP)

/-- Lower half of (A1) with explicit bounds lo ≤ Δ ≤ hi. -/
theorem le_tilt_mass (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ Δ i) (hhi : ∀ i, Δ i ≤ hi) (E : Finset ι) :
    Real.exp (-(hi - lo)) * ∑ i ∈ E, p i ≤ ∑ i ∈ E, tilt p Δ i := by
  have hZ : Z p Δ ≤ Real.exp hi := Z_le p Δ hp hsum hi hhi
  have hZlo : Real.exp lo ≤ Z p Δ := le_Z p Δ hp hsum lo hlo
  have hZpos : 0 < Z p Δ := lt_of_lt_of_le (Real.exp_pos lo) hZlo
  have hS := le_sum_exp p Δ hp lo hlo E
  have hP : 0 ≤ ∑ i ∈ E, p i := Finset.sum_nonneg (fun i _ => hp i)
  have hexp : Real.exp (-(hi - lo)) * Real.exp hi = Real.exp lo := by
    rw [← Real.exp_add]; congr 1; ring
  rw [tilt_sum, le_div_iff₀ hZpos]
  calc Real.exp (-(hi - lo)) * (∑ i ∈ E, p i) * Z p Δ
      ≤ Real.exp (-(hi - lo)) * (∑ i ∈ E, p i) * Real.exp hi :=
        mul_le_mul_of_nonneg_left hZ (mul_nonneg (Real.exp_pos _).le hP)
    _ = Real.exp lo * ∑ i ∈ E, p i := by rw [← hexp]; ring
    _ ≤ ∑ i ∈ E, p i * Real.exp (Δ i) := hS

/-- (A2) Odds form, cross-multiplied so that no mass has to be positive:
`p'(F) · p(E) ≤ e^{hi-lo} · p(F) · p'(E)`. With `F = Eᶜ` this bounds the inflation of the odds against `E`,
i.e. of the expected number of failed draws before the first success. -/
theorem tilt_odds_le (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ Δ i) (hhi : ∀ i, Δ i ≤ hi) (E F : Finset ι) :
    (∑ i ∈ F, tilt p Δ i) * (∑ i ∈ E, p i)
      ≤ Real.exp (hi - lo) * ((∑ i ∈ F, p i) * ∑ i ∈ E, tilt p Δ i) := by
  have hZlo : Real.exp lo ≤ Z p Δ := le_Z p Δ hp hsum lo hlo
  have hZpos : 0 < Z p Δ := lt_of_lt_of_le (Real.exp_pos lo) hZlo
  have h1 := sum_exp_le p Δ hp hi hhi F
  have h2 := le_sum_exp p Δ hp lo hlo E
  have hPE : 0 ≤ ∑ i ∈ E, p i := Finset.sum_nonneg (fun i _ => hp i)
  have hPF : 0 ≤ ∑ i ∈ F, p i := Finset.sum_nonneg (fun i _ => hp i)
  have hexp : Real.exp (hi - lo) * Real.exp lo = Real.exp hi := by
    rw [← Real.exp_add]; congr 1; ring
  have hmain : (∑ i ∈ F, p i * Real.exp (Δ i)) * (∑ i ∈ E, p i)
      ≤ Real.exp (hi - lo) * ((∑ i ∈ F, p i) * ∑ i ∈ E, p i * Real.exp (Δ i)) := by
    calc (∑ i ∈ F, p i * Real.exp (Δ i)) * (∑ i ∈ E, p i)
        ≤ (Real.exp hi * ∑ i ∈ F, p i) * (∑ i ∈ E, p i) := mul_le_mul_of_nonneg_right h1 hPE
      _ = Real.exp (hi - lo) * ((∑ i ∈ F, p i) * (Real.exp lo * ∑ i ∈ E, p i)) := by rw [← hexp]; ring
      _ ≤ Real.exp (hi - lo) * ((∑ i ∈ F, p i) * ∑ i ∈ E, p i * Real.exp (Δ i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hPF) (Real.exp_pos _).le
  rw [tilt_sum, tilt_sum]
  have e1 : (∑ i ∈ F, p i * Real.exp (Δ i)) / Z p Δ * (∑ i ∈ E, p i)
      = ((∑ i ∈ F, p i * Real.exp (Δ i)) * (∑ i ∈ E, p i)) / Z p Δ := by ring
  have e2 : Real.exp (hi - lo) * ((∑ i ∈ F, p i) * ((∑ i ∈ E, p i * Real.exp (Δ i)) / Z p Δ))
      = (Real.exp (hi - lo) * ((∑ i ∈ F, p i) * ∑ i ∈ E, p i * Real.exp (Δ i))) / Z p Δ := by ring
  rw [e1, e2, div_le_div_iff₀ hZpos hZpos]
  exact mul_le_mul_of_nonneg_right hmain hZpos.le

/-- Pure algebra behind (A3). -/
theorem odds_shift (Q c : ℝ) (hQ : 0 < Q) (hQ1 : Q ≤ 1) :
    (1 - Q * Real.exp c / (Q * Real.exp c + (1 - Q))) / (Q * Real.exp c / (Q * Real.exp c + (1 - Q)))
      = Real.exp (-c) * ((1 - Q) / Q) := by
  have he : 0 < Real.exp c := Real.exp_pos c
  have hden : 0 < Q * Real.exp c + (1 - Q) := by nlinarith [mul_pos hQ he]
  have hQ0 : Q ≠ 0 := ne_of_gt hQ
  have he0 : Real.exp c ≠ 0 := ne_of_gt he
  have hden0 : Q * Real.exp c + (1 - Q) ≠ 0 := ne_of_gt hden
  rw [Real.exp_neg]
  field_simp
  ring

/-- Mass of `E` after a shift equal to `c` on `E` and `0` off `E`. -/
theorem tilt_indicator_mass [DecidableEq ι] (p Δ : ι → ℝ) (hsum : ∑ i, p i = 1) (E : Finset ι) (c : ℝ)
    (hin : ∀ i ∈ E, Δ i = c) (hout : ∀ i, i ∉ E → Δ i = 0) :
    ∑ i ∈ E, tilt p Δ i
      = (∑ i ∈ E, p i) * Real.exp c / ((∑ i ∈ E, p i) * Real.exp c + (1 - ∑ i ∈ E, p i)) := by
  have hE : ∑ i ∈ E, p i * Real.exp (Δ i) = (∑ i ∈ E, p i) * Real.exp c := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hin i hi]
  have hEc : ∑ i ∈ Eᶜ, p i * Real.exp (Δ i) = ∑ i ∈ Eᶜ, p i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hout i (Finset.mem_compl.1 hi), Real.exp_zero, mul_one]
  have hc : ∑ i ∈ Eᶜ, p i = 1 - ∑ i ∈ E, p i := by
    have h := Finset.sum_add_sum_compl E p
    linarith
  have hZ : Z p Δ = (∑ i ∈ E, p i) * Real.exp c + (1 - ∑ i ∈ E, p i) := by
    unfold Z
    rw [← Finset.sum_add_sum_compl E, hE, hEc, hc]
  rw [tilt_sum, hE, hZ]

/-- (A3) Odds–effort law. With `Q = p(E)` the certified mass, `(1 - Q)/Q = E N - 1` is the expected number of
failed draws before the first certified one. A shift `c` on `E` multiplies it by exactly `e^{-c}`. -/
theorem effort_odds_exact [DecidableEq ι] (p Δ : ι → ℝ) (hsum : ∑ i, p i = 1) (E : Finset ι) (c : ℝ)
    (hin : ∀ i ∈ E, Δ i = c) (hout : ∀ i, i ∉ E → Δ i = 0)
    (hQ : 0 < ∑ i ∈ E, p i) (hQ1 : ∑ i ∈ E, p i ≤ 1) :
    (1 - ∑ i ∈ E, tilt p Δ i) / (∑ i ∈ E, tilt p Δ i)
      = Real.exp (-c) * ((1 - ∑ i ∈ E, p i) / ∑ i ∈ E, p i) := by
  rw [tilt_indicator_mass p Δ hsum E c hin hout]
  exact odds_shift _ c hQ hQ1

end Tilt

section Osc

/-- `OscLE x ω`: the oscillation `max x − min x` of the vector `x` is at most `ω`. -/
def OscLE {ι : Type*} (x : ι → ℝ) (ω : ℝ) : Prop := ∀ i j, x i - x j ≤ ω

theorem oscLE_smul {ι : Type*} (x : ι → ℝ) (ω c : ℝ) (h : OscLE x ω) : OscLE (c • x) (|c| * ω) := by
  intro i j
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    nlinarith [mul_nonneg hc (sub_nonneg.2 (h i j))]
  · rw [abs_of_neg hc]
    nlinarith [mul_nonneg (neg_nonneg.2 hc.le) (sub_nonneg.2 (h j i))]

theorem oscLE_sum {ι κ : Type*} (s : Finset κ) (x : κ → ι → ℝ) (ε lam : κ → ℝ)
    (h : ∀ k ∈ s, OscLE (x k) (ε k)) :
    OscLE (∑ k ∈ s, lam k • x k) (∑ k ∈ s, |lam k| * ε k) := by
  intro i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have h1 := oscLE_smul (x k) (ε k) (lam k) (h k hk) i j
  simpa [Pi.smul_apply, smul_eq_mul] using h1

/-- (B1) Weak duality. `M` is the logit response of ANY linear adapter (no rank restriction); the protected
activations `u k` carry certificates `OscLE (M (u k)) (ε k)`. For a target activation `a = ∑ lam k • u k` the
logit shift at the target has oscillation at most `∑ |lam k| ε k`. Minimising over the representations of `a`
gives the gauge bound. -/
theorem osc_target_le {ι κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : V →ₗ[ℝ] (ι → ℝ)) (s : Finset κ) (u : κ → V) (ε lam : κ → ℝ)
    (h : ∀ k ∈ s, OscLE (M (u k)) (ε k)) :
    OscLE (M (∑ k ∈ s, lam k • u k)) (∑ k ∈ s, |lam k| * ε k) := by
  rw [map_sum]
  simp only [map_smul]
  exact oscLE_sum s (fun k => M (u k)) ε lam h

/-- (B2, feasibility) A rank-one response `x ↦ φ x • v` with `osc v ≤ 1` meets every protected certificate
as soon as `|φ (u k)| ≤ ε k`. -/
theorem rankOne_feasible {ι κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V →ₗ[ℝ] ℝ) (v : ι → ℝ) (hv : OscLE v 1) (u : κ → V) (ε : κ → ℝ)
    (h : ∀ k, |φ (u k)| ≤ ε k) : ∀ k, OscLE (φ (u k) • v) (ε k) := by
  intro k i j
  have h1 := oscLE_smul v 1 (φ (u k)) hv i j
  have h2 := h k
  linarith

/-- (A1) Mass floor and ceiling under an oscillation certificate: every event keeps its probability up to
the factor `e^{±ω}`. Sampling analogue of the argmax-margin certificate. -/
theorem tilt_mass_floor {ι : Type*} [Fintype ι] [Nonempty ι] (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (ω : ℝ) (hω : OscLE Δ ω) (E : Finset ι) :
    Real.exp (-ω) * ∑ i ∈ E, p i ≤ ∑ i ∈ E, tilt p Δ i ∧
      ∑ i ∈ E, tilt p Δ i ≤ Real.exp ω * ∑ i ∈ E, p i := by
  obtain ⟨imax, hmax⟩ := Finite.exists_max Δ
  obtain ⟨imin, hmin⟩ := Finite.exists_min Δ
  have hw : Δ imax - Δ imin ≤ ω := hω imax imin
  have hP : 0 ≤ ∑ i ∈ E, p i := Finset.sum_nonneg (fun i _ => hp i)
  constructor
  · calc Real.exp (-ω) * ∑ i ∈ E, p i
        ≤ Real.exp (-(Δ imax - Δ imin)) * ∑ i ∈ E, p i :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hP
      _ ≤ ∑ i ∈ E, tilt p Δ i := le_tilt_mass p Δ hp hsum (Δ imin) (Δ imax) hmin hmax E
  · calc ∑ i ∈ E, tilt p Δ i ≤ Real.exp (Δ imax - Δ imin) * ∑ i ∈ E, p i :=
          tilt_mass_le p Δ hp hsum (Δ imin) (Δ imax) hmin hmax E
      _ ≤ Real.exp ω * ∑ i ∈ E, p i :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hw) hP

theorem tilt_nonneg {ι : Type*} [Fintype ι] (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (i : ι) : 0 ≤ tilt p Δ i := by
  have hZ : 0 ≤ Z p Δ := by
    unfold Z
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le)
  unfold tilt
  exact div_nonneg (mul_nonneg (hp i) (Real.exp_pos _).le) hZ

/-- (A2) in oscillation form: `p'(F) · p(E) ≤ e^{ω} · p(F) · p'(E)` whenever `OscLE Δ ω`. -/
theorem tilt_odds_le_osc {ι : Type*} [Fintype ι] [Nonempty ι] (p Δ : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (ω : ℝ) (hω : OscLE Δ ω) (E F : Finset ι) :
    (∑ i ∈ F, tilt p Δ i) * (∑ i ∈ E, p i)
      ≤ Real.exp ω * ((∑ i ∈ F, p i) * ∑ i ∈ E, tilt p Δ i) := by
  obtain ⟨imax, hmax⟩ := Finite.exists_max Δ
  obtain ⟨imin, hmin⟩ := Finite.exists_min Δ
  have hw : Δ imax - Δ imin ≤ ω := hω imax imin
  have h := tilt_odds_le p Δ hp hsum (Δ imin) (Δ imax) hmin hmax E F
  have hnn : 0 ≤ (∑ i ∈ F, p i) * ∑ i ∈ E, tilt p Δ i :=
    mul_nonneg (Finset.sum_nonneg (fun i _ => hp i)) (Finset.sum_nonneg (fun i _ => tilt_nonneg p Δ hp i))
  calc (∑ i ∈ F, tilt p Δ i) * (∑ i ∈ E, p i)
      ≤ Real.exp (Δ imax - Δ imin) * ((∑ i ∈ F, p i) * ∑ i ∈ E, tilt p Δ i) := h
    _ ≤ Real.exp ω * ((∑ i ∈ F, p i) * ∑ i ∈ E, tilt p Δ i) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hw) hnn

/-- (B1 + A2) Frontier, upper half, in odds form. Any linear adapter response `M` (any rank) that meets the
protected certificates `OscLE (M (u k)) (ε k)` changes the odds between any two events `F`, `E` at a target
`a = ∑ lam k • u k` by at most `exp (∑ |lam k| ε k)`. With `F` the certified set and `E` its complement: the
expected number of failed draws before the first success shrinks by at most that factor. -/
theorem frontier_upper {ι κ V : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup V] [Module ℝ V]
    (M : V →ₗ[ℝ] (ι → ℝ)) (s : Finset κ) (u : κ → V) (ε lam : κ → ℝ)
    (h : ∀ k ∈ s, OscLE (M (u k)) (ε k))
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (E F : Finset ι) :
    (∑ i ∈ F, tilt p (M (∑ k ∈ s, lam k • u k)) i) * (∑ i ∈ E, p i)
      ≤ Real.exp (∑ k ∈ s, |lam k| * ε k)
        * ((∑ i ∈ F, p i) * ∑ i ∈ E, tilt p (M (∑ k ∈ s, lam k • u k)) i) :=
  tilt_odds_le_osc p _ hp hsum _ (osc_target_le M s u ε lam h) E F

/-- (B2, attainment) The rank-one response `t • 1_E` (with `t = φ a` at the target) multiplies the target's
expected number of failed draws by exactly `e^{-t}`. Together with (B1) and LP duality this is the frontier. -/
theorem rankOne_effort {ι : Type*} [Fintype ι] [DecidableEq ι] (p v : ι → ℝ) (hsum : ∑ i, p i = 1)
    (E : Finset ι) (t : ℝ) (hin : ∀ i ∈ E, v i = 1) (hout : ∀ i, i ∉ E → v i = 0)
    (hQ : 0 < ∑ i ∈ E, p i) (hQ1 : ∑ i ∈ E, p i ≤ 1) :
    (1 - ∑ i ∈ E, tilt p (t • v) i) / (∑ i ∈ E, tilt p (t • v) i)
      = Real.exp (-t) * ((1 - ∑ i ∈ E, p i) / ∑ i ∈ E, p i) := by
  refine effort_odds_exact p (t • v) hsum E t ?_ ?_ hQ hQ1
  · intro i hi
    simp [hin i hi]
  · intro i hi
    simp [hout i hi]

end Osc

section Budget

/-- (C) Budgeted success under sampling. If the success mass drops from `Q` to `ρ Q` with `0 ≤ ρ ≤ 1`, the
probability of at least one success in `n` independent draws drops by at most the same factor. -/
theorem budget_success_retention (Q ρ : ℝ) (n : ℕ) (hQ1 : Q ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ * (1 - (1 - Q) ^ n) ≤ 1 - (1 - ρ * Q) ^ n := by
  have hconv := (convexOn_pow n).2 (Set.mem_Ici.2 (sub_nonneg.2 hQ1)) (Set.mem_Ici.2 zero_le_one)
    hρ0 (sub_nonneg.2 hρ1) (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hconv
  have heq : ρ * (1 - Q) + (1 - ρ) = 1 - ρ * Q := by ring
  rw [heq] at hconv
  nlinarith [hconv]

/-- (D) Importance identity: the new certified mass is the old one reweighted by likelihood ratios. -/
theorem mass_eq_sum_ratio {α : Type*} (q q' : α → ℝ) (V : Finset α) (hq : ∀ a ∈ V, 0 < q a) :
    ∑ a ∈ V, q' a = ∑ a ∈ V, q a * (q' a / q a) := by
  apply Finset.sum_congr rfl
  intro a ha
  have h0 : q a ≠ 0 := (hq a ha).ne'
  field_simp

end Budget

end MDLab.Retention

#print axioms MDLab.Retention.tilt_mass_floor
#print axioms MDLab.Retention.effort_odds_exact
#print axioms MDLab.Retention.frontier_upper
#print axioms MDLab.Retention.rankOne_feasible
#print axioms MDLab.Retention.rankOne_effort
#print axioms MDLab.Retention.budget_success_retention
#print axioms MDLab.Retention.mass_eq_sum_ratio
