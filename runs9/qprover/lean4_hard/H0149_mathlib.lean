import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) x0) (op x1 x3)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x0)) x2) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) (op x0 x0)) x2) (op x0 x3)) x0) = x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) (op x1 x1)) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) (op x1 x1)) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 x0)) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op (op x0 x1) (op x0 x0)) x2) = (d1 x2 x0 x1))
  have e19 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x3)) x1)) (e11 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = (op (op (op (op (op x1 x2) (op x1 x1)) x0) (op x1 x3)) x1)).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 x2) (op x1 x1)) x0) (op x1 x3)) x1) = x0))
  have e26 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 (op x1 x3)) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x3)) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e19 h x1 x2 x3)⟩) (d1 (op (op x4 (op x1 x3)) x1) x1 x2) x4 (e19 (op (op x4 (op x1 x3)) x1) x1 x2 x3)
  have e27 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 x2)) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e26 x1 x3 x2 x0) : (d1 (op (op x0 (op x1 x2)) x1) x1 x3) = x0)
  have e59 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e11 x0 x1 x0).symm) : (d1 (d1 x0 x0 x1) x0 x2) = (d1 (op (op (op x0 x1) (op x0 x0)) x0) x0 x2)).trans ((e27 (op x0 x1) x0 x0 x2) : (d1 (op (op (op x0 x1) (op x0 x0)) x0) x0 x2) = (op x0 x1)))
  have e62 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e19 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1 x2)).trans ((e27 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e83 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e59 x0 x1 x0).symm : (op x0 x1) = (d1 (d1 x0 x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e62 x0 x0 x2 x1).symm) : (d1 (d1 x0 x0 x1) x0 x0) = (d1 (d1 x0 x0 x2) x0 x0))).trans ((e59 x0 x2 x0) : (d1 (d1 x0 x0 x2) x0 x0) = (op x0 x2)))
  have e86 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x3 x1 x2) := fun x0 x1 x2 x3 => ((((e11 x1 x2 x0).symm : (d1 x0 x1 x2) = (op (op (op x1 x2) (op x1 x1)) x0)).trans ((e83 (op (op x1 x2) (op x1 x1)) x0 x3) : (op (op (op x1 x2) (op x1 x1)) x0) = (op (op (op x1 x2) (op x1 x1)) x3))).trans ((e11 x1 x2 x3) : (op (op (op x1 x2) (op x1 x1)) x3) = (d1 x3 x1 x2)))
  have e122 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e19 x0 x0 x0 x0).symm : x0 = (op (op (d1 x0 x0 x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (op (op h (op x0 x0)) x0)) (e86 x1 x0 x0 x0).symm) : (op (op (d1 x0 x0 x0) (op x0 x0)) x0) = (op (op (d1 x1 x0 x0) (op x0 x0)) x0))).trans ((e19 x1 x0 x0 x0) : (op (op (d1 x1 x0 x0) (op x0 x0)) x0) = x1))
  intro ua ub
  exact (e122 ua ua).symm.trans (e122 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
