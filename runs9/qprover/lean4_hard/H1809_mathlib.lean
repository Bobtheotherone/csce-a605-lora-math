import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x2) x0) x2) (op x1 x2)) (op x2 x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x2) x0) x2) (op x1 x2)) (op x2 x0)) x2) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x1) (op x0 x1)) (op x1 x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op (op x0 x1) x2) x1) (op x0 x1)) (op x1 x2)) x1) = x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op (op x0 x1) x0) x1) (op x0 x1)) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op (op (op x0 x1) x0) x1) (op x0 x1)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e10 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op (op x0 x1) x0) x1) (op x0 x1)) (op x1 x0)) x1)).trans ((e4 x0 x1 x0) : (op (op (op (op (op (op x0 x1) x0) x1) (op x0 x1)) (op x1 x0)) x1) = x0))
  have e20 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) (op x2 x1)) x2) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) x2) h) (op x2 x1)) x2)) (e4 x0 x2 x0).symm) : (op (op (op (op (op x0 x1) x2) x0) (op x2 x1)) x2) = (op (op (op (op (op x0 x1) x2) (op (op (op (op (op (op x0 x2) x0) x2) (op x0 x2)) (op x2 x0)) x2)) (op x2 x1)) x2)).trans ((congrArg (fun (h : M) => (op (op (op (op (op h x1) x2) (op (op (op (op (op (op x0 x2) x0) x2) (op x0 x2)) (op x2 x0)) x2)) (op x2 x1)) x2)) (e4 x0 x2 x0).symm) : (op (op (op (op (op x0 x1) x2) (op (op (op (op (op (op x0 x2) x0) x2) (op x0 x2)) (op x2 x0)) x2)) (op x2 x1)) x2) = (op (op (op (op (op (op (op (op (op (op (op x0 x2) x0) x2) (op x0 x2)) (op x2 x0)) x2) x1) x2) (op (op (op (op (op (op x0 x2) x0) x2) (op x0 x2)) (op x2 x0)) x2)) (op x2 x1)) x2))).trans ((e4 (op (op (op (op (op x0 x2) x0) x2) (op x0 x2)) (op x2 x0)) x2 x1) : (op (op (op (op (op (op (op (op (op (op (op x0 x2) x0) x2) (op x0 x2)) (op x2 x0)) x2) x1) x2) (op (op (op (op (op (op x0 x2) x0) x2) (op x0 x2)) (op x2 x0)) x2)) (op x2 x1)) x2) = x1))
  have e37 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op x3 x2)) x2) x0) (op x2 (op x3 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op (op (op x0 h) x2) x0) (op x2 h)), (e20 x0 h x2)⟩) (op (op (op (op x0 (op x3 x2)) x2) x0) (op x2 (op x3 x2))) x3 (e20 x0 (op x3 x2) x2)
  have e38 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) x2) x0) (op x2 (op x1 x2))) = x1 := fun x0 x1 x2 => ((e37 x0 x2 x1) : (op (op (op (op x0 (op x1 x2)) x2) x0) (op x2 (op x1 x2))) = x1)
  have e61 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x1 x1)) x1)) (e38 x1 x0 x1).symm) : (op (op x0 (op x1 x1)) x1) = (op (op (op (op (op (op x1 (op x0 x1)) x1) x1) (op x1 (op x0 x1))) (op x1 x1)) x1)).trans ((e20 (op x1 (op x0 x1)) x1 x1) : (op (op (op (op (op (op x1 (op x0 x1)) x1) x1) (op x1 (op x0 x1))) (op x1 x1)) x1) = x1))
  have e69 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e12 x0 (op x1 x1)).symm) : (op x0 x1) = (op (op (d1 x0 (op x1 x1)) (op x1 x1)) x1)).trans ((e61 (d1 x0 (op x1 x1)) x1) : (op (op (d1 x0 (op x1 x1)) (op x1 x1)) x1) = x1))
  have e87 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e69 (d1 x1 x0) x0).symm : x0 = (op (d1 x1 x0) x0)).trans ((e12 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e87 ua ua).symm.trans (e87 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x2) x0) x2) (op x1 x2)) (op x2 x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
