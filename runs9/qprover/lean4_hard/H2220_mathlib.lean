import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 (op (op x0 x0) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 (op (op x0 x0) x0)) x1))) := e0
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op (op x2 x2) x2)) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 (op (op x2 x2) x2)) x0))) = x2)
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e21 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e20 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e125 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (d1 x2)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 h) x0)))) (e21 x2).symm) : (op x0 (op x0 (op (op x1 (d1 x2)) x0))) = (op x0 (op x0 (op (op x1 (op (op x2 x2) x2)) x0)))).trans ((e10 x0 x1 x2) : (op x0 (op x0 (op (op x1 (op (op x2 x2) x2)) x0))) = x2))
  have e132 : ∀ (x0 x1 x3 : M), (op (op x1 (d1 (op x0 (op x0 x3)))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op x1 (d1 h)) x0), (e125 x0 x1 h)⟩) (op (op x1 (d1 (op x0 (op x0 x3)))) x0) x3 (e125 x0 x1 (op x0 (op x0 x3)))
  have e137 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 (op x1 (op x1 x2)))) x1) = x2 := fun x0 x1 x2 => ((e132 x1 x0 x2) : (op (op x0 (d1 (op x1 (op x1 x2)))) x1) = x2)
  have e318 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e137 x0 (d1 x2) x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (op (op x0 (d1 (op (d1 x2) (op (d1 x2) x1)))) (d1 x2)) x0)))).trans ((e125 x0 (op x0 (d1 (op (d1 x2) (op (d1 x2) x1)))) x2) : (op x0 (op x0 (op (op (op x0 (d1 (op (d1 x2) (op (d1 x2) x1)))) (d1 x2)) x0))) = x2))
  intro ua ub
  exact (e318 ua ua ua).symm.trans (e318 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 (op (op x0 x0) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
