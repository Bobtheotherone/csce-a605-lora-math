import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op x2 (op x3 x0)) (op (op x1 x1) x0))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op x2 (op x3 x0)) (op (op x1 x1) x0))) x1)) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op x2 (op x3 x1)) (op (op x0 x0) x1))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op x2 (op x3 x1)) (op (op x0 x0) x1))) x0)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op x0 (op x0 x0)) (op (op x1 x1) x0))) x1) := ⟨fun x0 x1 => (op (op x0 (op (op x0 (op x0 x0)) (op (op x1 x1) x0))) x1), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op (op x1 (op x1 x1)) (op (op x0 x0) x1))) x0))).trans ((e4 x0 x1 x1 x1) : (op x0 (op (op x1 (op (op x1 (op x1 x1)) (op (op x0 x0) x1))) x0)) = x1))
  have e19 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 (op (op x0 x0) x1))) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h (op (op x0 x0) x1))) x0))) (e4 x1 x2 x0 x0).symm) : (op x0 (op (op x1 (op x2 (op (op x0 x0) x1))) x0)) = (op x0 (op (op x1 (op (op x1 (op (op x2 (op (op x0 (op x0 x2)) (op (op x1 x1) x2))) x1)) (op (op x0 x0) x1))) x0))).trans ((e4 x0 x1 x1 (op x2 (op (op x0 (op x0 x2)) (op (op x1 x1) x2)))) : (op x0 (op (op x1 (op (op x1 (op (op x2 (op (op x0 (op x0 x2)) (op (op x1 x1) x2))) x1)) (op (op x0 x0) x1))) x0)) = x1))
  have e55 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x2 (op (op x0 x0) (op x0 x3)))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x2 (op (op x0 x0) h))) x0), (e19 x0 h x2)⟩) (op (op (op x0 x3) (op x2 (op (op x0 x0) (op x0 x3)))) x0) x3 (e19 x0 (op x0 x3) x2)
  have e56 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x2 (op (op x0 x0) (op x0 x1)))) x0) = x1 := fun x0 x1 x2 => ((e55 x0 x2 x1) : (op (op (op x0 x1) (op x2 (op (op x0 x0) (op x0 x1)))) x0) = x1)
  have e73 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 h) x0))) (e56 (op (op x0 x0) x1) x2 x0).symm) : (op x0 (op (op x1 x2) x0)) = (op x0 (op (op x1 (op (op (op (op (op x0 x0) x1) x2) (op x0 (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) (op (op (op x0 x0) x1) x2)))) (op (op x0 x0) x1))) x0))).trans ((e19 x0 x1 (op (op (op (op x0 x0) x1) x2) (op x0 (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) (op (op (op x0 x0) x1) x2))))) : (op x0 (op (op x1 (op (op (op (op (op x0 x0) x1) x2) (op x0 (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) (op (op (op x0 x0) x1) x2)))) (op (op x0 x0) x1))) x0)) = x1))
  have e79 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e10 x2 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x2 (d1 x1 x2)) x0))).trans ((e73 x0 x2 (d1 x1 x2)) : (op x0 (op (op x2 (d1 x1 x2)) x0)) = x2))
  intro ua ub
  exact (e79 ua ua ua).symm.trans (e79 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op x2 (op x3 x0)) (op (op x1 x1) x0))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
