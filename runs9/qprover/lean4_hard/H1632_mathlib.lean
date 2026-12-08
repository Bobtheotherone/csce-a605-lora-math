import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x0) x0) (op x1 (op (op x0 x2) (op x2 x3)))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x0) x0) (op x1 (op (op x0 x2) (op x2 x3)))) x2) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x1) (op x0 (op (op x1 x2) (op x2 x3)))) x2) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 x1) x1) (op x0 (op (op x1 x2) (op x2 x3)))) x2) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op x4 x2)) (op x4 x2)) (op x0 (op (op (op x4 x2) x2) (op x2 x3)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op (op x0 h) h) (op x0 (op (op h x2) (op x2 x3)))), (e2 x0 h x2 x3)⟩) (op (op (op x0 (op x4 x2)) (op x4 x2)) (op x0 (op (op (op x4 x2) x2) (op x2 x3)))) x4 (e2 x0 (op x4 x2) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x0) x0) (op x0 (op (op x0 x1) (op x1 x0)))) := ⟨fun x0 x1 => (op (op (op x0 x0) x0) (op x0 (op (op x0 x1) (op x1 x0)))), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op (op x0 x0) x0) (op x0 (op (op x0 x1) (op x1 x0)))) = (d1 x0 x1) := fun x0 x1 => ((e4 x0 x1).symm : (op (op (op x0 x0) x0) (op x0 (op (op x0 x1) (op x1 x0)))) = (d1 x0 x1))
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x0 x0) x0) (op x0 (op (op x0 x1) (op x1 x0)))) x1)).trans ((e2 x0 x0 x1 x0) : (op (op (op (op x0 x0) x0) (op x0 (op (op x0 x1) (op x1 x0)))) x1) = x0))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op x1 x2)) (op x0 (op (op (op x1 x2) x2) (op x2 x3)))) = x1 := fun x0 x1 x2 x3 => ((e3 x0 x2 x3 x1) : (op (op (op x0 (op x1 x2)) (op x1 x2)) (op x0 (op (op (op x1 x2) x2) (op x2 x3)))) = x1)
  have e34 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x1)) (op x1 x1)) (op x0 (d1 x1 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x1)) (op x1 x1)) (op x0 h))) (e5 x1 x2).symm) : (op (op (op x0 (op x1 x1)) (op x1 x1)) (op x0 (d1 x1 x2))) = (op (op (op x0 (op x1 x1)) (op x1 x1)) (op x0 (op (op (op x1 x1) x1) (op x1 (op (op x1 x2) (op x2 x1))))))).trans ((e8 x0 x1 x1 (op (op x1 x2) (op x2 x1))) : (op (op (op x0 (op x1 x1)) (op x1 x1)) (op x0 (op (op (op x1 x1) x1) (op x1 (op (op x1 x2) (op x2 x1)))))) = x1))
  have e43 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op (d1 x0 (op x1 x1)) (d1 x1 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x1)) (op (d1 x0 (op x1 x1)) (d1 x1 x2)))) (e6 x0 (op x1 x1)).symm) : (op (op x0 (op x1 x1)) (op (d1 x0 (op x1 x1)) (d1 x1 x2))) = (op (op (op (d1 x0 (op x1 x1)) (op x1 x1)) (op x1 x1)) (op (d1 x0 (op x1 x1)) (d1 x1 x2)))).trans ((e34 (d1 x0 (op x1 x1)) x1 x2) : (op (op (op (d1 x0 (op x1 x1)) (op x1 x1)) (op x1 x1)) (op (d1 x0 (op x1 x1)) (d1 x1 x2))) = x1))
  have e52 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 (d1 x0 (op x1 x1)) (op x1 x1)) (d1 x1 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (d1 (d1 x0 (op x1 x1)) (op x1 x1)) (d1 x1 x2)))) (e6 x0 (op x1 x1)).symm) : (op x0 (op (d1 (d1 x0 (op x1 x1)) (op x1 x1)) (d1 x1 x2))) = (op (op (d1 x0 (op x1 x1)) (op x1 x1)) (op (d1 (d1 x0 (op x1 x1)) (op x1 x1)) (d1 x1 x2)))).trans ((e43 (d1 x0 (op x1 x1)) x1 x2) : (op (op (d1 x0 (op x1 x1)) (op x1 x1)) (op (d1 (d1 x0 (op x1 x1)) (op x1 x1)) (d1 x1 x2))) = x1))
  have e263 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x1) (op x0 (op (op x1 x2) x3))) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x1) (op x0 (op (op x1 x2) h))) x2)) (e52 x2 x3 x0).symm) : (op (op (op (op x0 x1) x1) (op x0 (op (op x1 x2) x3))) x2) = (op (op (op (op x0 x1) x1) (op x0 (op (op x1 x2) (op x2 (op (d1 (d1 x2 (op x3 x3)) (op x3 x3)) (d1 x3 x0)))))) x2)).trans ((e2 x0 x1 x2 (op (d1 (d1 x2 (op x3 x3)) (op x3 x3)) (d1 x3 x0))) : (op (op (op (op x0 x1) x1) (op x0 (op (op x1 x2) (op x2 (op (d1 (d1 x2 (op x3 x3)) (op x3 x3)) (d1 x3 x0)))))) x2) = x1))
  have e409 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x1) (op x0 x2)) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x1) (op x0 h)) x3)) (e52 (op x1 x3) x2 x0).symm) : (op (op (op (op x0 x1) x1) (op x0 x2)) x3) = (op (op (op (op x0 x1) x1) (op x0 (op (op x1 x3) (op (d1 (d1 (op x1 x3) (op x2 x2)) (op x2 x2)) (d1 x2 x0))))) x3)).trans ((e263 x0 x1 x3 (op (d1 (d1 (op x1 x3) (op x2 x2)) (op x2 x2)) (d1 x2 x0))) : (op (op (op (op x0 x1) x1) (op x0 (op (op x1 x3) (op (d1 (d1 (op x1 x3) (op x2 x2)) (op x2 x2)) (d1 x2 x0))))) x3) = x1))
  have e453 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e43 (op (op x0 x1) x1) x0 x0).symm : x0 = (op (op (op (op x0 x1) x1) (op x0 x0)) (op (d1 (op (op x0 x1) x1) (op x0 x0)) (d1 x0 x0)))).trans ((e409 x0 x1 x0 (op (d1 (op (op x0 x1) x1) (op x0 x0)) (d1 x0 x0))) : (op (op (op (op x0 x1) x1) (op x0 x0)) (op (d1 (op (op x0 x1) x1) (op x0 x0)) (d1 x0 x0))) = x1))
  intro ua ub
  exact (e453 ua ua).symm.trans (e453 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x0) x0) (op x1 (op (op x0 x2) (op x2 x3)))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
