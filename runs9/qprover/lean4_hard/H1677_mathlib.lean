import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x2 (op (op x3 x0) x0)) (op x0 (op x1 x3)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x2 (op (op x3 x0) x0)) (op x0 (op x1 x3))))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op (op x2 x3) x3)) (op x3 (op x0 x2))))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op x0 (op (op x1 (op (op x2 x3) x3)) (op x3 (op x0 x2))))) = x3)
  have e7 : ∀ (x0 x1 x2 x4 : M), (op x0 (op (op x1 (op (op x2 (op x0 x4)) (op x0 x4))) (op (op x0 x4) (op x0 x2)))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op x1 (op (op x2 h) h)) (op h (op x0 x2)))), (e4 x0 x1 x2 h)⟩) (op x0 (op (op x1 (op (op x2 (op x0 x4)) (op x0 x4))) (op (op x0 x4) (op x0 x2)))) x4 (e4 x0 x1 x2 (op x0 x4))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 (op (op x0 x0) x0)) (op x0 (op x1 x0)))) := ⟨fun x0 x1 => (op x1 (op (op x0 (op (op x0 x0) x0)) (op x0 (op x1 x0)))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op x1 (op (op x1 x1) x1)) (op x1 (op x0 x1)))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 (op (op x1 x1) x1)) (op x1 (op x0 x1))))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op (op x0 x1) (op x0 (op x0 x1)))))).trans ((e7 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op (op x0 x1) (op x0 (op x0 x1))))) = x1))
  have e13 : ∀ (x0 x1 x2 x4 : M), (op (op x1 (op (op x2 (op x0 (op x0 x4))) (op x0 (op x0 x4)))) (op (op x0 (op x0 x4)) (op x0 x2))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op x1 (op (op x2 h) h)) (op h (op x0 x2))), (e4 x0 x1 x2 h)⟩) (op (op x1 (op (op x2 (op x0 (op x0 x4))) (op x0 (op x0 x4)))) (op (op x0 (op x0 x4)) (op x0 x2))) x4 (e4 x0 x1 x2 (op x0 (op x0 x4)))
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op (op x0 x0) x0)) (op x0 (op x1 x0))) := ⟨fun x0 x1 => (op (op x0 (op (op x0 x0) x0)) (op x0 (op x1 x0))), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e14 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op (op x1 (op (op x1 x1) x1)) (op x1 (op x0 x1)))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 (op (op x1 x1) x1)) (op x1 (op x0 x1))))) = x1))
  have e17 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e14 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) (op x0 (op x0 (op x0 x1)))))).trans ((e13 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) (op x0 (op x0 (op x0 x1))))) = x1))
  have e30 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op (op (d2 x2 x0) x0) x0)) x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 (op (op (d2 x2 x0) x0) x0)) h)))) (e16 x0 x2).symm) : (op x0 (op x0 (op (op x1 (op (op (d2 x2 x0) x0) x0)) x2))) = (op x0 (op x0 (op (op x1 (op (op (d2 x2 x0) x0) x0)) (op x0 (op x0 (d2 x2 x0))))))).trans ((e4 x0 x1 (d2 x2 x0) x0) : (op x0 (op x0 (op (op x1 (op (op (d2 x2 x0) x0) x0)) (op x0 (op x0 (d2 x2 x0)))))) = x0))
  have e36 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e10 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e17 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e57 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (d2 x1 x2) x2) x2)) x1) = (d2 x2 x2) := fun x0 x1 x2 => ((((e11 x2 (op (op x0 (op (op (d2 x1 x2) x2) x2)) x1)).symm : (op (op x0 (op (op (d2 x1 x2) x2) x2)) x1) = (d1 (op x2 (op (op x0 (op (op (d2 x1 x2) x2) x2)) x1)) x2)).trans ((e36 x2 (op x2 (op (op x0 (op (op (d2 x1 x2) x2) x2)) x1))).symm : (d1 (op x2 (op (op x0 (op (op (d2 x1 x2) x2) x2)) x1)) x2) = (d2 (op x2 (op x2 (op (op x0 (op (op (d2 x1 x2) x2) x2)) x1))) x2))).trans ((congrArg (fun (h : M) => (d2 h x2)) (e30 x2 x0 x1)) : (d2 (op x2 (op x2 (op (op x0 (op (op (d2 x1 x2) x2) x2)) x1))) x2) = (d2 x2 x2)))
  have e65 : ∀ (x0 x1 x2 : M), (d2 x0 x0) = (op (d2 x1 x1) x2) := fun x0 x1 x2 => (((e57 (op x0 (op (op (d2 (op (op (d2 x2 x0) x0) x0) x1) x1) x1)) x2 x0).symm : (d2 x0 x0) = (op (op (op x0 (op (op (d2 (op (op (d2 x2 x0) x0) x0) x1) x1) x1)) (op (op (d2 x2 x0) x0) x0)) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e57 x0 (op (op (d2 x2 x0) x0) x0) x1)) : (op (op (op x0 (op (op (d2 (op (op (d2 x2 x0) x0) x0) x1) x1) x1)) (op (op (d2 x2 x0) x0) x0)) x2) = (op (d2 x1 x1) x2)))
  have e66 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => (((e65 x0 x0 (op (d2 x0 x0) (op (op x0 (op (op x0 x1) x1)) (op x1 (op (d2 x0 x0) x0))))) : (d2 x0 x0) = (op (d2 x0 x0) (op (d2 x0 x0) (op (op x0 (op (op x0 x1) x1)) (op x1 (op (d2 x0 x0) x0)))))).trans ((e4 (d2 x0 x0) x0 x0 x1) : (op (d2 x0 x0) (op (d2 x0 x0) (op (op x0 (op (op x0 x1) x1)) (op x1 (op (d2 x0 x0) x0))))) = x1))
  intro ua ub
  exact (e66 ua ua).symm.trans (e66 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x2 (op (op x3 x0) x0)) (op x0 (op x1 x3)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
