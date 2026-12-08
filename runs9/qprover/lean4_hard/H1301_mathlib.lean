import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x3))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x3))) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 (op x3 x3))) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 (op x3 x3))) x0) = x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1))
  have e17 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0 x1) x2) = (d1 x2 (op x0 x1) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e11 x0 x1 (op x0 x1)).symm) : (op (d1 (op x0 x1) x0 x1) x2) = (op (op (op (op x0 x1) x0) (op x0 x1)) x2)).trans ((e11 (op x0 x1) x0 x2) : (op (op (op (op x0 x1) x0) (op x0 x1)) x2) = (d1 x2 (op x0 x1) x0)))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 (op x3 x3))) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 (op x3 x3))) x1)) (e11 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 (op x3 x3))) x1) = (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x3))) x1)).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x3))) x1) = x0))
  have e23 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 x1) x1 x2) (op x1 (op x3 x3))) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 (op x3 x3))), (e22 h x1 x2 x3)⟩) (op (d1 (op x4 x1) x1 x2) (op x1 (op x3 x3))) x4 (e22 (op x4 x1) x1 x2 x3)
  obtain ⟨d2, e24⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) (op x1 (op x0 x0))) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op x1 (op x0 x0))), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e24 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) (op x1 (op (op x0 x1) (op x0 x1))))).trans ((e23 x1 (op x0 x1) (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) (op x1 (op (op x0 x1) (op x0 x1)))) = x0))
  have e28 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 x1) x1 x2) (op x1 (op x3 x3))) = x0 := fun x0 x1 x2 x3 => ((e23 x1 x2 x3 x0) : (op (d1 (op x0 x1) x1 x2) (op x1 (op x3 x3))) = x0)
  have e45 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d2 (d1 x2 x0 x1) x2) := fun x0 x1 x2 => (((e27 (op (op x0 x1) x0) x2).symm : (op (op x0 x1) x0) = (d2 (op (op (op x0 x1) x0) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e11 x0 x1 x2)) : (d2 (op (op (op x0 x1) x0) x2) x2) = (d2 (d1 x2 x0 x1) x2)))
  have e64 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) (op x0 x0) x0) = x0 := fun x0 x1 => (((e17 x0 x0 (op x0 (op x1 x1))).symm : (d1 (op x0 (op x1 x1)) (op x0 x0) x0) = (op (d1 (op x0 x0) x0 x0) (op x0 (op x1 x1)))).trans ((e28 x0 x0 x0 x1) : (op (d1 (op x0 x0) x0 x0) (op x0 (op x1 x1))) = x0))
  have e137 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) (op x1 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op x0 x0) (op x1 x1)))) (e64 x0 x0).symm) : (op x0 (op (op x0 x0) (op x1 x1))) = (op (d1 (op x0 (op x0 x0)) (op x0 x0) x0) (op (op x0 x0) (op x1 x1)))).trans ((e28 x0 (op x0 x0) x0 x1) : (op (d1 (op x0 (op x0 x0)) (op x0 x0) x0) (op (op x0 x0) (op x1 x1))) = x0))
  have e148 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d1 x0 x1 x2) h) x1)) (e137 x1 x1).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (d1 x0 x1 x2) (op x1 (op (op x1 x1) (op x1 x1)))) x1)).trans ((e22 x0 x1 x2 (op x1 x1)) : (op (op (d1 x0 x1 x2) (op x1 (op (op x1 x1) (op x1 x1)))) x1) = x0))
  have e158 : ∀ (x0 : M), (op x0 (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e137 (op x0 x0) (op x0 x0)).symm) : (op x0 (op x0 x0)) = (op x0 (op (op x0 x0) (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))))).trans ((e137 x0 (op (op x0 x0) (op x0 x0))) : (op x0 (op (op x0 x0) (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))))) = x0))
  have e192 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = x0 := fun x0 x1 => (((((e148 (op x0 (op x1 x1)) (op x0 x0) x0).symm : (op x0 (op x1 x1)) = (op (op (d1 (op x0 (op x1 x1)) (op x0 x0) x0) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (op (op h (op x0 x0)) (op x0 x0))) (e64 x0 x1)) : (op (op (d1 (op x0 (op x1 x1)) (op x0 x0) x0) (op x0 x0)) (op x0 x0)) = (op (op x0 (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e158 x0)) : (op (op x0 (op x0 x0)) (op x0 x0)) = (op x0 (op x0 x0)))).trans ((e158 x0) : (op x0 (op x0 x0)) = x0))
  have e207 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x1) x2) = x0 := fun x0 x1 x2 => ((((e192 (d1 x0 (op x1 x1) x2) x1).symm : (d1 x0 (op x1 x1) x2) = (op (d1 x0 (op x1 x1) x2) (op x1 x1))).trans ((e192 (op (d1 x0 (op x1 x1) x2) (op x1 x1)) x1).symm : (op (d1 x0 (op x1 x1) x2) (op x1 x1)) = (op (op (d1 x0 (op x1 x1) x2) (op x1 x1)) (op x1 x1)))).trans ((e148 x0 (op x1 x1) x2) : (op (op (d1 x0 (op x1 x1) x2) (op x1 x1)) (op x1 x1)) = x0))
  have e214 : ∀ (x0 x1 x2 : M), (d2 x0 x0) = (op (op x1 x1) x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 h x0)) (e207 x0 x1 x2).symm) : (d2 x0 x0) = (d2 (d1 x0 (op x1 x1) x2) x0)).trans ((e45 (op x1 x1) x2 x0).symm : (d2 (d1 x0 (op x1 x1) x2) x0) = (op (op (op x1 x1) x2) (op x1 x1)))).trans ((e192 (op (op x1 x1) x2) x1) : (op (op (op x1 x1) x2) (op x1 x1)) = (op (op x1 x1) x2)))
  have e219 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (op h x1)) (e192 (d2 x0 x0) x0).symm) : (op (d2 x0 x0) x1) = (op (op (d2 x0 x0) (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (op (op h (op x0 x0)) x1)) (e214 x0 x0 x0)) : (op (op (d2 x0 x0) (op x0 x0)) x1) = (op (op (op (op x0 x0) x0) (op x0 x0)) x1))).trans ((e11 (op x0 x0) x0 x1) : (op (op (op (op x0 x0) x0) (op x0 x0)) x1) = (d1 x1 (op x0 x0) x0))).trans ((e207 x1 x0 x0) : (d1 x1 (op x0 x0) x0) = x1))
  have e237 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => ((((e214 x0 (d2 x0 x0) x1) : (d2 x0 x0) = (op (op (d2 x0 x0) (d2 x0 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e219 x0 (d2 x0 x0))) : (op (op (d2 x0 x0) (d2 x0 x0)) x1) = (op (d2 x0 x0) x1))).trans ((e219 x0 x1) : (op (d2 x0 x0) x1) = x1))
  intro ua ub
  exact (e237 ua ua).symm.trans (e237 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 (op x3 x3))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
