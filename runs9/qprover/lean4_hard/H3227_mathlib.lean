import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op x2 (op x0 (op x2 x1))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op x2 (op x0 (op x2 x1)))))) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op x2 (op x1 (op x2 x0)))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x1 (op x0 (op x2 (op x1 (op x2 x0)))))) = x1)
  have e12 : ∀ (x0 x2 x3 : M), (op (op x0 x3) (op x0 (op x2 (op (op x0 x3) (op x2 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op x2 (op h (op x2 x0))))), (e6 x0 h x2)⟩) (op (op x0 x3) (op x0 (op x2 (op (op x0 x3) (op x2 x0))))) x3 (e6 x0 (op x0 x3) x2)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op x0 (op x0 (op x0 x1))))) := ⟨fun x0 x1 => (op x0 (op x1 (op x0 (op x0 (op x0 x1))))), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 (op x0 (op x0 x1))))) = (d1 x0 x1) := fun x0 x1 => ((e13 x0 x1).symm : (op x0 (op x1 (op x0 (op x0 (op x0 x1))))) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e13 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op x1 (op x1 (op x1 x0))))))).trans ((e6 x0 x1 x1) : (op x0 (op x1 (op x0 (op x1 (op x1 (op x1 x0)))))) = x1))
  have e16 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e13 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) x0)))))).trans ((e12 x0 (op x0 x1) x1) : (op (op x0 x1) (op x0 (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) x0))))) = x1))
  have e26 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 (op x0 (op x2 x1))))) = (d1 x0 x1) := fun x0 x1 x2 => (((e16 x1 (op x0 (op x1 (op x2 (op x0 (op x2 x1)))))).symm : (op x0 (op x1 (op x2 (op x0 (op x2 x1))))) = (d1 (op x1 (op x0 (op x1 (op x2 (op x0 (op x2 x1)))))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e6 x1 x0 x2)) : (d1 (op x1 (op x0 (op x1 (op x2 (op x0 (op x2 x1)))))) x1) = (d1 x0 x1)))
  have e35 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 (op x1 x0)))) = (d1 (d1 x1 x0) x1) := fun x0 x1 => (((e16 x1 (op x0 (op x1 (op x1 (op x1 x0))))).symm : (op x0 (op x1 (op x1 (op x1 x0)))) = (d1 (op x1 (op x0 (op x1 (op x1 (op x1 x0))))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e14 x1 x0)) : (d1 (op x1 (op x0 (op x1 (op x1 (op x1 x0))))) x1) = (d1 (d1 x1 x0) x1)))
  have e53 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (op x1 (op x2 (op x0 (op x2 x1)))) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e26 x0 x1 x2).symm) : (d1 (d1 x0 x1) x0) = (d1 (op x0 (op x1 (op x2 (op x0 (op x2 x1))))) x0)).trans ((e16 x0 (op x1 (op x2 (op x0 (op x2 x1))))) : (d1 (op x0 (op x1 (op x2 (op x0 (op x2 x1))))) x0) = (op x1 (op x2 (op x0 (op x2 x1))))))
  have e59 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d1 (d1 (d1 x0 x1) x0) x1) := fun x0 x1 => (((e16 x1 (op x0 (op x0 (op x0 x1)))).symm : (op x0 (op x0 (op x0 x1))) = (d1 (op x1 (op x0 (op x0 (op x0 x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e35 x1 x0)) : (d1 (op x1 (op x0 (op x0 (op x0 x1)))) x1) = (d1 (d1 (d1 x0 x1) x0) x1)))
  have e69 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 x2))) = (d1 (d1 (d1 x1 x2) x1) x2) := fun x0 x1 x2 => (((e16 x2 (op x0 (op x1 (op x0 x2)))).symm : (op x0 (op x1 (op x0 x2))) = (d1 (op x2 (op x0 (op x1 (op x0 x2)))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e53 x1 x2 x0).symm) : (d1 (op x2 (op x0 (op x1 (op x0 x2)))) x2) = (d1 (d1 (d1 x1 x2) x1) x2)))
  have e98 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op x1 (op x0 (op x1 x2)))))) = x0 := fun x0 x1 x2 => (((((e59 x0 (op x1 (op x0 (op x1 x2)))) : (op x0 (op x0 (op x0 (op x1 (op x0 (op x1 x2)))))) = (d1 (d1 (d1 x0 (op x1 (op x0 (op x1 x2)))) x0) (op x1 (op x0 (op x1 x2))))).trans ((e69 x2 x0 (op x1 (op x0 (op x1 x2)))).symm : (d1 (d1 (d1 x0 (op x1 (op x0 (op x1 x2)))) x0) (op x1 (op x0 (op x1 x2)))) = (op x2 (op x0 (op x2 (op x1 (op x0 (op x1 x2)))))))).trans ((congrArg (fun (h : M) => (op x2 h)) (e26 x0 x2 x1)) : (op x2 (op x0 (op x2 (op x1 (op x0 (op x1 x2)))))) = (op x2 (d1 x0 x2)))).trans ((e15 x2 x0) : (op x2 (d1 x0 x2)) = x0))
  have e186 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x0 h))) (e15 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op x0 (d1 x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (e26 x1 x0 x1).symm) : (op x0 (op x0 (op x0 (d1 x1 x0)))) = (op x0 (op x0 (op x0 (op x1 (op x0 (op x1 (op x1 (op x1 x0)))))))))).trans ((e98 x0 x1 (op x1 (op x1 x0))) : (op x0 (op x0 (op x0 (op x1 (op x0 (op x1 (op x1 (op x1 x0)))))))) = x0))
  have e229 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e15 x0 x1).symm) : (op x0 x1) = (op x0 (op x0 (d1 x1 x0)))).trans ((e186 x0 (d1 x1 x0)) : (op x0 (op x0 (d1 x1 x0))) = x0))
  have e240 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e229 x0 (d1 x1 x0)).symm : x0 = (op x0 (d1 x1 x0))).trans ((e15 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e240 ua ua).symm.trans (e240 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op x2 (op x0 (op x2 x1))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
