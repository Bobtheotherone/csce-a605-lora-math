import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op (op x2 x0) x1) (op x1 (op x3 (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op (op x2 x0) x1) (op x1 (op x3 (op x0 x1))))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op x1 x2) x0) (op x0 (op x3 (op x2 x0))))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op (op (op x1 x2) x0) (op x0 (op x3 (op x2 x0))))) = x2)
  have e7 : ∀ (x0 x1 x3 x4 : M), (op (op (op x1 (op x0 x4)) x0) (op x0 (op x3 (op (op x0 x4) x0)))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op x1 h) x0) (op x0 (op x3 (op h x0)))), (e4 x0 x1 h x3)⟩) (op (op (op x1 (op x0 x4)) x0) (op x0 (op x3 (op (op x0 x4) x0)))) x4 (e4 x0 x1 (op x0 x4) x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x0) x1) (op x1 (op x0 (op x0 x1)))) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) (op x1 (op x0 (op x0 x1)))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) (op x1 (op x0 (op x0 x1)))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op (op x0 x0) x1) (op x1 (op x0 (op x0 x1)))) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op (op x1 x1) x0) (op x0 (op x1 (op x1 x0)))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op (op (op x1 x1) x0) (op x0 (op x1 (op x1 x0))))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op (op x0 x1) (op x0 x1)) x0) (op x0 (op (op x0 x1) (op (op x0 x1) x0))))).trans ((e7 x0 (op x0 x1) (op x0 x1) x1) : (op (op (op (op x0 x1) (op x0 x1)) x0) (op x0 (op (op x0 x1) (op (op x0 x1) x0)))) = x1))
  have e20 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x2) (op x2 (op x3 (op x1 x2)))) = (d1 x1 x2) := fun x0 x1 x2 x3 => (((e11 x2 (op (op (op x0 x1) x2) (op x2 (op x3 (op x1 x2))))).symm : (op (op (op x0 x1) x2) (op x2 (op x3 (op x1 x2)))) = (d1 (op x2 (op (op (op x0 x1) x2) (op x2 (op x3 (op x1 x2))))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e4 x2 x0 x1 x3)) : (d1 (op x2 (op (op (op x0 x1) x2) (op x2 (op x3 (op x1 x2))))) x2) = (d1 x1 x2)))
  have e26 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op (op x0 x0) x1)) = (op x1 (op x0 (op x0 x1))) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (op x0 x0) x1))) (e9 x0 x1).symm) : (d1 (d1 x0 x1) (op (op x0 x0) x1)) = (d1 (op (op (op x0 x0) x1) (op x1 (op x0 (op x0 x1)))) (op (op x0 x0) x1))).trans ((e11 (op (op x0 x0) x1) (op x1 (op x0 (op x0 x1)))) : (d1 (op (op (op x0 x0) x1) (op x1 (op x0 (op x0 x1)))) (op (op x0 x0) x1)) = (op x1 (op x0 (op x0 x1)))))
  have e39 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x2 x0))) = (d1 (d1 x2 x0) (op (op x3 x2) x0)) := fun x0 x1 x2 x3 => (((e11 (op (op x3 x2) x0) (op x0 (op x1 (op x2 x0)))).symm : (op x0 (op x1 (op x2 x0))) = (d1 (op (op (op x3 x2) x0) (op x0 (op x1 (op x2 x0)))) (op (op x3 x2) x0))).trans ((congrArg (fun (h : M) => (d1 h (op (op x3 x2) x0))) (e20 x3 x2 x0 x1)) : (d1 (op (op (op x3 x2) x0) (op x0 (op x1 (op x2 x0)))) (op (op x3 x2) x0)) = (d1 (d1 x2 x0) (op (op x3 x2) x0))))
  have e57 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x1 x0))) = (op x0 (op x2 (op x1 x0))) := fun x0 x1 x2 => (((e26 x1 x0).symm : (op x0 (op x1 (op x1 x0))) = (d1 (d1 x1 x0) (op (op x1 x1) x0))).trans ((e39 x0 x2 x1 x1).symm : (d1 (d1 x1 x0) (op (op x1 x1) x0)) = (op x0 (op x2 (op x1 x0)))))
  have e65 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x2 (op x0 x1)) := fun x0 x1 x2 => ((((e11 x1 (op x0 (op x0 x1))).symm : (op x0 (op x0 x1)) = (d1 (op x1 (op x0 (op x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e57 x1 x0 x2)) : (d1 (op x1 (op x0 (op x0 x1))) x1) = (d1 (op x1 (op x2 (op x0 x1))) x1))).trans ((e11 x1 (op x2 (op x0 x1))) : (d1 (op x1 (op x2 (op x0 x1))) x1) = (op x2 (op x0 x1))))
  have e99 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 h)) (e10 x0 x1).symm) : (op x0 x1) = (op x0 (op x0 (d1 x1 x0)))).trans ((e65 x0 (d1 x1 x0) x2) : (op x0 (op x0 (d1 x1 x0))) = (op x2 (op x0 (d1 x1 x0))))).trans ((congrArg (fun (h : M) => (op x2 h)) (e10 x0 x1)) : (op x2 (op x0 (d1 x1 x0))) = (op x2 x1)))
  have e103 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op x2 x0)))) = (d1 x2 x0) := fun x0 x1 x2 => (((e65 x0 (op x1 (op x2 x0)) (op (op x0 x2) x0)) : (op x0 (op x0 (op x1 (op x2 x0)))) = (op (op (op x0 x2) x0) (op x0 (op x1 (op x2 x0))))).trans ((e20 x0 x2 x0 x1) : (op (op (op x0 x2) x0) (op x0 (op x1 (op x2 x0)))) = (d1 x2 x0)))
  have e141 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e99 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e10 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e359 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = x1 := fun x0 x1 x2 => (((((e103 (op x1 x2) x2 x0).symm : (d1 x0 (op x1 x2)) = (op (op x1 x2) (op (op x1 x2) (op x2 (op x0 (op x1 x2)))))).trans ((congrArg (fun (h : M) => (op (op x1 x2) (op (op x1 x2) h))) (e39 x2 x0 x1 x0)) : (op (op x1 x2) (op (op x1 x2) (op x2 (op x0 (op x1 x2))))) = (op (op x1 x2) (op (op x1 x2) (d1 (d1 x1 x2) (op (op x0 x1) x2)))))).trans ((congrArg (fun (h : M) => (op (op x1 x2) h)) (e141 (op x1 x2) (d1 x1 x2) (op (op x0 x1) x2))) : (op (op x1 x2) (op (op x1 x2) (d1 (d1 x1 x2) (op (op x0 x1) x2)))) = (op (op x1 x2) (d1 x1 x2)))).trans ((e141 (op x1 x2) x1 x2) : (op (op x1 x2) (d1 x1 x2)) = x1))
  have e377 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e359 x0 x0 (op x1 x0)).symm : x0 = (d1 x0 (op x0 (op x1 x0)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e65 x1 x0 x0).symm) : (d1 x0 (op x0 (op x1 x0))) = (d1 x0 (op x1 (op x1 x0))))).trans ((e359 x0 x1 (op x1 x0)) : (d1 x0 (op x1 (op x1 x0))) = x1))
  intro ua ub
  exact (e377 ua ua).symm.trans (e377 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op (op x2 x0) x1) (op x1 (op x3 (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
