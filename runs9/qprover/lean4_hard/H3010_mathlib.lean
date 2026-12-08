import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x1 x2) x0) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x1 x2) x0) (op x1 x1)))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x0 x2) x1) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x0 x2) x1) (op x0 x0)))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op (op (op x0 x2) (op x0 x3)) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op (op (op x0 x2) h) (op x0 x0))), (e4 x0 h x2)⟩) (op (op (op x0 x3) x0) (op (op (op x0 x2) (op x0 x3)) (op x0 x0))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op (op x1 x0) x0) (op x1 x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op (op (op x1 x0) x0) (op x1 x1))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 x0) (op (op (op x0 x1) x1) (op x0 x0))))).trans ((e4 x0 x1 x1) : (op x0 (op (op x1 x0) (op (op (op x0 x1) x1) (op x0 x0)))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) x0) (op (op (op x0 (op x0 x1)) (op x0 x1)) (op x0 x0)))).trans ((e7 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (op (op (op x0 (op x0 x1)) (op x0 x1)) (op x0 x0))) = x1))
  have e13 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x1) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x1) (op x0 x0))))) (e4 x0 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x1) (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (op x0 (op (op x2 x0) (op (op (op x0 x0) x2) (op x0 x0)))) x1) (op x0 x0))))).trans ((e4 x0 x1 (op (op x2 x0) (op (op (op x0 x0) x2) (op x0 x0)))) : (op x0 (op (op x1 x0) (op (op (op x0 (op (op x2 x0) (op (op (op x0 x0) x2) (op x0 x0)))) x1) (op x0 x0)))) = x1))
  have e35 : ∀ (x0 x1 x2 : M), (op x0 (op (op (d1 x1 x2) x0) (op x1 (op x0 x0)))) = (d1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (d1 x1 x2) x0) (op h (op x0 x0))))) (e10 x2 x1).symm) : (op x0 (op (op (d1 x1 x2) x0) (op x1 (op x0 x0)))) = (op x0 (op (op (d1 x1 x2) x0) (op (op x2 (d1 x1 x2)) (op x0 x0))))).trans ((e13 x0 (d1 x1 x2) x2) : (op x0 (op (op (d1 x1 x2) x0) (op (op x2 (d1 x1 x2)) (op x0 x0)))) = (d1 x1 x2)))
  have e36 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x0) (op x1 x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e11 x1 (op (op x0 x1) (op (op x2 x0) (op x1 x1)))).symm : (op (op x0 x1) (op (op x2 x0) (op x1 x1))) = (d1 (op x1 (op (op x0 x1) (op (op x2 x0) (op x1 x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e13 x1 x0 x2)) : (d1 (op x1 (op (op x0 x1) (op (op x2 x0) (op x1 x1)))) x1) = (d1 x0 x1)))
  have e43 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x2)) = (d1 (d1 x1 x2) (op x1 x2)) := fun x0 x1 x2 => (((e11 (op x1 x2) (op (op x0 x1) (op x2 x2))).symm : (op (op x0 x1) (op x2 x2)) = (d1 (op (op x1 x2) (op (op x0 x1) (op x2 x2))) (op x1 x2))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e36 x1 x2 x0)) : (d1 (op (op x1 x2) (op (op x0 x1) (op x2 x2))) (op x1 x2)) = (d1 (d1 x1 x2) (op x1 x2))))
  have e50 : ∀ (x0 : M), (d1 (d1 x0 (op x0 x0)) (op x0 (op x0 x0))) = (d1 x0 x0) := fun x0 => (((e43 x0 x0 (op x0 x0)).symm : (d1 (d1 x0 (op x0 x0)) (op x0 (op x0 x0))) = (op (op x0 x0) (op (op x0 x0) (op x0 x0)))).trans ((e36 x0 x0 x0) : (op (op x0 x0) (op (op x0 x0) (op x0 x0))) = (d1 x0 x0)))
  have e80 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 (d1 x1 x1) (op x1 x1))) = (d1 x1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e43 x1 x1 x1).symm) : (op (op x0 x1) (d1 (d1 x1 x1) (op x1 x1))) = (op (op x0 x1) (op (op x1 x1) (op x1 x1)))).trans ((e43 x0 x1 (op x1 x1)) : (op (op x0 x1) (op (op x1 x1) (op x1 x1))) = (d1 (d1 x1 (op x1 x1)) (op x1 (op x1 x1))))).trans ((e50 x1) : (d1 (d1 x1 (op x1 x1)) (op x1 (op x1 x1))) = (d1 x1 x1)))
  have e101 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x1) (op x1 x1))) = (d1 x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e43 x2 x1 x1)) : (op (op x0 x1) (op (op x2 x1) (op x1 x1))) = (op (op x0 x1) (d1 (d1 x1 x1) (op x1 x1)))).trans ((e80 x0 x1) : (op (op x0 x1) (d1 (d1 x1 x1) (op x1 x1))) = (d1 x1 x1)))
  have e375 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => (((((e35 x0 (op x0 x0) x1).symm : (d1 (op x0 x0) x1) = (op x0 (op (op (d1 (op x0 x0) x1) x0) (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e43 (d1 (op x0 x0) x1) x0 (op x0 x0))) : (op x0 (op (op (d1 (op x0 x0) x1) x0) (op (op x0 x0) (op x0 x0)))) = (op x0 (d1 (d1 x0 (op x0 x0)) (op x0 (op x0 x0)))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e50 x0)) : (op x0 (d1 (d1 x0 (op x0 x0)) (op x0 (op x0 x0)))) = (op x0 (d1 x0 x0)))).trans ((e10 x0 x0) : (op x0 (d1 x0 x0)) = x0))
  have e386 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((((e35 x1 (op x0 x1) x2).symm : (d1 (op x0 x1) x2) = (op x1 (op (op (d1 (op x0 x1) x2) x1) (op (op x0 x1) (op x1 x1))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e101 (d1 (op x0 x1) x2) x1 x0)) : (op x1 (op (op (d1 (op x0 x1) x2) x1) (op (op x0 x1) (op x1 x1)))) = (op x1 (d1 x1 x1)))).trans ((e10 x1 x1) : (op x1 (d1 x1 x1)) = x1))
  have e399 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => (((e10 x1 (op x0 x0)).symm : (op x0 x0) = (op x1 (d1 (op x0 x0) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e375 x0 x1)) : (op x1 (d1 (op x0 x0) x1)) = (op x1 x0)))
  have e456 : ∀ (x0 x2 x3 : M), (op x0 (d1 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op x0 h), (e386 x0 h x2)⟩) (op x0 (d1 x3 x2)) x3 (e386 x0 (d1 x3 x2) x2)
  have e457 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => ((e456 x0 x2 x1) : (op x0 (d1 x1 x2)) = x1)
  have e509 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = x2 := fun x0 x1 x2 => ((((((e35 x2 x0 x1).symm : (d1 x0 x1) = (op x2 (op (op (d1 x0 x1) x2) (op x0 (op x2 x2))))).trans ((congrArg (fun (h : M) => (op x2 (op (op (d1 x0 x1) x2) h))) (e399 (op x2 x2) x0).symm) : (op x2 (op (op (d1 x0 x1) x2) (op x0 (op x2 x2)))) = (op x2 (op (op (d1 x0 x1) x2) (op (op x2 x2) (op x2 x2)))))).trans ((congrArg (fun (h : M) => (op x2 (op (op (d1 x0 x1) x2) h))) (e43 x2 x2 x2)) : (op x2 (op (op (d1 x0 x1) x2) (op (op x2 x2) (op x2 x2)))) = (op x2 (op (op (d1 x0 x1) x2) (d1 (d1 x2 x2) (op x2 x2)))))).trans ((congrArg (fun (h : M) => (op x2 h)) (e457 (op (d1 x0 x1) x2) (d1 x2 x2) (op x2 x2))) : (op x2 (op (op (d1 x0 x1) x2) (d1 (d1 x2 x2) (op x2 x2)))) = (op x2 (d1 x2 x2)))).trans ((e457 x2 x2 x2) : (op x2 (d1 x2 x2)) = x2))
  intro ua ub
  exact (e509 ua ua ua).symm.trans (e509 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x1 x2) x0) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
