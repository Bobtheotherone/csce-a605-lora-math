import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x2 x3) x1) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x2 x3) x1) x1)))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x1 (op x0 (op (op (op x2 x3) x0) x0)))) = x1)
  have e7 : ∀ (x0 x2 x3 x4 : M), (op (op x0 x4) (op x0 (op (op (op x2 x3) x0) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op (op (op x2 x3) x0) x0))), (e4 x0 h x2 x3)⟩) (op (op x0 x4) (op x0 (op (op (op x2 x3) x0) x0))) x4 (e4 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op (op x0 x0) x1) x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op (op x0 x0) x1) x1))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op (op (op x1 x1) x0) x0))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x1 (op x0 (op (op (op x1 x1) x0) x0)))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op (op (op (op x0 x1) (op x0 x1)) x0) x0)))).trans ((e7 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 x1) (op x0 (op (op (op (op x0 x1) (op x0 x1)) x0) x0))) = x1))
  have e12 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op x0 (op (op (op x2 x3) x0) x0))) = x1 := fun x0 x1 x2 x3 => ((e7 x0 x2 x3 x1) : (op (op x0 x1) (op x0 (op (op (op x2 x3) x0) x0))) = x1)
  have e13 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op (op x2 x0) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op (op h x0) x0))))) (e4 x0 x2 x0 x0).symm) : (op x0 (op x1 (op x0 (op (op x2 x0) x0)))) = (op x0 (op x1 (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) x0) x0)))) x0) x0))))).trans ((e4 x0 x1 x0 (op x2 (op x0 (op (op (op x0 x0) x0) x0)))) : (op x0 (op x1 (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) x0) x0)))) x0) x0)))) = x1))
  have e23 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) (op x0 (op (op h x0) x0)))) (e4 x0 x2 x0 x0).symm) : (op (op x0 x1) (op x0 (op (op x2 x0) x0))) = (op (op x0 x1) (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) x0) x0)))) x0) x0)))).trans ((e12 x0 x1 x0 (op x2 (op x0 (op (op (op x0 x0) x0) x0)))) : (op (op x0 x1) (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) x0) x0)))) x0) x0))) = x1))
  have e38 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x1) x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e11 x1 (op x0 (op x1 (op (op x2 x1) x1)))).symm : (op x0 (op x1 (op (op x2 x1) x1))) = (d1 (op x1 (op x0 (op x1 (op (op x2 x1) x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e13 x1 x0 x2)) : (d1 (op x1 (op x0 (op x1 (op (op x2 x1) x1)))) x1) = (d1 x0 x1)))
  have e45 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x0)) = (op x1 (op (op x2 x1) x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e23 x1 x0 x2).symm) : (d1 x0 (op x1 x0)) = (d1 (op (op x1 x0) (op x1 (op (op x2 x1) x1))) (op x1 x0))).trans ((e11 (op x1 x0) (op x1 (op (op x2 x1) x1))) : (d1 (op (op x1 x0) (op x1 (op (op x2 x1) x1))) (op x1 x0)) = (op x1 (op (op x2 x1) x1))))
  have e62 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d1 (d1 x2 (op x1 x2)) x1) := fun x0 x1 x2 => (((e11 x1 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d1 (op x1 (op (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e45 x2 x1 x0).symm) : (d1 (op x1 (op (op x0 x1) x1)) x1) = (d1 (d1 x2 (op x1 x2)) x1)))
  have e119 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => ((((e11 x1 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d1 (op x1 (op (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e45 x0 x1 x0).symm) : (d1 (op x1 (op (op x0 x1) x1)) x1) = (d1 (d1 x0 (op x1 x0)) x1))).trans ((e62 x2 x1 x0).symm : (d1 (d1 x0 (op x1 x0)) x1) = (op (op x2 x1) x1)))
  have e139 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x1) = (d1 (d1 x2 x1) x1) := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d1 h x1)) (e38 x0 x1 x0).symm) : (d1 (d1 x0 x1) x1) = (d1 (op x0 (op x1 (op (op x0 x1) x1))) x1)).trans ((e38 (op x0 (op x1 (op (op x0 x1) x1))) x1 x0).symm : (d1 (op x0 (op x1 (op (op x0 x1) x1))) x1) = (op (op x0 (op x1 (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1))))).trans ((e119 x0 (op x1 (op (op x0 x1) x1)) x2) : (op (op x0 (op x1 (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1))) = (op (op x2 (op x1 (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1))))).trans ((congrArg (fun (h : M) => (op h (op x1 (op (op x0 x1) x1)))) (e38 x2 x1 x0)) : (op (op x2 (op x1 (op (op x0 x1) x1))) (op x1 (op (op x0 x1) x1))) = (op (d1 x2 x1) (op x1 (op (op x0 x1) x1))))).trans ((e38 (d1 x2 x1) x1 x0) : (op (d1 x2 x1) (op x1 (op (op x0 x1) x1))) = (d1 (d1 x2 x1) x1)))
  have e163 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e10 x1 (d1 x0 x1)).symm : (d1 x0 x1) = (op x1 (d1 (d1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e139 x2 x1 x0).symm) : (op x1 (d1 (d1 x0 x1) x1)) = (op x1 (d1 (d1 x2 x1) x1)))).trans ((e10 x1 (d1 x2 x1)) : (op x1 (d1 (d1 x2 x1) x1)) = (d1 x2 x1)))
  have e178 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e10 x0 x0).symm : x0 = (op x0 (d1 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e163 x1 x0 x0).symm) : (op x0 (d1 x0 x0)) = (op x0 (d1 x1 x0)))).trans ((e10 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e178 ua ua).symm.trans (e178 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x2 x3) x1) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
