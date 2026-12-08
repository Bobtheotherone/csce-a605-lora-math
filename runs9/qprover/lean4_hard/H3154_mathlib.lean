import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x0 x2) x0) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x0 x2) x0) x1)))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op (op (op x1 x2) x1) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x1 (op x0 (op (op (op x1 x2) x1) x0)))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op x0 x3) (op x0 (op (op (op (op x0 x3) x2) (op x0 x3)) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op (op (op h x2) h) x0))), (e4 x0 h x2)⟩) (op (op x0 x3) (op x0 (op (op (op (op x0 x3) x2) (op x0 x3)) x0))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op (op x0 x0) x0) x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op (op x0 x0) x0) x1))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op (op (op x1 x1) x1) x0))))).trans ((e4 x0 x1 x1) : (op x0 (op x1 (op x0 (op (op (op x1 x1) x1) x0)))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x0)))).trans ((e7 x0 (op x0 x1) x1) : (op (op x0 x1) (op x0 (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x0))) = x1))
  have e13 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op (op x2 x1) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op (op h x1) x0))))) (e4 x1 x2 x0).symm) : (op x0 (op x1 (op x0 (op (op x2 x1) x0)))) = (op x0 (op x1 (op x0 (op (op (op x1 (op x2 (op x1 (op (op (op x2 x0) x2) x1)))) x1) x0))))).trans ((e4 x0 x1 (op x2 (op x1 (op (op (op x2 x0) x2) x1)))) : (op x0 (op x1 (op x0 (op (op (op x1 (op x2 (op x1 (op (op (op x2 x0) x2) x1)))) x1) x0)))) = x1))
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x0) x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e11 x1 (op x0 (op x1 (op (op x2 x0) x1)))).symm : (op x0 (op x1 (op (op x2 x0) x1))) = (d1 (op x1 (op x0 (op x1 (op (op x2 x0) x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e13 x1 x0 x2)) : (d1 (op x1 (op x0 (op x1 (op (op x2 x0) x1)))) x1) = (d1 x0 x1)))
  have e43 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (op x1 (op (op x2 x0) x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e25 x0 x1 x2).symm) : (d1 (d1 x0 x1) x0) = (d1 (op x0 (op x1 (op (op x2 x0) x1))) x0)).trans ((e11 x0 (op x1 (op (op x2 x0) x1))) : (d1 (op x0 (op x1 (op (op x2 x0) x1))) x0) = (op x1 (op (op x2 x0) x1))))
  have e48 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d1 (d1 (d1 x1 x2) x1) x2) := fun x0 x1 x2 => (((e11 x2 (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d1 (op x2 (op (op x0 x1) x2)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e43 x1 x2 x0).symm) : (d1 (op x2 (op (op x0 x1) x2)) x2) = (d1 (d1 (d1 x1 x2) x1) x2)))
  have e57 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e48 x2 x0 x1).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 x0)) = (d1 (op (op x2 x0) x1) (op x2 x0))).trans ((e11 (op x2 x0) x1) : (d1 (op (op x2 x0) x1) (op x2 x0)) = x1))
  have e59 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => ((((e11 x2 (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d1 (op x2 (op (op x0 x1) x2)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e43 x1 x2 x0).symm) : (d1 (op x2 (op (op x0 x1) x2)) x2) = (d1 (d1 (d1 x1 x2) x1) x2))).trans ((e48 x3 x1 x2).symm : (d1 (d1 (d1 x1 x2) x1) x2) = (op (op x3 x1) x2)))
  have e65 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (d1 x2 (op x3 x1))) = x2 := fun x0 x1 x2 x3 => (((e59 x3 x1 (d1 x2 (op x3 x1)) x0).symm : (op (op x0 x1) (d1 x2 (op x3 x1))) = (op (op x3 x1) (d1 x2 (op x3 x1)))).trans ((e10 (op x3 x1) x2) : (op (op x3 x1) (d1 x2 (op x3 x1))) = x2))
  have e78 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 (op x2 (d1 x0 x3)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d1 x1 (op x2 (d1 x0 x3))))) (e10 x3 x0).symm) : (op x0 (d1 x1 (op x2 (d1 x0 x3)))) = (op (op x3 (d1 x0 x3)) (d1 x1 (op x2 (d1 x0 x3))))).trans ((e65 x3 (d1 x0 x3) x1 x2) : (op (op x3 (d1 x0 x3)) (d1 x1 (op x2 (d1 x0 x3)))) = x1))
  have e113 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (op x1 (d1 x2 x3))) = (d1 x0 x2) := fun x0 x1 x2 x3 => (((e11 x2 (d1 x0 (op x1 (d1 x2 x3)))).symm : (d1 x0 (op x1 (d1 x2 x3))) = (d1 (op x2 (d1 x0 (op x1 (d1 x2 x3)))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e78 x2 x0 x1 x3)) : (d1 (op x2 (d1 x0 (op x1 (d1 x2 x3)))) x2) = (d1 x0 x2)))
  obtain ⟨d2, e148⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 (d1 x1 x0) x1) x0) := ⟨fun x0 x1 => (d1 (d1 (d1 x1 x0) x1) x0), fun x0 x1 => rfl⟩
  have e149 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e148 x1 x0).symm : (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0))
  have e150 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e148 x0 x1)) : (d1 (d2 x0 x1) (op x2 x1)) = (d1 (d1 (d1 (d1 x1 x0) x1) x0) (op x2 x1))).trans ((e57 x1 x0 x2) : (d1 (d1 (d1 (d1 x1 x0) x1) x0) (op x2 x1)) = x0))
  have e166 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((((e57 x0 (op x0 (d1 x1 x2)) x0).symm : (op x0 (d1 x1 x2)) = (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) (op x0 (d1 x1 x2))) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e113 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) x0 x1 x2)) : (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) (op x0 (d1 x1 x2))) (op x0 x0)) = (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) x1) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 h x0) x1) (op x0 x0))) (e113 x0 x0 x1 x2)) : (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) x1) (op x0 x0)) = (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x0 x0)))).trans ((e57 x0 x1 x0) : (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x0 x0)) = x1))
  have e171 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e150 x2 x1 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1)))).trans ((e10 (op x0 x1) (d2 x2 x1)) : (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1))) = (d2 x2 x1)))
  have e189 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = (d1 (d1 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e149 x1 x0).symm) : (op x0 (d2 x0 x1)) = (op x0 (d1 (d1 (d1 x1 x0) x1) x0))).trans ((e10 x0 (d1 (d1 x1 x0) x1)) : (op x0 (d1 (d1 (d1 x1 x0) x1) x0)) = (d1 (d1 x1 x0) x1)))
  have e205 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h x2), (e166 x0 h x2)⟩) (d1 (op x0 x3) x2) x3 (e166 x0 (op x0 x3) x2)
  have e206 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((e205 x0 x2 x1) : (d1 (op x0 x1) x2) = x1)
  have e208 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e166 x1 x0 x2).symm) : (d1 x0 x1) = (d1 (op x1 (d1 x0 x2)) x1)).trans ((e11 x1 (d1 x0 x2)) : (d1 (op x1 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e226 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e208 (d2 x0 x1) (op x0 x1) x2).symm : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x1) (op x0 x1))).trans ((e150 x0 x1 x0) : (d1 (d2 x0 x1) (op x0 x1)) = x0))
  have e247 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x1 x0) := fun x0 x1 x2 => (((e171 x0 (d1 x1 x2) x0).symm : (d2 x0 (d1 x1 x2)) = (op (op x0 (d1 x1 x2)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e166 x0 x1 x2)) : (op (op x0 (d1 x1 x2)) x0) = (op x1 x0)))
  have e276 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((((e247 x0 x0 x1).symm : (op x0 x0) = (d2 x0 (d1 x0 x1))).trans ((e149 (d1 x0 x1) x0).symm : (d2 x0 (d1 x0 x1)) = (d1 (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 (d1 h (d1 x0 x1)) x0)) (e189 x1 x0).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x0) = (d1 (d1 (op x1 (d2 x1 x0)) (d1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e206 x1 (d2 x1 x0) (d1 x0 x1))) : (d1 (d1 (op x1 (d2 x1 x0)) (d1 x0 x1)) x0) = (d1 (d2 x1 x0) x0))).trans ((e226 x1 x0 x0) : (d1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e276 ua ua).symm.trans (e276 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x0 x2) x0) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
