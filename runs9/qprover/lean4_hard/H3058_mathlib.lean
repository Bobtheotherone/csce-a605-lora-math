import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x0 (op (op x0 x1) (op (op x2 x3) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x0 (op (op x0 x1) (op (op x2 x3) x1))))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x2 x3) x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x2 x3) x0))))) = x1)
  have e7 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op x0 x4) (op (op (op x0 x4) x0) (op (op x2 x3) x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h (op (op h x0) (op (op x2 x3) x0)))), (e4 x0 h x2 x3)⟩) (op x0 (op (op x0 x4) (op (op (op x0 x4) x0) (op (op x2 x3) x0)))) x4 (e4 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x0 (op (op x0 x1) (op (op x0 x0) x1)))) := ⟨fun x0 x1 => (op x1 (op x0 (op (op x0 x1) (op (op x0 x0) x1)))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x1 x1) x0)))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x1 x1) x0))))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op x0 x1) (op (op (op x0 x1) x0) (op (op (op x0 x1) (op x0 x1)) x0))))).trans ((e7 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op x0 x1) (op (op (op x0 x1) x0) (op (op (op x0 x1) (op x0 x1)) x0)))) = x1))
  have e13 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x0 x4)) (op (op (op x0 (op x0 x4)) x0) (op (op x2 x3) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op h (op (op h x0) (op (op x2 x3) x0))), (e4 x0 h x2 x3)⟩) (op (op x0 (op x0 x4)) (op (op (op x0 (op x0 x4)) x0) (op (op x2 x3) x0))) x4 (e4 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 x1) (op (op x0 x0) x1))) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) (op (op x0 x0) x1))), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e14 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x1 x1) x0)))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x1 x1) x0))))) = x1))
  have e17 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e14 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) x0) (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0)))).trans ((e13 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) x0) (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0))) = x1))
  have e19 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x1 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x1 (op (op x1 x0) (op h x0)))))) (e4 x0 x2 x0 x0).symm) : (op x0 (op x0 (op x1 (op (op x1 x0) (op x2 x0))))) = (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 (op x0 (op x2 (op (op x2 x0) (op (op x0 x0) x0))))) x0)))))).trans ((e4 x0 x1 x0 (op x0 (op x2 (op (op x2 x0) (op (op x0 x0) x0))))) : (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 (op x0 (op x2 (op (op x2 x0) (op (op x0 x0) x0))))) x0))))) = x1))
  have e30 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e11 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e16 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e34 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e10 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e17 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e59 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = (d2 (d1 x0 x1) x1) := fun x0 x1 => (((e34 x1 (d2 x0 x1)).symm : (d1 (d2 x0 x1) x1) = (d2 (op x1 (d2 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e30 x1 x0)) : (d2 (op x1 (d2 x0 x1)) x1) = (d2 (d1 x0 x1) x1)))
  have e84 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op x2 x1))) = (d2 x0 x1) := fun x0 x1 x2 => ((((e11 x1 (op x0 (op (op x0 x1) (op x2 x1)))).symm : (op x0 (op (op x0 x1) (op x2 x1))) = (d1 (op x1 (op x0 (op (op x0 x1) (op x2 x1)))) x1)).trans ((e34 x1 (op x1 (op x0 (op (op x0 x1) (op x2 x1))))).symm : (d1 (op x1 (op x0 (op (op x0 x1) (op x2 x1)))) x1) = (d2 (op x1 (op x1 (op x0 (op (op x0 x1) (op x2 x1))))) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e19 x1 x0 x2)) : (d2 (op x1 (op x1 (op x0 (op (op x0 x1) (op x2 x1))))) x1) = (d2 x0 x1)))
  have e88 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x0) = (op (op x0 x1) (op x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e84 x0 x1 x2).symm) : (d1 (d2 x0 x1) x0) = (d1 (op x0 (op (op x0 x1) (op x2 x1))) x0)).trans ((e11 x0 (op (op x0 x1) (op x2 x1))) : (d1 (op x0 (op (op x0 x1) (op x2 x1))) x0) = (op (op x0 x1) (op x2 x1))))
  have e97 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d1 (d2 x2 x1) x2) (op x2 x1)) := fun x0 x1 x2 => (((e11 (op x2 x1) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x2 x1) (op x0 x1)) (op x2 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e88 x2 x1 x0).symm) : (d1 (op (op x2 x1) (op x0 x1)) (op x2 x1)) = (d1 (d1 (d2 x2 x1) x2) (op x2 x1))))
  have e120 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e11 (op x0 x1) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x0 x1) (op x0 x1)) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e88 x0 x1 x0).symm) : (d1 (op (op x0 x1) (op x0 x1)) (op x0 x1)) = (d1 (d1 (d2 x0 x1) x0) (op x0 x1)))).trans ((e97 x2 x1 x0).symm : (d1 (d1 (d2 x0 x1) x0) (op x0 x1)) = (op x2 x1)))
  have e125 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e120 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e10 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e126 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e120 x2 x1 x0).symm) : (d1 (op x0 x1) x2) = (d1 (op x2 x1) x2)).trans ((e11 x2 x1) : (d1 (op x2 x1) x2) = x1))
  have e127 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = (d1 x1 x2) := fun x0 x1 x2 => (((e120 x2 (d2 x1 x2) x0).symm : (op x0 (d2 x1 x2)) = (op x2 (d2 x1 x2))).trans ((e30 x2 x1) : (op x2 (d2 x1 x2)) = (d1 x1 x2)))
  have e136 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e125 x1 x0 x2).symm) : (d1 x0 x1) = (d1 (op x1 (d1 x0 x2)) x1)).trans ((e11 x1 (d1 x0 x2)) : (d1 (op x1 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e137 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 x0 x2) := fun x0 x1 x2 => (((e34 x2 (d1 x0 x1)).symm : (d1 (d1 x0 x1) x2) = (d2 (op x2 (d1 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e125 x2 x0 x1)) : (d2 (op x2 (d1 x0 x1)) x2) = (d2 x0 x2)))
  have e149 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((((e84 x0 (d2 x1 x2) x0).symm : (d2 x0 (d2 x1 x2)) = (op x0 (op (op x0 (d2 x1 x2)) (op x0 (d2 x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x0 (d2 x1 x2))))) (e127 x0 x1 x2)) : (op x0 (op (op x0 (d2 x1 x2)) (op x0 (d2 x1 x2)))) = (op x0 (op (d1 x1 x2) (op x0 (d2 x1 x2)))))).trans ((congrArg (fun (h : M) => (op x0 (op (d1 x1 x2) h))) (e127 x0 x1 x2)) : (op x0 (op (d1 x1 x2) (op x0 (d2 x1 x2)))) = (op x0 (op (d1 x1 x2) (d1 x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e125 (d1 x1 x2) x1 x2)) : (op x0 (op (d1 x1 x2) (d1 x1 x2))) = (op x0 x1)))
  have e157 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e137 x0 x0 x1).symm : (d2 x0 x1) = (d1 (d1 x0 x0) x1)).trans ((e136 (d1 x0 x0) x2 x1).symm : (d1 (d1 x0 x0) x1) = (d1 (d1 x0 x0) x2))).trans ((e137 x0 x0 x2) : (d1 (d1 x0 x0) x2) = (d2 x0 x2)))
  have e165 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((e149 x0 x1 x0).symm : (op x0 x1) = (d2 x0 (d2 x1 x0))).trans ((e157 x0 (d2 x1 x0) x2) : (d2 x0 (d2 x1 x0)) = (d2 x0 x2)))
  have e167 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1) x1) = x2 := fun x0 x1 x2 => ((((e59 x0 x1).symm : (d2 (d1 x0 x1) x1) = (d1 (d2 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e165 x0 x2 x1).symm) : (d1 (d2 x0 x1) x1) = (d1 (op x0 x2) x1))).trans ((e126 x0 x2 x1) : (d1 (op x0 x2) x1) = x2))
  intro ua ub
  exact (e167 ua ua ua).symm.trans (e167 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x0 (op (op x0 x1) (op (op x2 x3) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
