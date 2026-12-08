import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x0) (op x1 (op x0 (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x0) (op x1 (op x0 (op x2 x1))))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 x3)) (op x0 (op (op x0 x3) (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 h) (op x0 (op h (op x2 x0)))), (e4 x0 h x2)⟩) (op (op x0 (op x0 x3)) (op x0 (op (op x0 x3) (op x2 x0)))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op x1 (op x0 (op x0 x1)))) := ⟨fun x0 x1 => (op (op x1 x0) (op x1 (op x0 (op x0 x1)))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 (op x1 (op x1 x0)))) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op x0 x1) (op x0 (op x1 (op x1 x0)))) = (d1 x1 x0))
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x0 x1) (op x0 (op x1 (op x1 x0)))))).trans ((e4 x0 x1 x1) : (op x0 (op (op x0 x1) (op x0 (op x1 (op x1 x0))))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 (op x0 x1)) (op x0 (op (op x0 x1) (op (op x0 x1) x0))))).trans ((e7 x0 (op x0 x1) x1) : (op (op x0 (op x0 x1)) (op x0 (op (op x0 x1) (op (op x0 x1) x0)))) = x1))
  have e19 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (op x1 (op x2 x0)))) = (d1 x1 x0) := fun x0 x1 x2 => (((e11 x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))).symm : (op (op x0 x1) (op x0 (op x1 (op x2 x0)))) = (d1 (op x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e4 x0 x1 x2)) : (d1 (op x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))) x0) = (d1 x1 x0)))
  have e26 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d1 (d1 x1 x0) (op x0 x1)) := fun x0 x1 => (((e11 (op x0 x1) (op x0 (op x1 (op x1 x0)))).symm : (op x0 (op x1 (op x1 x0))) = (d1 (op (op x0 x1) (op x0 (op x1 (op x1 x0)))) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e9 x0 x1)) : (d1 (op (op x0 x1) (op x0 (op x1 (op x1 x0)))) (op x0 x1)) = (d1 (d1 x1 x0) (op x0 x1))))
  have e28 : ∀ (x0 : M), (op (op (op x0 x0) x0) (d1 x0 x0)) = (d1 x0 (op x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (op (op (op x0 x0) x0) h)) (e9 x0 x0).symm) : (op (op (op x0 x0) x0) (d1 x0 x0)) = (op (op (op x0 x0) x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0)))))).trans ((e9 (op x0 x0) x0) : (op (op (op x0 x0) x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0))))) = (d1 x0 (op x0 x0))))
  have e41 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (d1 (d1 x1 x0) (op x0 x1)) := fun x0 x1 x2 => (((e11 (op x0 x1) (op x0 (op x1 (op x2 x0)))).symm : (op x0 (op x1 (op x2 x0))) = (d1 (op (op x0 x1) (op x0 (op x1 (op x2 x0)))) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e19 x0 x1 x2)) : (d1 (op (op x0 x1) (op x0 (op x1 (op x2 x0)))) (op x0 x1)) = (d1 (d1 x1 x0) (op x0 x1))))
  have e49 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) (op x1 x0)) x1) = (op x0 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e26 x1 x0).symm) : (d1 (d1 (d1 x0 x1) (op x1 x0)) x1) = (d1 (op x1 (op x0 (op x0 x1))) x1)).trans ((e11 x1 (op x0 (op x0 x1))) : (d1 (op x1 (op x0 (op x0 x1))) x1) = (op x0 (op x0 x1))))
  have e84 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x2 x1)) := fun x0 x1 x2 => ((((e49 x0 x1).symm : (op x0 (op x0 x1)) = (d1 (d1 (d1 x0 x1) (op x1 x0)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e41 x1 x0 x2).symm) : (d1 (d1 (d1 x0 x1) (op x1 x0)) x1) = (d1 (op x1 (op x0 (op x2 x1))) x1))).trans ((e11 x1 (op x0 (op x2 x1))) : (d1 (op x1 (op x0 (op x2 x1))) x1) = (op x0 (op x2 x1))))
  have e90 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e11 x2 (op x0 x1)).symm : (op x0 x1) = (d1 (op x2 (op x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e84 x2 x1 x0).symm) : (d1 (op x2 (op x0 x1)) x2) = (d1 (op x2 (op x2 x1)) x2))).trans ((e11 x2 (op x2 x1)) : (d1 (op x2 (op x2 x1)) x2) = (op x2 x1)))
  have e121 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e90 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e10 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e123 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x2 (op x3 x1)))) = (d1 x2 x1) := fun x0 x1 x2 x3 => (((e90 (op x1 x2) (op x1 (op x2 (op x3 x1))) x0).symm : (op x0 (op x1 (op x2 (op x3 x1)))) = (op (op x1 x2) (op x1 (op x2 (op x3 x1))))).trans ((e19 x1 x2 x3) : (op (op x1 x2) (op x1 (op x2 (op x3 x1)))) = (d1 x2 x1)))
  have e129 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1)) = (d1 x1 (op x1 x1)) := fun x0 x1 => (((e90 (op (op x1 x1) x1) (d1 x1 x1) x0).symm : (op x0 (d1 x1 x1)) = (op (op (op x1 x1) x1) (d1 x1 x1))).trans ((e28 x1) : (op (op (op x1 x1) x1) (d1 x1 x1)) = (d1 x1 (op x1 x1))))
  have e140 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e121 x1 x0 x2).symm) : (d1 x0 x1) = (d1 (op x1 (d1 x0 x2)) x1)).trans ((e11 x1 (d1 x0 x2)) : (d1 (op x1 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e153 : ∀ (x0 : M), (d1 x0 (op x0 x0)) = x0 := fun x0 => (((e129 x0 x0).symm : (d1 x0 (op x0 x0)) = (op x0 (d1 x0 x0))).trans ((e121 x0 x0 x0) : (op x0 (d1 x0 x0)) = x0))
  have e158 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e153 x1).symm) : (op x0 x1) = (op x0 (d1 x1 (op x1 x1)))).trans ((e121 x0 x1 (op x1 x1)) : (op x0 (d1 x1 (op x1 x1))) = x1))
  have e159 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((e140 x0 (op x0 x0) x1).symm : (d1 x0 x1) = (d1 x0 (op x0 x0))).trans ((e153 x0) : (d1 x0 (op x0 x0)) = x0))
  have e160 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((e158 x0 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op x0 h)) (e158 x0 x0).symm) : (op x0 x0) = (op x0 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e158 x1 x0).symm) : (op x0 (op x0 x0)) = (op x0 (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op x1 h)))) (e158 x0 x0).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op x1 (op x0 x0)))))).trans ((e123 x0 x0 x1 x0) : (op x0 (op x0 (op x1 (op x0 x0)))) = (d1 x1 x0))).trans ((e159 x1 x0) : (d1 x1 x0) = x1))
  intro ua ub
  exact (e160 ua ua).symm.trans (e160 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x0) (op x1 (op x0 (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
