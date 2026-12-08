import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x1 x2) x0) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x1 x2) x0) x1)))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op (op (op x0 x2) x1) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x1 (op x0 (op (op (op x0 x2) x1) x0)))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op x0 x3) (op x0 (op (op (op x0 x2) (op x0 x3)) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op (op (op x0 x2) h) x0))), (e4 x0 h x2)⟩) (op (op x0 x3) (op x0 (op (op (op x0 x2) (op x0 x3)) x0))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op (op x1 x0) x0) x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op (op x1 x0) x0) x1))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op (op (op x0 x1) x1) x0))))).trans ((e4 x0 x1 x1) : (op x0 (op x1 (op x0 (op (op (op x0 x1) x1) x0)))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op (op (op x0 (op x0 x1)) (op x0 x1)) x0)))).trans ((e7 x0 (op x0 x1) x1) : (op (op x0 x1) (op x0 (op (op (op x0 (op x0 x1)) (op x0 x1)) x0))) = x1))
  have e13 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op (op x2 x1) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op (op h x1) x0))))) (e4 x0 x2 x0).symm) : (op x0 (op x1 (op x0 (op (op x2 x1) x0)))) = (op x0 (op x1 (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) x2) x0)))) x1) x0))))).trans ((e4 x0 x1 (op x2 (op x0 (op (op (op x0 x0) x2) x0)))) : (op x0 (op x1 (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) x2) x0)))) x1) x0)))) = x1))
  have e38 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x0) x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e11 x1 (op x0 (op x1 (op (op x2 x0) x1)))).symm : (op x0 (op x1 (op (op x2 x0) x1))) = (d1 (op x1 (op x0 (op x1 (op (op x2 x0) x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e13 x1 x0 x2)) : (d1 (op x1 (op x0 (op x1 (op (op x2 x0) x1)))) x1) = (d1 x0 x1)))
  have e50 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (op x1 (op (op x2 x0) x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e38 x0 x1 x2).symm) : (d1 (d1 x0 x1) x0) = (d1 (op x0 (op x1 (op (op x2 x0) x1))) x0)).trans ((e11 x0 (op x1 (op (op x2 x0) x1))) : (d1 (op x0 (op x1 (op (op x2 x0) x1))) x0) = (op x1 (op (op x2 x0) x1))))
  have e56 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d1 (d1 (d1 x1 x2) x1) x2) := fun x0 x1 x2 => (((e11 x2 (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d1 (op x2 (op (op x0 x1) x2)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e50 x1 x2 x0).symm) : (d1 (op x2 (op (op x0 x1) x2)) x2) = (d1 (d1 (d1 x1 x2) x1) x2)))
  have e65 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e56 x2 x0 x1).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 x0)) = (d1 (op (op x2 x0) x1) (op x2 x0))).trans ((e11 (op x2 x0) x1) : (d1 (op (op x2 x0) x1) (op x2 x0)) = x1))
  have e67 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => ((((e11 x2 (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d1 (op x2 (op (op x0 x1) x2)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e50 x1 x2 x0).symm) : (d1 (op x2 (op (op x0 x1) x2)) x2) = (d1 (d1 (d1 x1 x2) x1) x2))).trans ((e56 x3 x1 x2).symm : (d1 (d1 (d1 x1 x2) x1) x2) = (op (op x3 x1) x2)))
  have e73 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (d1 x2 (op x3 x1))) = x2 := fun x0 x1 x2 x3 => (((e67 x3 x1 (d1 x2 (op x3 x1)) x0).symm : (op (op x0 x1) (d1 x2 (op x3 x1))) = (op (op x3 x1) (d1 x2 (op x3 x1)))).trans ((e10 (op x3 x1) x2) : (op (op x3 x1) (d1 x2 (op x3 x1))) = x2))
  have e86 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 (op x2 (d1 x0 x3)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d1 x1 (op x2 (d1 x0 x3))))) (e10 x3 x0).symm) : (op x0 (d1 x1 (op x2 (d1 x0 x3)))) = (op (op x3 (d1 x0 x3)) (d1 x1 (op x2 (d1 x0 x3))))).trans ((e73 x3 (d1 x0 x3) x1 x2) : (op (op x3 (d1 x0 x3)) (d1 x1 (op x2 (d1 x0 x3)))) = x1))
  have e121 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (op x1 (d1 x2 x3))) = (d1 x0 x2) := fun x0 x1 x2 x3 => (((e11 x2 (d1 x0 (op x1 (d1 x2 x3)))).symm : (d1 x0 (op x1 (d1 x2 x3))) = (d1 (op x2 (d1 x0 (op x1 (d1 x2 x3)))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e86 x2 x0 x1 x3)) : (d1 (op x2 (d1 x0 (op x1 (d1 x2 x3)))) x2) = (d1 x0 x2)))
  obtain ⟨d2, e156⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 (d1 x1 x0) x1) x0) := ⟨fun x0 x1 => (d1 (d1 (d1 x1 x0) x1) x0), fun x0 x1 => rfl⟩
  have e157 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e156 x1 x0).symm : (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0))
  have e158 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e156 x0 x1)) : (d1 (d2 x0 x1) (op x2 x1)) = (d1 (d1 (d1 (d1 x1 x0) x1) x0) (op x2 x1))).trans ((e65 x1 x0 x2) : (d1 (d1 (d1 (d1 x1 x0) x1) x0) (op x2 x1)) = x0))
  have e174 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((((e65 x0 (op x0 (d1 x1 x2)) x0).symm : (op x0 (d1 x1 x2)) = (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) (op x0 (d1 x1 x2))) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e121 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) x0 x1 x2)) : (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) (op x0 (d1 x1 x2))) (op x0 x0)) = (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) x1) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 h x0) x1) (op x0 x0))) (e121 x0 x0 x1 x2)) : (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) x1) (op x0 x0)) = (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x0 x0)))).trans ((e65 x0 x1 x0) : (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x0 x0)) = x1))
  have e179 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e158 x2 x1 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1)))).trans ((e10 (op x0 x1) (d2 x2 x1)) : (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1))) = (d2 x2 x1)))
  have e197 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = (d1 (d1 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e157 x1 x0).symm) : (op x0 (d2 x0 x1)) = (op x0 (d1 (d1 (d1 x1 x0) x1) x0))).trans ((e10 x0 (d1 (d1 x1 x0) x1)) : (op x0 (d1 (d1 (d1 x1 x0) x1) x0)) = (d1 (d1 x1 x0) x1)))
  have e213 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h x2), (e174 x0 h x2)⟩) (d1 (op x0 x3) x2) x3 (e174 x0 (op x0 x3) x2)
  have e214 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((e213 x0 x2 x1) : (d1 (op x0 x1) x2) = x1)
  have e216 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e174 x1 x0 x2).symm) : (d1 x0 x1) = (d1 (op x1 (d1 x0 x2)) x1)).trans ((e11 x1 (d1 x0 x2)) : (d1 (op x1 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e234 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e216 (d2 x0 x1) (op x0 x1) x2).symm : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x1) (op x0 x1))).trans ((e158 x0 x1 x0) : (d1 (d2 x0 x1) (op x0 x1)) = x0))
  have e255 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x1 x0) := fun x0 x1 x2 => (((e179 x0 (d1 x1 x2) x0).symm : (d2 x0 (d1 x1 x2)) = (op (op x0 (d1 x1 x2)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e174 x0 x1 x2)) : (op (op x0 (d1 x1 x2)) x0) = (op x1 x0)))
  have e284 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((((e255 x0 x0 x1).symm : (op x0 x0) = (d2 x0 (d1 x0 x1))).trans ((e157 (d1 x0 x1) x0).symm : (d2 x0 (d1 x0 x1)) = (d1 (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 (d1 h (d1 x0 x1)) x0)) (e197 x1 x0).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x0) = (d1 (d1 (op x1 (d2 x1 x0)) (d1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e214 x1 (d2 x1 x0) (d1 x0 x1))) : (d1 (d1 (op x1 (d2 x1 x0)) (d1 x0 x1)) x0) = (d1 (d2 x1 x0) x0))).trans ((e234 x1 x0 x0) : (d1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e284 ua ua).symm.trans (e284 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x1 x2) x0) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
