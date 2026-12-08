import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x0) (op (op x1 x0) (op x0 (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x0) (op (op x1 x0) (op x0 (op x2 x1))))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0))))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 x3)) (op (op x0 (op x0 x3)) (op (op x0 x3) (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 h) (op (op x0 h) (op h (op x2 x0)))), (e4 x0 h x2)⟩) (op (op x0 (op x0 x3)) (op (op x0 (op x0 x3)) (op (op x0 x3) (op x2 x0)))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op (op x1 x0) (op x0 (op x0 x1)))) := ⟨fun x0 x1 => (op (op x1 x0) (op (op x1 x0) (op x0 (op x0 x1)))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op x0 x1) (op x1 (op x1 x0)))) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op x0 x1) (op (op x0 x1) (op x1 (op x1 x0)))) = (d1 x1 x0))
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x0 x1) (op (op x0 x1) (op x1 (op x1 x0)))))).trans ((e4 x0 x1 x1) : (op x0 (op (op x0 x1) (op (op x0 x1) (op x1 (op x1 x0))))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (op (op x0 x1) (op (op x0 x1) x0))))).trans ((e7 x0 (op x0 x1) x1) : (op (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (op (op x0 x1) (op (op x0 x1) x0)))) = x1))
  have e19 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0)))) = (d1 x1 x0) := fun x0 x1 x2 => (((e11 x0 (op (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0))))).symm : (op (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0)))) = (d1 (op x0 (op (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0))))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e4 x0 x1 x2)) : (d1 (op x0 (op (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0))))) x0) = (d1 x1 x0)))
  have e25 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 (op x1 x0))) = (d1 (d1 x1 x0) (op x0 x1)) := fun x0 x1 => (((e11 (op x0 x1) (op (op x0 x1) (op x1 (op x1 x0)))).symm : (op (op x0 x1) (op x1 (op x1 x0))) = (d1 (op (op x0 x1) (op (op x0 x1) (op x1 (op x1 x0)))) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e9 x0 x1)) : (d1 (op (op x0 x1) (op (op x0 x1) (op x1 (op x1 x0)))) (op x0 x1)) = (d1 (d1 x1 x0) (op x0 x1))))
  have e44 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x1 (op x2 x0))) = (d1 (d1 x1 x0) (op x0 x1)) := fun x0 x1 x2 => (((e11 (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0)))).symm : (op (op x0 x1) (op x1 (op x2 x0))) = (d1 (op (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0)))) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e19 x0 x1 x2)) : (d1 (op (op x0 x1) (op (op x0 x1) (op x1 (op x2 x0)))) (op x0 x1)) = (d1 (d1 x1 x0) (op x0 x1))))
  have e53 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x1 x0)) = (op x0 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e25 x1 x0).symm) : (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x1 x0)) = (d1 (op (op x1 x0) (op x0 (op x0 x1))) (op x1 x0))).trans ((e11 (op x1 x0) (op x0 (op x0 x1))) : (d1 (op (op x1 x0) (op x0 (op x0 x1))) (op x1 x0)) = (op x0 (op x0 x1))))
  have e72 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d1 (d1 x0 x2) (op x2 x0)) (op x2 x0)) := fun x0 x1 x2 => (((e11 (op x2 x0) (op x0 (op x1 x2))).symm : (op x0 (op x1 x2)) = (d1 (op (op x2 x0) (op x0 (op x1 x2))) (op x2 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e44 x2 x0 x1)) : (d1 (op (op x2 x0) (op x0 (op x1 x2))) (op x2 x0)) = (d1 (d1 (d1 x0 x2) (op x2 x0)) (op x2 x0))))
  have e92 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x2 x1)) := fun x0 x1 x2 => (((e53 x0 x1).symm : (op x0 (op x0 x1)) = (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x1 x0))).trans ((e72 x0 x2 x1).symm : (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x1 x0)) = (op x0 (op x2 x1))))
  have e95 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e11 x2 (op x0 x1)).symm : (op x0 x1) = (d1 (op x2 (op x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e92 x2 x1 x0).symm) : (d1 (op x2 (op x0 x1)) x2) = (d1 (op x2 (op x2 x1)) x2))).trans ((e11 x2 (op x2 x1)) : (d1 (op x2 (op x2 x1)) x2) = (op x2 x1)))
  have e115 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e95 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e10 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e124 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x1 (op x3 x2)) := fun x0 x1 x2 x3 => (((e95 x1 (op x1 x2) x0).symm : (op x0 (op x1 x2)) = (op x1 (op x1 x2))).trans ((e92 x1 x2 x3) : (op x1 (op x1 x2)) = (op x1 (op x3 x2))))
  have e143 : ∀ (x0 x1 x2 x3 x4 : M), (op x0 (op x1 (op x2 (op x3 x4)))) = (d1 x2 x4) := fun x0 x1 x2 x3 x4 => ((((e124 x0 x1 (op x2 (op x3 x4)) (op x4 x2)) : (op x0 (op x1 (op x2 (op x3 x4)))) = (op x1 (op (op x4 x2) (op x2 (op x3 x4))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e44 x4 x2 x3)) : (op x1 (op (op x4 x2) (op x2 (op x3 x4)))) = (op x1 (d1 (d1 x2 x4) (op x4 x2))))).trans ((e115 x1 (d1 x2 x4) (op x4 x2)) : (op x1 (d1 (d1 x2 x4) (op x4 x2))) = (d1 x2 x4)))
  have e265 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (op x1 x2)) = x3 := fun x0 x1 x2 x3 => (((((e143 x0 x0 x0 x3 (op x1 x2)).symm : (d1 x0 (op x1 x2)) = (op x0 (op x0 (op x0 (op x3 (op x1 x2)))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (e92 x3 x2 x1).symm) : (op x0 (op x0 (op x0 (op x3 (op x1 x2))))) = (op x0 (op x0 (op x0 (op x3 (op x3 x2))))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e143 x0 x0 x3 x3 x2)) : (op x0 (op x0 (op x0 (op x3 (op x3 x2))))) = (op x0 (d1 x3 x2)))).trans ((e115 x0 x3 x2) : (op x0 (d1 x3 x2)) = x3))
  intro ua ub
  exact (e265 ua ua ua ua).symm.trans (e265 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x0) (op (op x1 x0) (op x0 (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
