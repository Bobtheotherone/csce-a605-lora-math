import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op x2 (op (op x0 x1) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op x2 (op (op x0 x1) x1)))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 (op (op x1 x0) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op x2 (op (op x1 x0) x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x0 (op x0 x3))) (op x2 (op (op (op x0 x3) x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x0 h)) (op x2 (op (op h x0) x0))), (e2 x0 h x2)⟩) (op (op (op x0 x3) (op x0 (op x0 x3))) (op x2 (op (op (op x0 x3) x0) x0))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x0)) (op x0 (op (op x0 x1) x1))) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) (op x0 (op (op x0 x1) x1))), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (op x0 (op (op x0 x1) x1))) = (d1 x0 x1) := fun x0 x1 => ((e4 x0 x1).symm : (op (op x0 (op x1 x0)) (op x0 (op (op x0 x1) x1))) = (d1 x0 x1))
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op x0 x1)) (op x1 (op (op x1 x0) x0))))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 (op x0 x1)) (op x1 (op (op x1 x0) x0)))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x1) (op (op (op x0 x1) x0) x0)))).trans ((e3 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x1) (op (op (op x0 x1) x0) x0))) = x1))
  have e13 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 (op (op x0 x1) x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e7 x1 (op (op x0 (op x1 x0)) (op x2 (op (op x0 x1) x1)))).symm : (op (op x0 (op x1 x0)) (op x2 (op (op x0 x1) x1))) = (d1 (op x1 (op (op x0 (op x1 x0)) (op x2 (op (op x0 x1) x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e2 x1 x0 x2)) : (d1 (op x1 (op (op x0 (op x1 x0)) (op x2 (op (op x0 x1) x1)))) x1) = (d1 x0 x1)))
  have e16 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x0 (op x1 x0))) = (op x0 (op (op x0 x1) x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 (op x1 x0)))) (e5 x0 x1).symm) : (d1 (d1 x0 x1) (op x0 (op x1 x0))) = (d1 (op (op x0 (op x1 x0)) (op x0 (op (op x0 x1) x1))) (op x0 (op x1 x0)))).trans ((e7 (op x0 (op x1 x0)) (op x0 (op (op x0 x1) x1))) : (d1 (op (op x0 (op x1 x0)) (op x0 (op (op x0 x1) x1))) (op x0 (op x1 x0))) = (op x0 (op (op x0 x1) x1))))
  have e24 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d1 (d1 x1 x2) (op x1 (op x2 x1))) := fun x0 x1 x2 => (((e7 (op x1 (op x2 x1)) (op x0 (op (op x1 x2) x2))).symm : (op x0 (op (op x1 x2) x2)) = (d1 (op (op x1 (op x2 x1)) (op x0 (op (op x1 x2) x2))) (op x1 (op x2 x1)))).trans ((congrArg (fun (h : M) => (d1 h (op x1 (op x2 x1)))) (e13 x1 x2 x0)) : (d1 (op (op x1 (op x2 x1)) (op x0 (op (op x1 x2) x2))) (op x1 (op x2 x1))) = (d1 (d1 x1 x2) (op x1 (op x2 x1)))))
  have e29 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) x1)) = (op x2 (op (op x0 x1) x1)) := fun x0 x1 x2 => (((e16 x0 x1).symm : (op x0 (op (op x0 x1) x1)) = (d1 (d1 x0 x1) (op x0 (op x1 x0)))).trans ((e24 x2 x0 x1).symm : (d1 (d1 x0 x1) (op x0 (op x1 x0))) = (op x2 (op (op x0 x1) x1))))
  have e33 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x1 x2) x2))) = (d1 x1 x2) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 h)) (e29 x1 x2 (op x1 (op (op x1 x2) x2)))) : (op x0 (op x1 (op (op x1 x2) x2))) = (op x0 (op (op x1 (op (op x1 x2) x2)) (op (op x1 x2) x2)))).trans ((congrArg (fun (h : M) => (op x0 (op h (op (op x1 x2) x2)))) (e29 x1 x2 (op x1 (op x2 x1)))) : (op x0 (op (op x1 (op (op x1 x2) x2)) (op (op x1 x2) x2))) = (op x0 (op (op (op x1 (op x2 x1)) (op (op x1 x2) x2)) (op (op x1 x2) x2))))).trans ((e29 (op x1 (op x2 x1)) (op (op x1 x2) x2) x0).symm : (op x0 (op (op (op x1 (op x2 x1)) (op (op x1 x2) x2)) (op (op x1 x2) x2))) = (op (op x1 (op x2 x1)) (op (op (op x1 (op x2 x1)) (op (op x1 x2) x2)) (op (op x1 x2) x2))))).trans ((e13 x1 x2 (op (op x1 (op x2 x1)) (op (op x1 x2) x2))) : (op (op x1 (op x2 x1)) (op (op (op x1 (op x2 x1)) (op (op x1 x2) x2)) (op (op x1 x2) x2))) = (d1 x1 x2)))
  have e59 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 x2)) = (op x3 (d1 x1 x2)) := fun x0 x1 x2 x3 => (((((congrArg (fun (h : M) => (op x0 h)) (e33 (op x0 (op x1 (op (op x1 x2) x2))) x1 x2).symm) : (op x0 (d1 x1 x2)) = (op x0 (op (op x0 (op x1 (op (op x1 x2) x2))) (op x1 (op (op x1 x2) x2))))).trans ((e29 x0 (op x1 (op (op x1 x2) x2)) x3) : (op x0 (op (op x0 (op x1 (op (op x1 x2) x2))) (op x1 (op (op x1 x2) x2)))) = (op x3 (op (op x0 (op x1 (op (op x1 x2) x2))) (op x1 (op (op x1 x2) x2)))))).trans ((congrArg (fun (h : M) => (op x3 (op h (op x1 (op (op x1 x2) x2))))) (e33 x0 x1 x2)) : (op x3 (op (op x0 (op x1 (op (op x1 x2) x2))) (op x1 (op (op x1 x2) x2)))) = (op x3 (op (d1 x1 x2) (op x1 (op (op x1 x2) x2)))))).trans ((congrArg (fun (h : M) => (op x3 h)) (e33 (d1 x1 x2) x1 x2)) : (op x3 (op (d1 x1 x2) (op x1 (op (op x1 x2) x2)))) = (op x3 (d1 x1 x2))))
  have e61 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e59 x2 x1 x2 x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e6 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e74 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h x2), (e61 x0 h x2)⟩) (d1 (op x0 x3) x2) x3 (e61 x0 (op x0 x3) x2)
  have e75 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((e74 x0 x2 x1) : (d1 (op x0 x1) x2) = x1)
  have e80 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (d1 x1 (d1 x2 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e61 (op x1 (d1 x2 x3)) x2 x3).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op (op x1 (d1 x2 x3)) (d1 x2 x3))))).trans ((e33 x0 x1 (d1 x2 x3)) : (op x0 (op x1 (op (op x1 (d1 x2 x3)) (d1 x2 x3)))) = (d1 x1 (d1 x2 x3))))
  have e124 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = x2 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d1 x0 h)) (e75 x2 x1 x0).symm) : (d1 x0 x1) = (d1 x0 (d1 (op x2 x1) x0))).trans ((e80 x0 x0 (op x2 x1) x0).symm : (d1 x0 (d1 (op x2 x1) x0)) = (op x0 (op x0 (op x2 x1))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e80 x0 x2 x1 x0)) : (op x0 (op x0 (op x2 x1))) = (op x0 (d1 x2 (d1 x1 x0))))).trans ((e61 x0 x2 (d1 x1 x0)) : (op x0 (d1 x2 (d1 x1 x0))) = x2))
  intro ua ub
  exact (e124 ua ua ua).symm.trans (e124 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op x2 (op (op x0 x1) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
