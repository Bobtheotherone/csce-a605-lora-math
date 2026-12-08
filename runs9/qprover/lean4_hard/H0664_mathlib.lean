import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 x2)) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 x2)) (op x1 (op x1 x0))) x1) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0) = x1)
  have e16 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x3 x0) x2)) (op x0 (op x0 (op x3 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op h x2)) (op x0 (op x0 h))), (e6 x0 h x2)⟩) (op (op x0 (op (op x3 x0) x2)) (op x0 (op x0 (op x3 x0)))) x3 (e6 x0 (op x3 x0) x2)
  obtain ⟨d1, e17⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 x0)) (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (op x0 (op x0 x1))) = (d1 x1 x0) := fun x0 x1 => ((e17 x1 x0).symm : (op (op x0 (op x1 x1)) (op x0 (op x0 x1))) = (d1 x1 x0))
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op x0 x0)) (op x1 (op x1 x0))) x1)).trans ((e6 x1 x0 x0) : (op (op (op x1 (op x0 x0)) (op x1 (op x1 x0))) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op x0 x1) (op x0 x1))) (op x1 (op x1 (op x0 x1))))).trans ((e16 x1 (op x0 x1) x0) : (op (op x1 (op (op x0 x1) (op x0 x1))) (op x1 (op x1 (op x0 x1)))) = x0))
  have e34 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) = (d1 x1 x0) := fun x0 x1 x2 => (((e20 (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0).symm : (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) = (d1 (op (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e6 x0 x1 x2)) : (d1 (op (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0) x0) = (d1 x1 x0)))
  have e43 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x1 (op x1 x0))) = (op x1 (op x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 (op x1 x0)))) (e18 x1 x0).symm) : (d1 (d1 x0 x1) (op x1 (op x1 x0))) = (d1 (op (op x1 (op x0 x0)) (op x1 (op x1 x0))) (op x1 (op x1 x0)))).trans ((e20 (op x1 (op x0 x0)) (op x1 (op x1 x0))) : (d1 (op (op x1 (op x0 x0)) (op x1 (op x1 x0))) (op x1 (op x1 x0))) = (op x1 (op x0 x0))))
  have e67 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d1 x1 x0) (op x0 (op x0 x1))) := fun x0 x1 x2 => (((e20 (op x0 (op x1 x2)) (op x0 (op x0 x1))).symm : (op x0 (op x1 x2)) = (d1 (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) (op x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h (op x0 (op x0 x1)))) (e34 x0 x1 x2)) : (d1 (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) (op x0 (op x0 x1))) = (d1 (d1 x1 x0) (op x0 (op x0 x1)))))
  have e79 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (op x0 (op x1 x2)) := fun x0 x1 x2 => (((e43 x1 x0).symm : (op x0 (op x1 x1)) = (d1 (d1 x1 x0) (op x0 (op x0 x1)))).trans ((e67 x0 x1 x2).symm : (d1 (d1 x1 x0) (op x0 (op x0 x1))) = (op x0 (op x1 x2))))
  have e82 : ∀ (x0 x1 x2 : M), (op (d1 x0 (op x1 x1)) (op x1 x2)) = x0 := fun x0 x1 x2 => (((e79 (d1 x0 (op x1 x1)) x1 x2).symm : (op (d1 x0 (op x1 x1)) (op x1 x2)) = (op (d1 x0 (op x1 x1)) (op x1 x1))).trans ((e19 x0 (op x1 x1)) : (op (d1 x0 (op x1 x1)) (op x1 x1)) = x0))
  have e84 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x2)) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e79 x0 x1 x2).symm) : (d1 (op x0 (op x1 x2)) (op x1 x1)) = (d1 (op x0 (op x1 x1)) (op x1 x1))).trans ((e20 x0 (op x1 x1)) : (d1 (op x0 (op x1 x1)) (op x1 x1)) = x0))
  have e89 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 x0)) = (d1 x1 x0) := fun x0 x1 x2 => (((e79 (op x0 (op x1 x2)) x0 (op x0 x1)) : (op (op x0 (op x1 x2)) (op x0 x0)) = (op (op x0 (op x1 x2)) (op x0 (op x0 x1)))).trans ((e34 x0 x1 x2) : (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) = (d1 x1 x0)))
  have e149 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e84 x0 x1 x3).symm) : (op x0 (op x1 x2)) = (op (d1 (op x0 (op x1 x3)) (op x1 x1)) (op x1 x2))).trans ((e82 (op x0 (op x1 x3)) x1 x2) : (op (d1 (op x0 (op x1 x3)) (op x1 x1)) (op x1 x2)) = (op x0 (op x1 x3))))
  have e193 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d1 x1 x2) x3)) = (op x0 x1) := fun x0 x1 x2 x3 => (((e149 x0 (d1 x1 x2) x2 x3).symm : (op x0 (op (d1 x1 x2) x3)) = (op x0 (op (d1 x1 x2) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x2)) : (op x0 (op (d1 x1 x2) x2)) = (op x0 x1)))
  have e298 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 x1 (d1 x0 (op x1 x2))) := fun x0 x1 x2 => ((((e193 x0 x0 (op x1 x2) (d1 x0 (op x1 x2))).symm : (op x0 x0) = (op x0 (op (d1 x0 (op x1 x2)) (d1 x0 (op x1 x2))))).trans ((congrArg (fun (h : M) => (op h (op (d1 x0 (op x1 x2)) (d1 x0 (op x1 x2))))) (e19 x0 (op x1 x2)).symm) : (op x0 (op (d1 x0 (op x1 x2)) (d1 x0 (op x1 x2)))) = (op (op (d1 x0 (op x1 x2)) (op x1 x2)) (op (d1 x0 (op x1 x2)) (d1 x0 (op x1 x2)))))).trans ((e89 (d1 x0 (op x1 x2)) x1 x2) : (op (op (d1 x0 (op x1 x2)) (op x1 x2)) (op (d1 x0 (op x1 x2)) (d1 x0 (op x1 x2)))) = (d1 x1 (d1 x0 (op x1 x2)))))
  have e314 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d1 x0 (op x1 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x0 (op x1 x2)))) (e298 x0 x1 x2)) : (op (op x0 x0) (d1 x0 (op x1 x2))) = (op (d1 x1 (d1 x0 (op x1 x2))) (d1 x0 (op x1 x2)))).trans ((e19 x1 (d1 x0 (op x1 x2))) : (op (d1 x1 (d1 x0 (op x1 x2))) (d1 x0 (op x1 x2))) = x1))
  have e458 : ∀ (x0 x2 x3 : M), (d1 x0 (op (op (op x0 x0) x3) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(d1 x0 (op h x2)), (e314 x0 h x2)⟩) (d1 x0 (op (op (op x0 x0) x3) x2)) x3 (e314 x0 (op (op x0 x0) x3) x2)
  have e459 : ∀ (x0 x1 x2 : M), (d1 x0 (op (op (op x0 x0) x1) x2)) = x1 := fun x0 x1 x2 => ((e458 x0 x2 x1) : (d1 x0 (op (op (op x0 x0) x1) x2)) = x1)
  have e499 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e459 x0 (op x0 x0) x0).symm : (op x0 x0) = (d1 x0 (op (op (op x0 x0) (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (d1 x0 (op h x0))) (e79 (op x0 x0) x0 x1)) : (d1 x0 (op (op (op x0 x0) (op x0 x0)) x0)) = (d1 x0 (op (op (op x0 x0) (op x0 x1)) x0)))).trans ((e459 x0 (op x0 x1) x0) : (d1 x0 (op (op (op x0 x0) (op x0 x1)) x0)) = (op x0 x1)))
  have e576 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x0)) = x1 := fun x0 x1 => (((e499 (op x0 x0) (d1 x0 (op x1 x0))) : (op (op x0 x0) (op x0 x0)) = (op (op x0 x0) (d1 x0 (op x1 x0)))).trans ((e314 x0 x1 x0) : (op (op x0 x0) (d1 x0 (op x1 x0))) = x1))
  intro ua ub
  exact (e576 ua ua).symm.trans (e576 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 x2)) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
