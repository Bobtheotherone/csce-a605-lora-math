import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x1) x0)) (op x2 (op (op x1 x0) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x1) x0)) (op x2 (op (op x1 x0) x1)))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x1 x0) x1)) (op x2 (op (op x0 x1) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x1 x0) x1)) (op x2 (op (op x0 x1) x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op (op (op x0 x3) x0) (op x0 x3))) (op x2 (op (op x0 (op x0 x3)) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op (op h x0) h)) (op x2 (op (op x0 h) x0))), (e2 x0 h x2)⟩) (op (op (op x0 x3) (op (op (op x0 x3) x0) (op x0 x3))) (op x2 (op (op x0 (op x0 x3)) x0))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op x0 x1) x0)) (op x0 (op (op x1 x0) x1))) := ⟨fun x0 x1 => (op (op x0 (op (op x0 x1) x0)) (op x0 (op (op x1 x0) x1))), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op x0 (op (op x0 x1) x0)) (op x0 (op (op x1 x0) x1))) = (d1 x0 x1) := fun x0 x1 => ((e4 x0 x1).symm : (op (op x0 (op (op x0 x1) x0)) (op x0 (op (op x1 x0) x1))) = (d1 x0 x1))
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op (op x1 x0) x1)) (op x1 (op (op x0 x1) x0))))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 (op (op x1 x0) x1)) (op x1 (op (op x0 x1) x0)))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op (op (op x0 x1) x0) (op x0 x1))) (op (op x0 x1) (op (op x0 (op x0 x1)) x0)))).trans ((e3 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op (op (op x0 x1) x0) (op x0 x1))) (op (op x0 x1) (op (op x0 (op x0 x1)) x0))) = x1))
  have e13 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x0)) (op x2 (op (op x1 x0) x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e7 x1 (op (op x0 (op (op x0 x1) x0)) (op x2 (op (op x1 x0) x1)))).symm : (op (op x0 (op (op x0 x1) x0)) (op x2 (op (op x1 x0) x1))) = (d1 (op x1 (op (op x0 (op (op x0 x1) x0)) (op x2 (op (op x1 x0) x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e2 x1 x0 x2)) : (d1 (op x1 (op (op x0 (op (op x0 x1) x0)) (op x2 (op (op x1 x0) x1)))) x1) = (d1 x0 x1)))
  have e16 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x0 (op (op x0 x1) x0))) = (op x0 (op (op x1 x0) x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 (op (op x0 x1) x0)))) (e5 x0 x1).symm) : (d1 (d1 x0 x1) (op x0 (op (op x0 x1) x0))) = (d1 (op (op x0 (op (op x0 x1) x0)) (op x0 (op (op x1 x0) x1))) (op x0 (op (op x0 x1) x0)))).trans ((e7 (op x0 (op (op x0 x1) x0)) (op x0 (op (op x1 x0) x1))) : (d1 (op (op x0 (op (op x0 x1) x0)) (op x0 (op (op x1 x0) x1))) (op x0 (op (op x0 x1) x0))) = (op x0 (op (op x1 x0) x1))))
  have e19 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x1)) = (d1 (d1 x2 x1) (op x2 (op (op x2 x1) x2))) := fun x0 x1 x2 => (((e7 (op x2 (op (op x2 x1) x2)) (op x0 (op (op x1 x2) x1))).symm : (op x0 (op (op x1 x2) x1)) = (d1 (op (op x2 (op (op x2 x1) x2)) (op x0 (op (op x1 x2) x1))) (op x2 (op (op x2 x1) x2)))).trans ((congrArg (fun (h : M) => (d1 h (op x2 (op (op x2 x1) x2)))) (e13 x2 x1 x0)) : (d1 (op (op x2 (op (op x2 x1) x2)) (op x0 (op (op x1 x2) x1))) (op x2 (op (op x2 x1) x2))) = (d1 (d1 x2 x1) (op x2 (op (op x2 x1) x2)))))
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x1)) = (op x2 (op (op x1 x0) x1)) := fun x0 x1 x2 => (((e16 x0 x1).symm : (op x0 (op (op x1 x0) x1)) = (d1 (d1 x0 x1) (op x0 (op (op x0 x1) x0)))).trans ((e19 x2 x1 x0).symm : (d1 (d1 x0 x1) (op x0 (op (op x0 x1) x0))) = (op x2 (op (op x1 x0) x1))))
  have e24 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (op (d1 x1 x2) (op x1 x2)) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op h x2))) (e6 x2 x1).symm) : (op x0 (op x1 x2)) = (op x0 (op (op x2 (d1 x1 x2)) x2))).trans ((e23 (d1 x1 x2) x2 x0).symm : (op x0 (op (op x2 (d1 x1 x2)) x2)) = (op (d1 x1 x2) (op (op x2 (d1 x1 x2)) x2)))).trans ((congrArg (fun (h : M) => (op (d1 x1 x2) (op h x2))) (e6 x2 x1)) : (op (d1 x1 x2) (op (op x2 (d1 x1 x2)) x2)) = (op (d1 x1 x2) (op x1 x2))))
  have e47 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op (d1 x2 (d1 x1 x2)) x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 h)) (e6 x2 x1).symm) : (op x0 x1) = (op x0 (op x2 (d1 x1 x2)))).trans ((e24 x0 x2 (d1 x1 x2)) : (op x0 (op x2 (d1 x1 x2))) = (op (d1 x2 (d1 x1 x2)) (op x2 (d1 x1 x2))))).trans ((congrArg (fun (h : M) => (op (d1 x2 (d1 x1 x2)) h)) (e6 x2 x1)) : (op (d1 x2 (d1 x1 x2)) (op x2 (d1 x1 x2))) = (op (d1 x2 (d1 x1 x2)) x1)))
  have e75 : ∀ (x0 x1 x2 : M), (d1 (op (d1 x0 (d1 x1 x0)) x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e47 x2 x1 x0).symm) : (d1 (op (d1 x0 (d1 x1 x0)) x1) x2) = (d1 (op x2 x1) x2)).trans ((e7 x2 x1) : (d1 (op x2 x1) x2) = x1))
  have e97 : ∀ (x0 x2 x3 : M), (op (d1 x0 (d1 (d1 x3 x2) x0)) (d1 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op (d1 x0 (d1 h x0)) h), (e75 x0 h x2)⟩) (op (d1 x0 (d1 (d1 x3 x2) x0)) (d1 x3 x2)) x3 (e75 x0 (d1 x3 x2) x2)
  obtain ⟨d2, e98⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (d1 x0 (d1 x0 x0)) x0) := ⟨fun x0 => (op (d1 x0 (d1 x0 x0)) x0), fun x0 => rfl⟩
  have e100 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e98 x0)) : (d1 (d2 x0) x1) = (d1 (op (d1 x0 (d1 x0 x0)) x0) x1)).trans ((e75 x0 x0 x1) : (d1 (op (d1 x0 (d1 x0 x0)) x0) x1) = x0))
  have e101 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = x0 := fun x0 x1 => (((e98 (d1 x0 x1)) : (d2 (d1 x0 x1)) = (op (d1 (d1 x0 x1) (d1 (d1 x0 x1) (d1 x0 x1))) (d1 x0 x1))).trans ((e97 (d1 x0 x1) x1 x0) : (op (d1 (d1 x0 x1) (d1 (d1 x0 x1) (d1 x0 x1))) (d1 x0 x1)) = x0))
  have e110 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e100 x1 x0).symm) : (op x0 x1) = (op x0 (d1 (d2 x1) x0))).trans ((e6 x0 (d2 x1)) : (op x0 (d1 (d2 x1) x0)) = (d2 x1)))
  have e116 : ∀ (x0 x1 : M), (d2 (op x0 (op (op x1 x0) x1))) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h)) (e16 x0 x1).symm) : (d2 (op x0 (op (op x1 x0) x1))) = (d2 (d1 (d1 x0 x1) (op x0 (op (op x0 x1) x0))))).trans ((e101 (d1 x0 x1) (op x0 (op (op x0 x1) x0))) : (d2 (d1 (d1 x0 x1) (op x0 (op (op x0 x1) x0)))) = (d1 x0 x1)))
  have e129 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 (d2 (d2 x1))) := fun x0 x1 => (((((e116 x0 x1).symm : (d1 x0 x1) = (d2 (op x0 (op (op x1 x0) x1)))).trans ((congrArg (fun (h : M) => (d2 (op x0 (op h x1)))) (e110 x1 x0)) : (d2 (op x0 (op (op x1 x0) x1))) = (d2 (op x0 (op (d2 x0) x1))))).trans ((congrArg (fun (h : M) => (d2 (op x0 h))) (e110 (d2 x0) x1)) : (d2 (op x0 (op (d2 x0) x1))) = (d2 (op x0 (d2 x1))))).trans ((congrArg (fun (h : M) => (d2 h)) (e110 x0 (d2 x1))) : (d2 (op x0 (d2 x1))) = (d2 (d2 (d2 x1)))))
  have e130 : ∀ (x0 x1 : M), (d2 (d2 (d2 x0))) = x1 := fun x0 x1 => (((e129 (d2 x1) x0).symm : (d2 (d2 (d2 x0))) = (d1 (d2 x1) x0)).trans ((e100 x1 x0) : (d1 (d2 x1) x0) = x1))
  intro ua ub
  exact (e130 ua ua).symm.trans (e130 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x1) x0)) (op x2 (op (op x1 x0) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
