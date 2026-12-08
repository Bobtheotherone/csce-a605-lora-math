import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1)))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 x1) x0)) (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 x1) x0)) (op (op x1 x0) (op x2 x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op (op x0 (op x0 x3)) x0)) (op (op (op x0 x3) x0) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op (op x0 h) x0)) (op (op h x0) (op x2 x0))), (e2 x0 h x2)⟩) (op (op (op x0 x3) (op (op x0 (op x0 x3)) x0)) (op (op (op x0 x3) x0) (op x2 x0))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x0 x1))), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x0 x1))) = (d1 x0 x1) := fun x0 x1 => ((e4 x0 x1).symm : (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x0 x1))) = (d1 x0 x1))
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op (op x0 x1) x0)) (op (op x1 x0) (op x1 x0))))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 (op (op x0 x1) x0)) (op (op x1 x0) (op x1 x0)))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op (op x0 (op x0 x1)) x0)) (op (op (op x0 x1) x0) (op (op x0 x1) x0)))).trans ((e3 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op (op x0 (op x0 x1)) x0)) (op (op (op x0 x1) x0) (op (op x0 x1) x0))) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e7 x1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1)))).symm : (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1))) = (d1 (op x1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e2 x1 x0 x2)) : (d1 (op x1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1)))) x1) = (d1 x0 x1)))
  have e18 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x0 (op (op x1 x0) x1))) = (op (op x0 x1) (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 (op (op x1 x0) x1)))) (e5 x0 x1).symm) : (d1 (d1 x0 x1) (op x0 (op (op x1 x0) x1))) = (d1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x0 x1))) (op x0 (op (op x1 x0) x1)))).trans ((e7 (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x0 x1))) : (d1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x0 x1))) (op x0 (op (op x1 x0) x1))) = (op (op x0 x1) (op x0 x1))))
  have e26 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d1 (d1 x0 x1) (op x0 (op (op x1 x0) x1))) := fun x0 x1 x2 => (((e7 (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1))).symm : (op (op x0 x1) (op x2 x1)) = (d1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1))) (op x0 (op (op x1 x0) x1)))).trans ((congrArg (fun (h : M) => (d1 h (op x0 (op (op x1 x0) x1)))) (e14 x0 x1 x2)) : (d1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1))) (op x0 (op (op x1 x0) x1))) = (d1 (d1 x0 x1) (op x0 (op (op x1 x0) x1)))))
  have e31 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x1)) = (op (op x0 x1) (op x2 x1)) := fun x0 x1 x2 => (((e18 x0 x1).symm : (op (op x0 x1) (op x0 x1)) = (d1 (d1 x0 x1) (op x0 (op (op x1 x0) x1)))).trans ((e26 x0 x1 x2).symm : (d1 (d1 x0 x1) (op x0 (op (op x1 x0) x1))) = (op (op x0 x1) (op x2 x1))))
  have e34 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e7 (op x2 x1) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x2 x1) (op x0 x1)) (op x2 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e31 x2 x1 x0).symm) : (d1 (op (op x2 x1) (op x0 x1)) (op x2 x1)) = (d1 (op (op x2 x1) (op x2 x1)) (op x2 x1)))).trans ((e7 (op x2 x1) (op x2 x1)) : (d1 (op (op x2 x1) (op x2 x1)) (op x2 x1)) = (op x2 x1)))
  have e56 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e34 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e6 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e58 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (op x3 x2))) = (d1 x1 x2) := fun x0 x1 x2 x3 => (((e34 (op x1 (op (op x2 x1) x2)) (op (op x1 x2) (op x3 x2)) x0).symm : (op x0 (op (op x1 x2) (op x3 x2))) = (op (op x1 (op (op x2 x1) x2)) (op (op x1 x2) (op x3 x2)))).trans ((e14 x1 x2 x3) : (op (op x1 (op (op x2 x1) x2)) (op (op x1 x2) (op x3 x2))) = (d1 x1 x2)))
  have e92 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (op x1 x2)) = x3 := fun x0 x1 x2 x3 => (((((e58 x0 x0 (op x1 x2) (op x3 x2)).symm : (d1 x0 (op x1 x2)) = (op x0 (op (op x0 (op x1 x2)) (op (op x3 x2) (op x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x0 (op x1 x2)) h))) (e31 x3 x2 x1).symm) : (op x0 (op (op x0 (op x1 x2)) (op (op x3 x2) (op x1 x2)))) = (op x0 (op (op x0 (op x1 x2)) (op (op x3 x2) (op x3 x2)))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e58 (op x0 (op x1 x2)) x3 x2 x3)) : (op x0 (op (op x0 (op x1 x2)) (op (op x3 x2) (op x3 x2)))) = (op x0 (d1 x3 x2)))).trans ((e56 x0 x3 x2) : (op x0 (d1 x3 x2)) = x3))
  intro ua ub
  exact (e92 ua ua ua ua).symm.trans (e92 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x0) x1)) (op (op x0 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
