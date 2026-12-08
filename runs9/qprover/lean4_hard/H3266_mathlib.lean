import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x1 x1)) (op x1 (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x1 x1)) (op x1 (op x2 x1)))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x0 x0)) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op x0 x0)) (op x0 (op x2 x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) x3) (op x0 x0)) (op x0 (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op h (op x0 x0)) (op x0 (op x2 x0))), (e2 x0 h x2)⟩) (op (op (op (op x0 x0) x3) (op x0 x0)) (op x0 (op x2 x0))) x3 (e2 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x1)) (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e7 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e4 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 (op (op (op x0 x0) x1) x0)))).trans ((e3 x0 (op (op x0 x0) x1) x1) : (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 (op (op (op x0 x0) x1) x0))) = x1))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 (op x2 x0))) = x1 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 (op x2 x0))) = x1)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op x0 x0) (op x3 (op x0 (op x2 x0)))) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op h (op x0 (op x2 x0))))) (fun (h : M) => ⟨(op h (op x0 x0)), (e2 x0 h x2)⟩) (op (op (op x0 x0) (op x3 (op x0 (op x2 x0)))) (op x0 x0)) x3 (e2 x0 (op (op x0 x0) (op x3 (op x0 (op x2 x0)))) x2)
  have e10 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x1 (op x0 (op x2 x0)))) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op (op (op x0 x0) (op x1 (op x0 (op x2 x0)))) (op x0 x0)) = x1)
  have e41 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x2 x1))) = (op x0 (op x1 (op x3 x1))) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 (op x2 x1)))) (e10 x1 x0 x3).symm) : (op x0 (op x1 (op x2 x1))) = (op (op (op (op x1 x1) (op x0 (op x1 (op x3 x1)))) (op x1 x1)) (op x1 (op x2 x1)))).trans ((e8 x1 (op x0 (op x1 (op x3 x1))) x2) : (op (op (op (op x1 x1) (op x0 (op x1 (op x3 x1)))) (op x1 x1)) (op x1 (op x2 x1))) = (op x0 (op x1 (op x3 x1)))))
  have e69 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = (op x0 (op x2 x0)) := fun x0 x1 x2 => ((((e7 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (op (op x0 x0) (op x0 (op x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e41 (op x0 x0) x0 x2 x1).symm) : (d1 (op (op x0 x0) (op x0 (op x1 x0))) x0) = (d1 (op (op x0 x0) (op x0 (op x2 x0))) x0))).trans ((e7 x0 (op x0 (op x2 x0))) : (d1 (op (op x0 x0) (op x0 (op x2 x0))) x0) = (op x0 (op x2 x0))))
  have e86 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (op x2 (op x1 x1)) := fun x0 x1 x2 => ((((e7 x1 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d1 (op (op x1 x1) (op x0 (op x1 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e69 (op x1 x1) x2 x0).symm) : (d1 (op (op x1 x1) (op x0 (op x1 x1))) x1) = (d1 (op (op x1 x1) (op x2 (op x1 x1))) x1))).trans ((e7 x1 (op x2 (op x1 x1))) : (d1 (op (op x1 x1) (op x2 (op x1 x1))) x1) = (op x2 (op x1 x1))))
  have e98 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = x2 := fun x0 x1 x2 => (((e86 (op (op x1 x1) (op x2 (op x1 (op x0 x1)))) x1 x0).symm : (op x0 (op x1 x1)) = (op (op (op x1 x1) (op x2 (op x1 (op x0 x1)))) (op x1 x1))).trans ((e10 x1 x2 x0) : (op (op (op x1 x1) (op x2 (op x1 (op x0 x1)))) (op x1 x1)) = x2))
  intro ua ub
  exact (e98 ua ua ua).symm.trans (e98 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op x1 x1)) (op x1 (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
