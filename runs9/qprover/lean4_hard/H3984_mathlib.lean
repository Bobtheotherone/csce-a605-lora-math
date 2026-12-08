import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) (op (op x0 x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) (op (op x0 x1) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)) x0) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) (op x3 x0)) x0) (op (op (op x3 x0) x0) (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) h) x0) (op (op h x0) h)), (e2 x0 x1 h)⟩) (op (op (op (op x0 x1) (op x3 x0)) x0) (op (op (op x3 x0) x0) (op x3 x0))) x3 (e2 x0 x1 (op x3 x0))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) x0) x1) (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) x1) (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x1) x0) (op (op x1 x0) x1)) = (d1 x1 x0) := fun x0 x1 => ((e4 x1 x0).symm : (op (op (op (op x0 x1) x1) x0) (op (op x1 x0) x1)) = (d1 x1 x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) (op x0 x1)) x1) (op (op (op x0 x1) x1) (op x0 x1)))).trans ((e3 x1 (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) (op x0 x1)) x1) (op (op (op x0 x1) x1) (op x0 x1))) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)) = (d1 x2 x0) := fun x0 x1 x2 => (((e7 (op (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)) x0).symm : (op (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)) = (d1 (op (op (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e2 x0 x1 x2)) : (d1 (op (op (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)) x0) x0) = (d1 x2 x0)))
  have e20 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op (op x0 x1) x0)) = (op (op (op x1 x0) x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (op x0 x1) x0))) (e5 x1 x0).symm) : (d1 (d1 x0 x1) (op (op x0 x1) x0)) = (d1 (op (op (op (op x1 x0) x0) x1) (op (op x0 x1) x0)) (op (op x0 x1) x0))).trans ((e7 (op (op (op x1 x0) x0) x1) (op (op x0 x1) x0)) : (d1 (op (op (op (op x1 x0) x0) x1) (op (op x0 x1) x0)) (op (op x0 x1) x0)) = (op (op (op x1 x0) x0) x1)))
  have e30 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (d1 (d1 x2 x0) (op (op x2 x0) x2)) := fun x0 x1 x2 => (((e7 (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)).symm : (op (op (op x0 x1) x2) x0) = (d1 (op (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)) (op (op x2 x0) x2))).trans ((congrArg (fun (h : M) => (d1 h (op (op x2 x0) x2))) (e14 x0 x1 x2)) : (d1 (op (op (op (op x0 x1) x2) x0) (op (op x2 x0) x2)) (op (op x2 x0) x2)) = (d1 (d1 x2 x0) (op (op x2 x0) x2))))
  have e37 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x0) = (op (op (op x0 x2) x1) x0) := fun x0 x1 x2 => (((e20 x1 x0).symm : (op (op (op x0 x1) x1) x0) = (d1 (d1 x1 x0) (op (op x1 x0) x1))).trans ((e30 x0 x2 x1).symm : (d1 (d1 x1 x0) (op (op x1 x0) x1)) = (op (op (op x0 x2) x1) x0)))
  have e40 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x0 x2) x1) := fun x0 x1 x2 => ((((e7 (op (op x0 x1) x1) x0).symm : (op (op x0 x1) x1) = (d1 (op (op (op x0 x1) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e37 x0 x1 x2)) : (d1 (op (op (op x0 x1) x1) x0) x0) = (d1 (op (op (op x0 x2) x1) x0) x0))).trans ((e7 (op (op x0 x2) x1) x0) : (d1 (op (op (op x0 x2) x1) x0) x0) = (op (op x0 x2) x1)))
  have e61 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e7 (op x0 x1) x2).symm : (op x0 x1) = (d1 (op (op x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e40 x0 x2 x1).symm) : (d1 (op (op x0 x1) x2) x2) = (d1 (op (op x0 x2) x2) x2))).trans ((e7 (op x0 x2) x2) : (d1 (op (op x0 x2) x2) x2) = (op x0 x2)))
  have e94 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e61 x0 x2 x1).symm) : (d1 (op x0 x1) x2) = (d1 (op x0 x2) x2)).trans ((e7 x0 x2) : (d1 (op x0 x2) x2) = x0))
  have e106 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x0 x2) x3) := fun x0 x1 x2 x3 => (((e40 x0 x2 x1).symm : (op (op x0 x1) x2) = (op (op x0 x2) x2)).trans ((e61 (op x0 x2) x2 x3) : (op (op x0 x2) x2) = (op (op x0 x2) x3)))
  have e148 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x0 x1) x2) := fun x0 x1 x2 => (((e40 x0 x1 x0) : (op (op x0 x1) x1) = (op (op x0 x0) x1)).trans ((e106 x0 x0 x1 x2) : (op (op x0 x0) x1) = (op (op x0 x1) x2)))
  have e206 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x0) x0) = x2 := fun x0 x1 x2 => ((((((e148 (op (op x0 x1) x0) x0 (op (op (op x2 x0) x0) (op x2 x0))) : (op (op (op (op x0 x1) x0) x0) x0) = (op (op (op (op x0 x1) x0) x0) (op (op (op x2 x0) x0) (op x2 x0)))).trans ((congrArg (fun (h : M) => (op h (op (op (op x2 x0) x0) (op x2 x0)))) (e40 (op x0 x1) x0 (op x2 x0))) : (op (op (op (op x0 x1) x0) x0) (op (op (op x2 x0) x0) (op x2 x0))) = (op (op (op (op x0 x1) (op x2 x0)) x0) (op (op (op x2 x0) x0) (op x2 x0))))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x1) (op x2 x0)) x0) (op h (op x2 x0)))) (e148 x2 x0 x0).symm) : (op (op (op (op x0 x1) (op x2 x0)) x0) (op (op (op x2 x0) x0) (op x2 x0))) = (op (op (op (op x0 x1) (op x2 x0)) x0) (op (op (op x2 x0) x0) (op x2 x0))))).trans ((e14 x0 x1 (op x2 x0)) : (op (op (op (op x0 x1) (op x2 x0)) x0) (op (op (op x2 x0) x0) (op x2 x0))) = (d1 (op x2 x0) x0))).trans ((e94 x2 x0 x0) : (d1 (op x2 x0) x0) = x2))
  intro ua ub
  exact (e206 ua ua ua).symm.trans (e206 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) (op (op x0 x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
