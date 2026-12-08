import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x2 (op x1 x1)) (op x0 x0)) (op x3 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x2 (op x1 x1)) (op x0 x0)) (op x3 x1)))) := e0
  have e6 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op x1 (op x0 x0)) (op x2 x2)) (op x3 x0)))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op x0 (op (op (op x1 (op x0 x0)) (op x2 x2)) (op x3 x0)))) = x2)
  have e15 : ∀ (x0 x1 x3 x4 : M), (op x0 (op (op (op x1 (op x0 x0)) (op (op x0 x4) (op x0 x4))) (op x3 x0))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op x1 (op x0 x0)) (op h h)) (op x3 x0))), (e6 x0 x1 h x3)⟩) (op x0 (op (op (op x1 (op x0 x0)) (op (op x0 x4) (op x0 x4))) (op x3 x0))) x4 (e6 x0 x1 (op x0 x4) x3)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x0 (op x1 x1)) (op x0 x0)) (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op (op (op x0 (op x1 x1)) (op x0 x0)) (op x0 x1))), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op x1 (op x0 x0)) (op x1 x1)) (op x1 x0))))).trans ((e6 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op x1 (op x0 x0)) (op x1 x1)) (op x1 x0)))) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op x0 x1) (op x0 x0)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x0)))).trans ((e15 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op (op x0 x1) (op x0 x0)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x0))) = x1))
  have e21 : ∀ (x0 x1 x3 x4 : M), (op (op (op x1 (op x0 x0)) (op (op x0 (op x0 x4)) (op x0 (op x0 x4)))) (op x3 x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op (op x1 (op x0 x0)) (op h h)) (op x3 x0)), (e6 x0 x1 h x3)⟩) (op (op (op x1 (op x0 x0)) (op (op x0 (op x0 x4)) (op x0 (op x0 x4)))) (op x3 x0)) x4 (e6 x0 x1 (op x0 (op x0 x4)) x3)
  obtain ⟨d2, e22⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 (op x1 x1)) (op x0 x0)) (op x0 x1)) := ⟨fun x0 x1 => (op (op (op x0 (op x1 x1)) (op x0 x0)) (op x0 x1)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op (op (op x0 (op x1 x1)) (op x0 x0)) (op x0 x1)) = (d2 x0 x1) := fun x0 x1 => ((e22 x0 x1).symm : (op (op (op x0 (op x1 x1)) (op x0 x0)) (op x0 x1)) = (d2 x0 x1))
  have e25 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e22 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op (op (op x0 (op x0 x1)) (op x0 x0)) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) x0))).trans ((e21 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (op (op (op x0 (op x0 x1)) (op x0 x0)) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) x0)) = x1))
  have e53 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e18 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e25 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e66 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d2 x0 x0) (op x1 x0)))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h (op x1 x0))))) (e23 x0 x0).symm) : (op x0 (op x0 (op (d2 x0 x0) (op x1 x0)))) = (op x0 (op x0 (op (op (op (op x0 (op x0 x0)) (op x0 x0)) (op x0 x0)) (op x1 x0))))).trans ((e6 x0 (op x0 (op x0 x0)) x0 x1) : (op x0 (op x0 (op (op (op (op x0 (op x0 x0)) (op x0 x0)) (op x0 x0)) (op x1 x0)))) = x0))
  have e77 : ∀ (x0 x1 : M), (op (d2 x0 x0) (op x1 x0)) = (d2 x0 x0) := fun x0 x1 => ((((e19 x0 (op (d2 x0 x0) (op x1 x0))).symm : (op (d2 x0 x0) (op x1 x0)) = (d1 (op x0 (op (d2 x0 x0) (op x1 x0))) x0)).trans ((e53 x0 (op x0 (op (d2 x0 x0) (op x1 x0)))).symm : (d1 (op x0 (op (d2 x0 x0) (op x1 x0))) x0) = (d2 (op x0 (op x0 (op (d2 x0 x0) (op x1 x0)))) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e66 x0 x1)) : (d2 (op x0 (op x0 (op (d2 x0 x0) (op x1 x0)))) x0) = (d2 x0 x0)))
  have e83 : ∀ (x0 x1 : M), (op x0 x1) = (d1 (d2 x1 x1) (d2 x1 x1)) := fun x0 x1 => (((e19 (d2 x1 x1) (op x0 x1)).symm : (op x0 x1) = (d1 (op (d2 x1 x1) (op x0 x1)) (d2 x1 x1))).trans ((congrArg (fun (h : M) => (d1 h (d2 x1 x1))) (e77 x1 x0)) : (d1 (op (d2 x1 x1) (op x0 x1)) (d2 x1 x1)) = (d1 (d2 x1 x1) (d2 x1 x1))))
  have e90 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 (d2 (op x1 x0) (op x1 x0)) (d2 (op x1 x0) (op x1 x0))))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e83 (op (op x0 (op x0 x0)) (op x2 x2)) (op x1 x0)).symm) : (op x0 (op x0 (d1 (d2 (op x1 x0) (op x1 x0)) (d2 (op x1 x0) (op x1 x0))))) = (op x0 (op x0 (op (op (op x0 (op x0 x0)) (op x2 x2)) (op x1 x0))))).trans ((e6 x0 x0 x2 x1) : (op x0 (op x0 (op (op (op x0 (op x0 x0)) (op x2 x2)) (op x1 x0)))) = x2))
  intro ua ub
  exact (e90 ua ua ua).symm.trans (e90 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x2 (op x1 x1)) (op x0 x0)) (op x3 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
