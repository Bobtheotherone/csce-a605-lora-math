import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) x1) (op x0 (op (op x0 x1) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) x1) (op x0 (op (op x0 x1) (op x1 x1)))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x2 (op (op x2 x0) (op x0 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) x0) (op x2 (op (op x2 x0) (op x0 x0)))) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x0 x1) (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) (op x1 x1))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) (op x1 x1))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op (op x0 x1) (op x1 x1))) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e9 x2 x0).symm) : (op (op (op x0 x1) x0) (d1 x2 x0)) = (op (op (op x0 x1) x0) (op x2 (op (op x2 x0) (op x0 x0))))).trans ((e4 x0 x1 x2) : (op (op (op x0 x1) x0) (op x2 (op (op x2 x0) (op x0 x0)))) = x2))
  have e16 : ∀ (x0 x1 x3 : M), (d1 (op (op (op x0 x1) x0) x3) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) x0) h)) (fun (h : M) => ⟨(d1 h x0), (e15 x0 x1 h)⟩) (d1 (op (op (op x0 x1) x0) x3) x0) x3 (e15 x0 x1 (op (op (op x0 x1) x0) x3))
  have e17 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x0) x2) x0) = x2 := fun x0 x1 x2 => ((e16 x0 x1 x2) : (d1 (op (op (op x0 x1) x0) x2) x0) = x2)
  have e19 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1) x0) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x0) (d1 x2 x0))) (e9 x0 x1).symm) : (op (op (d1 x0 x1) x0) (d1 x2 x0)) = (op (op (op x0 (op (op x0 x1) (op x1 x1))) x0) (d1 x2 x0))).trans ((e15 x0 (op (op x0 x1) (op x1 x1)) x2) : (op (op (op x0 (op (op x0 x1) (op x1 x1))) x0) (d1 x2 x0)) = x2))
  obtain ⟨d2, e23⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) x0), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e23 x1 x0).symm : (op (op (op x0 x1) x0) x1) = (d2 x1 x0))
  have e25 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e23 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (op (op x1 x0) x1) x0) x1)).trans ((e17 x1 x0 x0) : (d1 (op (op (op x1 x0) x1) x0) x1) = x0))
  have e44 : ∀ (x0 x1 : M), (op x0 (d1 x1 (d1 x0 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1 (d1 x0 x0)))) (e19 x0 x0 x0).symm) : (op x0 (d1 x1 (d1 x0 x0))) = (op (op (op (d1 x0 x0) x0) (d1 x0 x0)) (d1 x1 (d1 x0 x0)))).trans ((e15 (d1 x0 x0) x0 x1) : (op (op (op (d1 x0 x0) x0) (d1 x0 x0)) (d1 x1 (d1 x0 x0))) = x1))
  have e56 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (d1 x2 x1))) (e44 x1 x0).symm) : (op (op x0 x1) (d1 x2 x1)) = (op (op (op x1 (d1 x0 (d1 x1 x1))) x1) (d1 x2 x1))).trans ((e15 x1 (d1 x0 (d1 x1 x1)) x2) : (op (op (op x1 (d1 x0 (d1 x1 x1))) x1) (d1 x2 x1)) = x2))
  have e72 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) (d1 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x1) (d1 x0 x2))) (e56 (d1 x0 x2) x2 x0).symm) : (d1 (op x0 x1) (d1 x0 x2)) = (d1 (op (op (op (d1 x0 x2) x2) (d1 x0 x2)) x1) (d1 x0 x2))).trans ((e17 (d1 x0 x2) x2 x1) : (d1 (op (op (op (d1 x0 x2) x2) (d1 x0 x2)) x1) (d1 x0 x2)) = x1))
  have e74 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e25 x2 x1).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (d2 x2 x1) x1))).trans ((e56 x0 x1 (d2 x2 x1)) : (op (op x0 x1) (d1 (d2 x2 x1) x1)) = (d2 x2 x1)))
  have e75 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x2 x0))) (e24 x1 x0).symm) : (op (d2 x0 x1) (d1 x2 x0)) = (op (op (op (op x1 x0) x1) x0) (d1 x2 x0))).trans ((e56 (op (op x1 x0) x1) x0 x2) : (op (op (op (op x1 x0) x1) x0) (d1 x2 x0)) = x2))
  have e81 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (d1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (d1 x0 x2)))) (e56 x0 x2 x0).symm) : (op x0 (d1 x1 (d1 x0 x2))) = (op (op (op x0 x2) (d1 x0 x2)) (d1 x1 (d1 x0 x2)))).trans ((e56 (op x0 x2) (d1 x0 x2) x1) : (op (op (op x0 x2) (d1 x0 x2)) (d1 x1 (d1 x0 x2))) = x1))
  have e101 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (d1 (d2 x1 x2) x3)) = (d1 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h (d1 (d2 x1 x2) x3))) (e75 x1 x2 x0).symm) : (d1 x0 (d1 (d2 x1 x2) x3)) = (d1 (op (d2 x1 x2) (d1 x0 x1)) (d1 (d2 x1 x2) x3))).trans ((e72 (d2 x1 x2) (d1 x0 x1) x3) : (d1 (op (d2 x1 x2) (d1 x0 x1)) (d1 (d2 x1 x2) x3)) = (d1 x0 x1)))
  have e120 : ∀ (x0 x1 : M), (op x0 (d2 (op x1 x1) x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e74 x0 x1 (op x1 x1)).symm) : (op x0 (d2 (op x1 x1) x1)) = (op x0 (op (op x0 x1) (op x1 x1)))).trans ((e9 x0 x1) : (op x0 (op (op x0 x1) (op x1 x1))) = (d1 x0 x1)))
  have e121 : ∀ (x0 x1 x2 : M), (d2 (op x0 x0) x0) = (d1 (d1 x1 x0) (d1 x1 x2)) := fun x0 x1 x2 => (((e72 x1 (d2 (op x0 x0) x0) x2).symm : (d2 (op x0 x0) x0) = (d1 (op x1 (d2 (op x0 x0) x0)) (d1 x1 x2))).trans ((congrArg (fun (h : M) => (d1 h (d1 x1 x2))) (e120 x1 x0)) : (d1 (op x1 (d2 (op x0 x0) x0)) (d1 x1 x2)) = (d1 (d1 x1 x0) (d1 x1 x2))))
  have e225 : ∀ (x0 x1 : M), (d1 x0 x0) = (d2 (op x1 x1) x1) := fun x0 x1 => ((((e101 x0 x0 x1 x0).symm : (d1 x0 x0) = (d1 x0 (d1 (d2 x0 x1) x0))).trans ((congrArg (fun (h : M) => (d1 h (d1 (d2 x0 x1) x0))) (e25 x0 x1).symm) : (d1 x0 (d1 (d2 x0 x1) x0)) = (d1 (d1 (d2 x0 x1) x1) (d1 (d2 x0 x1) x0)))).trans ((e121 x1 (d2 x0 x1) x0).symm : (d1 (d1 (d2 x0 x1) x1) (d1 (d2 x0 x1) x0)) = (d2 (op x1 x1) x1)))
  have e268 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => ((((e120 x0 x1).symm : (d1 x0 x1) = (op x0 (d2 (op x1 x1) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e225 (d1 x0 x2) x1).symm) : (op x0 (d2 (op x1 x1) x1)) = (op x0 (d1 (d1 x0 x2) (d1 x0 x2))))).trans ((e81 x0 (d1 x0 x2) x2) : (op x0 (d1 (d1 x0 x2) (d1 x0 x2))) = (d1 x0 x2)))
  have e299 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e268 (d2 x0 x1) x1 x2).symm : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x1) x1)).trans ((e25 x0 x1) : (d1 (d2 x0 x1) x1) = x0))
  have e313 : ∀ (x0 x1 : M), (d2 (op x0 x0) x0) = x1 := fun x0 x1 => (((e225 (d2 x1 x0) x0).symm : (d2 (op x0 x0) x0) = (d1 (d2 x1 x0) (d2 x1 x0))).trans ((e299 x1 x0 (d2 x1 x0)) : (d1 (d2 x1 x0) (d2 x1 x0)) = x1))
  intro ua ub
  exact (e313 ua ua).symm.trans (e313 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) x1) (op x0 (op (op x0 x1) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
