import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x1) x0) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x1) x0) x2) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) x2) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) x0) x2) x1) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) x0) x0) (op x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x0) x0) h), (e2 x0 x1 h)⟩) (op (op (op (op x0 x1) x0) x0) (op x3 x1)) x3 (e2 x0 x1 (op x3 x1))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x0 x1) x0) x0) x0) := ⟨fun x0 x1 => (op (op (op (op x0 x1) x0) x0) x0), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x0) x0) x0) = (d1 x0 x1) := fun x0 x1 => ((e4 x0 x1).symm : (op (op (op (op x0 x1) x0) x0) x0) = (d1 x0 x1))
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x0 x1) x0) x0) x0) x1)).trans ((e2 x0 x1 x0) : (op (op (op (op (op x0 x1) x0) x0) x0) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op (op x0 x1) x1) (op x0 x1)) (op x0 x1)) (op x0 x1))).trans ((e3 (op x0 x1) x1 x0) : (op (op (op (op (op x0 x1) x1) (op x0 x1)) (op x0 x1)) (op x0 x1)) = x0))
  have e13 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x0) x2) = (d1 x2 x1) := fun x0 x1 x2 => (((e7 (op (op (op (op x0 x1) x0) x0) x2) x1).symm : (op (op (op (op x0 x1) x0) x0) x2) = (d1 (op (op (op (op (op x0 x1) x0) x0) x2) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e2 x0 x1 x2)) : (d1 (op (op (op (op (op x0 x1) x0) x0) x2) x1) x1) = (d1 x2 x1)))
  have e16 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d1 (d1 x0 x1) x0) := fun x0 x1 => (((e7 (op (op (op x0 x1) x0) x0) x0).symm : (op (op (op x0 x1) x0) x0) = (d1 (op (op (op (op x0 x1) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e5 x0 x1)) : (d1 (op (op (op (op x0 x1) x0) x0) x0) x0) = (d1 (d1 x0 x1) x0)))
  have e37 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) x0) x0) = (op (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e16 x0 x1).symm) : (d1 (d1 (d1 x0 x1) x0) x0) = (d1 (op (op (op x0 x1) x0) x0) x0)).trans ((e7 (op (op x0 x1) x0) x0) : (d1 (op (op (op x0 x1) x0) x0) x0) = (op (op x0 x1) x0)))
  have e39 : ∀ (x0 x1 x2 : M), (op (d1 (d1 x0 x1) x0) x2) = (d1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e16 x0 x1).symm) : (op (d1 (d1 x0 x1) x0) x2) = (op (op (op (op x0 x1) x0) x0) x2)).trans ((e13 x0 x1 x2) : (op (op (op (op x0 x1) x0) x0) x2) = (d1 x2 x1)))
  have e40 : ∀ (x0 x1 x2 : M), (op (d1 x0 (op x0 x1)) x2) = (d1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 h (op x0 x1)) x2)) (e7 x0 x1).symm) : (op (d1 x0 (op x0 x1)) x2) = (op (d1 (d1 (op x0 x1) x1) (op x0 x1)) x2)).trans ((e39 (op x0 x1) x1 x2) : (op (d1 (d1 (op x0 x1) x1) (op x0 x1)) x2) = (d1 x2 x1)))
  have e41 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (d1 (d1 x2 x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e39 x2 x1 x0).symm) : (d1 (d1 x0 x1) x0) = (d1 (op (d1 (d1 x2 x1) x2) x0) x0)).trans ((e7 (d1 (d1 x2 x1) x2) x0) : (d1 (op (d1 (d1 x2 x1) x2) x0) x0) = (d1 (d1 x2 x1) x2)))
  have e43 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (d1 x2 (op x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e40 x2 x1 x0).symm) : (d1 (d1 x0 x1) x0) = (d1 (op (d1 x2 (op x2 x1)) x0) x0)).trans ((e7 (d1 x2 (op x2 x1)) x0) : (d1 (op (d1 x2 (op x2 x1)) x0) x0) = (d1 x2 (op x2 x1))))
  have e49 : ∀ (x0 x1 x2 : M), (d1 x0 (op x0 x1)) = (d1 x2 (op x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e7 x0 x1).symm) : (d1 x0 (op x0 x1)) = (d1 (d1 (op x0 x1) x1) (op x0 x1))).trans ((e43 (op x0 x1) x1 x2) : (d1 (d1 (op x0 x1) x1) (op x0 x1)) = (d1 x2 (op x2 x1))))
  have e62 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d1 (d1 (d1 x2 x1) x2) x0) := fun x0 x1 x2 => (((e37 x0 x1).symm : (op (op x0 x1) x0) = (d1 (d1 (d1 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e41 x0 x1 x2)) : (d1 (d1 (d1 x0 x1) x0) x0) = (d1 (d1 (d1 x2 x1) x2) x0)))
  have e74 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x0 x1)) x2) = (d1 x2 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op h (d1 x0 x1)) x2)) (e6 x0 x1).symm) : (op (op x0 (d1 x0 x1)) x2) = (op (op (op (d1 x0 x1) x1) (d1 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e62 (d1 x0 x1) x1 x0)) : (op (op (op (d1 x0 x1) x1) (d1 x0 x1)) x2) = (op (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x2))).trans ((e39 (d1 x0 x1) x0 x2) : (op (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x2) = (d1 x2 x0)))
  have e95 : ∀ (x0 x1 : M), (d1 (d1 x0 (d1 x0 x1)) x0) = x0 := fun x0 x1 => ((((e16 x0 (d1 x0 x1)).symm : (d1 (d1 x0 (d1 x0 x1)) x0) = (op (op (op x0 (d1 x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e74 x0 x1 x0)) : (op (op (op x0 (d1 x0 x1)) x0) x0) = (op (d1 x0 x0) x0))).trans ((e6 x0 x0) : (op (d1 x0 x0) x0) = x0))
  have e113 : ∀ (x0 x1 x2 : M), (d1 x0 (d1 x1 x2)) = (op x1 x0) := fun x0 x1 x2 => (((e39 x1 (d1 x1 x2) x0).symm : (d1 x0 (d1 x1 x2)) = (op (d1 (d1 x1 (d1 x1 x2)) x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e95 x1 x2)) : (op (d1 (d1 x1 (d1 x1 x2)) x1) x0) = (op x1 x0)))
  have e148 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e113 x1 x0 (op x0 x0)).symm : (op x0 x1) = (d1 x1 (d1 x0 (op x0 x0)))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e49 x2 x0 x0).symm) : (d1 x1 (d1 x0 (op x0 x0))) = (d1 x1 (d1 x2 (op x2 x0))))).trans ((e113 x1 x2 (op x2 x0)) : (d1 x1 (d1 x2 (op x2 x0))) = (op x2 x1)))
  have e155 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e148 (d1 x2 x1) x1 x0).symm : (op x0 x1) = (op (d1 x2 x1) x1)).trans ((e6 x2 x1) : (op (d1 x2 x1) x1) = x2))
  intro ua ub
  exact (e155 ua ua ua).symm.trans (e155 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x1) x0) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
