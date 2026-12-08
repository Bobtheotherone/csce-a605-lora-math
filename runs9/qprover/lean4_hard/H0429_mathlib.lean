import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) x0) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 x0)) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) (op x0 x0)) x2) x0) x0) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) (op x0 x0)) (op x3 x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) (op x0 x0)) h) x0), (e2 x0 x1 h)⟩) (op (op (op (op x0 x1) (op x0 x0)) (op x3 x0)) x0) x3 (e2 x0 x1 (op x3 x0))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) (op x1 x1)) x0) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x1 x1)) x0) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) (op x1 x1)) x0) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op x1 x0) (op x1 x1)) x0) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) (op x1 x1)) (op x0 x1)) x1)).trans ((e3 x1 (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) (op x1 x1)) (op x0 x1)) x1) = x0))
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (op x0 x0)) (op (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 x1) (op x0 x0)) h), (e2 x0 x1 h)⟩) (op (op (op x0 x1) (op x0 x0)) (op (op x3 x0) x0)) x3 (e2 x0 x1 (op (op x3 x0) x0))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op (op x1 x0) (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x0 x0)) x1) = (d2 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op (op (op x0 x1) (op x0 x0)) x1) = (d2 x1 x0))
  have e12 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e10 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op x1 x0) (op x1 x1)) x0) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op x1 x0) (op x1 x1)) x0) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e10 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op x0 x1) x1)) (op x1 x1)) (op (op x0 x1) x1))).trans ((e9 x1 (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op x0 x1) x1)) (op x1 x1)) (op (op x0 x1) x1)) = x0))
  have e23 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e25 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 x0)) x2) = (d2 x2 x0) := fun x0 x1 x2 => (((e13 (op (op (op x0 x1) (op x0 x0)) x2) x0).symm : (op (op (op x0 x1) (op x0 x0)) x2) = (d2 (op (op (op (op (op x0 x1) (op x0 x0)) x2) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e2 x0 x1 x2)) : (d2 (op (op (op (op (op x0 x1) (op x0 x0)) x2) x0) x0) x0) = (d2 x2 x0)))
  have e34 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x0) = (op (op x1 x0) (op x1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e11 x1 x0).symm) : (d1 (d2 x0 x1) x0) = (d1 (op (op (op x1 x0) (op x1 x1)) x0) x0)).trans ((e7 (op (op x1 x0) (op x1 x1)) x0) : (d1 (op (op (op x1 x0) (op x1 x1)) x0) x0) = (op (op x1 x0) (op x1 x1))))
  have e79 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x1) x0) (op x1 x1)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e34 x0 x1)) : (d1 (d1 (d2 x0 x1) x0) (op x1 x1)) = (d1 (op (op x1 x0) (op x1 x1)) (op x1 x1))).trans ((e7 (op x1 x0) (op x1 x1)) : (d1 (op (op x1 x0) (op x1 x1)) (op x1 x1)) = (op x1 x0)))
  have e85 : ∀ (x0 x1 x2 : M), (op (d1 (d2 x0 x1) x0) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e34 x0 x1)) : (op (d1 (d2 x0 x1) x0) x2) = (op (op (op x1 x0) (op x1 x1)) x2)).trans ((e25 x1 x0 x2) : (op (op (op x1 x0) (op x1 x1)) x2) = (d2 x2 x1)))
  have e90 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x0) = (d1 (d2 x2 x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e85 x2 x1 x0).symm) : (d1 (d2 x0 x1) x0) = (d1 (op (d1 (d2 x2 x1) x2) x0) x0)).trans ((e7 (d1 (d2 x2 x1) x2) x0) : (d1 (op (d1 (d2 x2 x1) x2) x0) x0) = (d1 (d2 x2 x1) x2)))
  have e128 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e79 x1 x0).symm : (op x0 x1) = (d1 (d1 (d2 x1 x0) x1) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e90 x2 x0 x1).symm) : (d1 (d1 (d2 x1 x0) x1) (op x0 x0)) = (d1 (d1 (d2 x2 x0) x2) (op x0 x0)))).trans ((e79 x2 x0) : (d1 (d1 (d2 x2 x0) x2) (op x0 x0)) = (op x0 x2)))
  have e133 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e128 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e6 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e137 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((e25 x1 x0 x0).symm : (d2 x0 x1) = (op (op (op x1 x0) (op x1 x1)) x0)).trans ((e128 (op (op x1 x0) (op x1 x1)) x0 x2) : (op (op (op x1 x0) (op x1 x1)) x0) = (op (op (op x1 x0) (op x1 x1)) x2))).trans ((e25 x1 x0 x2) : (op (op (op x1 x0) (op x1 x1)) x2) = (d2 x2 x1)))
  have e160 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e23 x0 x1).symm : (d1 x0 x1) = (op (d2 x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e137 x2 x1 x0).symm) : (op (d2 x0 x1) x1) = (op (d2 x2 x1) x1))).trans ((e23 x2 x1) : (op (d2 x2 x1) x1) = (d1 x2 x1)))
  have e182 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e133 x0 x0 x0).symm : x0 = (op (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e160 x1 x0 x0).symm) : (op (d1 x0 x0) x0) = (op (d1 x1 x0) x0))).trans ((e133 x1 x0 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e182 ua ua).symm.trans (e182 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
