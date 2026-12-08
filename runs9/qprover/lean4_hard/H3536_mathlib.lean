import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 (op x2 x1))) x1) x0) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 (op x2 x1))) x1) x0) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 (op x1 x0))) x0) x2) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 (op x1 x0))) x0) x2) x0) = x2)
  have e7 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 (op x1 x0))) x0) (op x3 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x0 (op x1 x0))) x0) h), (e4 x0 x1 h)⟩) (op (op (op x0 (op x0 (op x1 x0))) x0) (op x3 x0)) x3 (e4 x0 x1 (op x3 x0))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 (op x0 x1))) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 (op x1 (op x0 x1))) x1) x0), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x1 (op x0 x1))) x1) x0) x1)).trans ((e4 x1 x0 x0) : (op (op (op (op x1 (op x1 (op x0 x1))) x1) x0) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op x1 (op (op x0 x1) x1))) x1) (op x0 x1))).trans ((e7 x1 (op x0 x1) x0) : (op (op (op x1 (op x1 (op (op x0 x1) x1))) x1) (op x0 x1)) = x0))
  have e12 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x0))) x0) (op x2 x0)) = x2 := fun x0 x1 x2 => ((e7 x0 x1 x2) : (op (op (op x0 (op x0 (op x1 x0))) x0) (op x2 x0)) = x2)
  have e13 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 h)) x0) x2) x0)) (e4 x0 x0 x1).symm) : (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = (op (op (op (op x0 (op x0 (op (op (op (op x0 (op x0 (op x0 x0))) x0) x1) x0))) x0) x2) x0)).trans ((e4 x0 (op (op (op x0 (op x0 (op x0 x0))) x0) x1) x2) : (op (op (op (op x0 (op x0 (op (op (op (op x0 (op x0 (op x0 x0))) x0) x1) x0))) x0) x2) x0) = x2))
  have e23 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) (op x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) x0) (op x2 x0))) (e4 x0 x0 x1).symm) : (op (op (op x0 (op x0 x1)) x0) (op x2 x0)) = (op (op (op x0 (op x0 (op (op (op (op x0 (op x0 (op x0 x0))) x0) x1) x0))) x0) (op x2 x0))).trans ((e12 x0 (op (op (op x0 (op x0 (op x0 x0))) x0) x1) x2) : (op (op (op x0 (op x0 (op (op (op (op x0 (op x0 (op x0 x0))) x0) x1) x0))) x0) (op x2 x0)) = x2))
  have e34 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) x2) = (d1 x2 x0) := fun x0 x1 x2 => (((e11 (op (op (op x0 (op x0 x1)) x0) x2) x0).symm : (op (op (op x0 (op x0 x1)) x0) x2) = (d1 (op (op (op (op x0 (op x0 x1)) x0) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e13 x0 x1 x2)) : (d1 (op (op (op (op x0 (op x0 x1)) x0) x2) x0) x0) = (d1 x2 x0)))
  have e43 : ∀ (x0 x1 x2 : M), (d1 x0 (op x0 x1)) = (op (op x1 (op x1 x2)) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e23 x1 x2 x0).symm) : (d1 x0 (op x0 x1)) = (d1 (op (op (op x1 (op x1 x2)) x1) (op x0 x1)) (op x0 x1))).trans ((e11 (op (op x1 (op x1 x2)) x1) (op x0 x1)) : (d1 (op (op (op x1 (op x1 x2)) x1) (op x0 x1)) (op x0 x1)) = (op (op x1 (op x1 x2)) x1)))
  have e58 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d1 (d1 x2 (op x2 x0)) x0) := fun x0 x1 x2 => (((e11 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e43 x2 x0 x1).symm) : (d1 (op (op x0 (op x0 x1)) x0) x0) = (d1 (d1 x2 (op x2 x0)) x0)))
  have e115 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e11 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e43 x0 x0 x1).symm) : (d1 (op (op x0 (op x0 x1)) x0) x0) = (d1 (d1 x0 (op x0 x0)) x0))).trans ((e58 x0 x2 x0).symm : (d1 (d1 x0 (op x0 x0)) x0) = (op x0 (op x0 x2))))
  have e135 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x1) = (d1 (d1 x2 x1) x1) := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d1 h x1)) (e34 x1 x0 x0).symm) : (d1 (d1 x0 x1) x1) = (d1 (op (op (op x1 (op x1 x0)) x1) x0) x1)).trans ((e34 x1 x0 (op (op (op x1 (op x1 x0)) x1) x0)).symm : (d1 (op (op (op x1 (op x1 x0)) x1) x0) x1) = (op (op (op x1 (op x1 x0)) x1) (op (op (op x1 (op x1 x0)) x1) x0)))).trans ((e115 (op (op x1 (op x1 x0)) x1) x0 x2) : (op (op (op x1 (op x1 x0)) x1) (op (op (op x1 (op x1 x0)) x1) x0)) = (op (op (op x1 (op x1 x0)) x1) (op (op (op x1 (op x1 x0)) x1) x2)))).trans ((congrArg (fun (h : M) => (op (op (op x1 (op x1 x0)) x1) h)) (e34 x1 x0 x2)) : (op (op (op x1 (op x1 x0)) x1) (op (op (op x1 (op x1 x0)) x1) x2)) = (op (op (op x1 (op x1 x0)) x1) (d1 x2 x1)))).trans ((e34 x1 x0 (d1 x2 x1)) : (op (op (op x1 (op x1 x0)) x1) (d1 x2 x1)) = (d1 (d1 x2 x1) x1)))
  have e159 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e10 (d1 x0 x1) x1).symm : (d1 x0 x1) = (op (d1 (d1 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e135 x2 x1 x0).symm) : (op (d1 (d1 x0 x1) x1) x1) = (op (d1 (d1 x2 x1) x1) x1))).trans ((e10 (d1 x2 x1) x1) : (op (d1 (d1 x2 x1) x1) x1) = (d1 x2 x1)))
  have e174 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e10 x0 x0).symm : x0 = (op (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e159 x1 x0 x0).symm) : (op (d1 x0 x0) x0) = (op (d1 x1 x0) x0))).trans ((e10 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e174 ua ua).symm.trans (e174 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 (op x2 x1))) x1) x0) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
