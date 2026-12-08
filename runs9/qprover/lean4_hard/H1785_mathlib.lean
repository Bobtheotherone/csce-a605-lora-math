import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x1) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x1) x0) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x2)) x0) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x2)) x0) x2) x0) x0) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 (op x1 (op x3 x0))) x0) (op x3 x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op x1 h)) x0) h) x0), (e2 x0 x1 h)⟩) (op (op (op (op x0 (op x1 (op x3 x0))) x0) (op x3 x0)) x0) x3 (e2 x0 x1 (op x3 x0))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op x0 x0)) x1) x0) x1) := ⟨fun x0 x1 => (op (op (op (op x1 (op x0 x0)) x1) x0) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 (op x0 x0)) x1) x0) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op x1 (op x0 x0)) x1) x0) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op (op x0 x1) (op x0 x1))) x1) (op x0 x1)) x1)).trans ((e3 x1 (op x0 x1) x0) : (op (op (op (op x1 (op (op x0 x1) (op x0 x1))) x1) (op x0 x1)) x1) = x0))
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x1 (op (op x3 x0) x0))) x0) (op (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 (op x1 h)) x0) h), (e2 x0 x1 h)⟩) (op (op (op x0 (op x1 (op (op x3 x0) x0))) x0) (op (op x3 x0) x0)) x3 (e2 x0 x1 (op (op x3 x0) x0))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 (op x0 x0)) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 (op x0 x0)) x1) x0), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e10 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op x1 (op x0 x0)) x1) x0) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op x1 (op x0 x0)) x1) x0) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e10 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op (op x0 x1) x1) (op (op x0 x1) x1))) x1) (op (op x0 x1) x1))).trans ((e9 x1 (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op (op x0 x1) x1) (op (op x0 x1) x1))) x1) (op (op x0 x1) x1)) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x2) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) x0) x2) x0) x0)) (e2 x2 x0 x1).symm) : (op (op (op (op (op x0 x1) x0) x2) x0) x0) = (op (op (op (op (op x0 (op (op (op (op (op x2 (op x0 x1)) x2) x1) x2) x2)) x0) x2) x0) x0)).trans ((e2 x0 (op (op (op (op x2 (op x0 x1)) x2) x1) x2) x2) : (op (op (op (op (op x0 (op (op (op (op (op x2 (op x0 x1)) x2) x1) x2) x2)) x0) x2) x0) x0) = x2))
  have e24 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e28 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e6 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e13 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e70 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d2 x2 x0) := fun x0 x1 x2 => ((((e7 (op (op (op x0 x1) x0) x2) x0).symm : (op (op (op x0 x1) x0) x2) = (d1 (op (op (op (op x0 x1) x0) x2) x0) x0)).trans ((e28 (op (op (op (op x0 x1) x0) x2) x0) x0).symm : (d1 (op (op (op (op x0 x1) x0) x2) x0) x0) = (d2 (op (op (op (op (op x0 x1) x0) x2) x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e15 x0 x1 x2)) : (d2 (op (op (op (op (op x0 x1) x0) x2) x0) x0) x0) = (d2 x2 x0)))
  have e98 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d1 (d2 x2 x0) x2) := fun x0 x1 x2 => (((e7 (op (op x0 x1) x0) x2).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e70 x0 x1 x2)) : (d1 (op (op (op x0 x1) x0) x2) x2) = (d1 (d2 x2 x0) x2)))
  have e107 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d1 (d2 x2 x0) x2) x0) := fun x0 x1 x2 => (((e7 (op x0 x1) x0).symm : (op x0 x1) = (d1 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e98 x0 x1 x2)) : (d1 (op (op x0 x1) x0) x0) = (d1 (d1 (d2 x2 x0) x2) x0)))
  have e129 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e7 (op x0 x1) x0).symm : (op x0 x1) = (d1 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e98 x0 x1 x0)) : (d1 (op (op x0 x1) x0) x0) = (d1 (d1 (d2 x0 x0) x0) x0))).trans ((e107 x0 x2 x0).symm : (d1 (d1 (d2 x0 x0) x0) x0) = (op x0 x2)))
  have e132 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e129 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e6 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e138 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((e70 x1 x0 x0).symm : (d2 x0 x1) = (op (op (op x1 x0) x1) x0)).trans ((e129 (op (op x1 x0) x1) x0 x2) : (op (op (op x1 x0) x1) x0) = (op (op (op x1 x0) x1) x2))).trans ((e70 x1 x0 x2) : (op (op (op x1 x0) x1) x2) = (d2 x2 x1)))
  have e155 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e24 x0 x1).symm : (d1 x0 x1) = (op (d2 x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e138 x2 x1 x0).symm) : (op (d2 x0 x1) x1) = (op (d2 x2 x1) x1))).trans ((e24 x2 x1) : (op (d2 x2 x1) x1) = (d1 x2 x1)))
  have e170 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e132 x0 x0 x0).symm : x0 = (op (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e155 x1 x0 x0).symm) : (op (d1 x0 x0) x0) = (op (d1 x1 x0) x0))).trans ((e132 x1 x0 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e170 ua ua).symm.trans (e170 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x0)) x1) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
