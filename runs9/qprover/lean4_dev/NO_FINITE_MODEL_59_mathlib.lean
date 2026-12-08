import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x1 (op x0 (op x0 x1))) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x1 (op x0 (op x0 x1))) x1)) x1) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (op x2 (op x2 x0))) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x0 (op x2 (op x2 x0))) x0)) x0) = x2)
  have e32 : ∀ (x0 x1 x3 : M), (op (op x0 (op (op (op (op x0 x1) x3) x0) (op (op (op (op x0 x1) x3) x0) x0))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) h) x0)) (fun (h : M) => ⟨(op (op x0 (op h (op h x0))) x0), (e6 x0 x1 h)⟩) (op (op x0 (op (op (op (op x0 x1) x3) x0) (op (op (op (op x0 x1) x3) x0) x0))) x0) x3 (e6 x0 x1 (op (op (op x0 x1) x3) x0))
  obtain ⟨d2, e33⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 (op x0 x1))) x1) := ⟨fun x0 x1 => (op (op x1 (op x0 (op x0 x1))) x1), fun x0 x1 => rfl⟩
  have e34 : ∀ (x0 x1 : M), (op (op x0 (op x1 (op x1 x0))) x0) = (d2 x1 x0) := fun x0 x1 => ((e33 x1 x0).symm : (op (op x0 (op x1 (op x1 x0))) x0) = (d2 x1 x0))
  have e36 : ∀ (x0 x1 x2 : M), (d2 (op (op (op x0 x1) x2) x0) x0) = x2 := fun x0 x1 x2 => (((e33 (op (op (op x0 x1) x2) x0) x0) : (d2 (op (op (op x0 x1) x2) x0) x0) = (op (op x0 (op (op (op (op x0 x1) x2) x0) (op (op (op (op x0 x1) x2) x0) x0))) x0)).trans ((e32 x0 x1 x2) : (op (op x0 (op (op (op (op x0 x1) x2) x0) (op (op (op (op x0 x1) x2) x0) x0))) x0) = x2))
  obtain ⟨d3, e73⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x0) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) x1), fun x0 x1 => rfl⟩
  have e74 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x0) = (d3 x1 x0) := fun x0 x1 => ((e73 x1 x0).symm : (op (op (op x0 x1) x1) x0) = (d3 x1 x0))
  have e75 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e73 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op (op x1 x0) x0) x1) x1)).trans ((e36 x1 x0 x0) : (d2 (op (op (op x1 x0) x0) x1) x1) = x0))
  have e113 : ∀ (x0 x1 : M), (d2 (op (d2 x0 x1) x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e34 x1 x0).symm) : (d2 (op (d2 x0 x1) x1) x1) = (d2 (op (op (op x1 (op x0 (op x0 x1))) x1) x1) x1)).trans ((e36 x1 (op x0 (op x0 x1)) x1) : (d2 (op (op (op x1 (op x0 (op x0 x1))) x1) x1) x1) = x1))
  have e140 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e36 x1 x0 x0).symm) : (d2 (op x0 x1) x1) = (d2 (op (d2 (op (op (op x1 x0) x0) x1) x1) x1) x1)).trans ((e113 (op (op (op x1 x0) x0) x1) x1) : (d2 (op (d2 (op (op (op x1 x0) x0) x1) x1) x1) x1) = x1))
  have e149 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e75 x0 x1).symm : x0 = (d2 (d3 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e74 x1 x0).symm) : (d2 (d3 x0 x1) x1) = (d2 (op (op (op x1 x0) x0) x1) x1))).trans ((e140 (op (op x1 x0) x0) x1) : (d2 (op (op (op x1 x0) x0) x1) x1) = x1))
  intro ua ub
  exact (e149 ua ua).symm.trans (e149 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x1 (op x0 (op x0 x1))) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
