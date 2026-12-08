import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x1 (op (op (op x0 x1) x0) x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x1 (op (op (op x0 x1) x0) x0)) x1)) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (op (op (op x2 x0) x2) x2)) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x0 (op (op (op x2 x0) x2) x2)) x0)) x0) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) x0) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op (op x0 x1) x0) x0) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (d1 x2 x0)) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op (op x0 h) x0)) x0)) (e9 x2 x0).symm) : (op (op (op x0 x1) (op (op x0 (d1 x2 x0)) x0)) x0) = (op (op (op x0 x1) (op (op x0 (op (op (op x2 x0) x2) x2)) x0)) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 x1) (op (op x0 (op (op (op x2 x0) x2) x2)) x0)) x0) = x2))
  have e22 : ∀ (x0 x1 x3 : M), (op (op x0 (d1 (op (op (op x0 x1) x3) x0) x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) h) x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x0)) x0), (e15 x0 x1 h)⟩) (op (op x0 (d1 (op (op (op x0 x1) x3) x0) x0)) x0) x3 (e15 x0 x1 (op (op (op x0 x1) x3) x0))
  obtain ⟨d3, e23⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (d1 x0 x1)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x1)) x1), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (op x0 (d1 x1 x0)) x0) = (d3 x1 x0) := fun x0 x1 => ((e23 x1 x0).symm : (op (op x0 (d1 x1 x0)) x0) = (d3 x1 x0))
  have e26 : ∀ (x0 x1 x2 : M), (d3 (op (op (op x0 x1) x2) x0) x0) = x2 := fun x0 x1 x2 => (((e23 (op (op (op x0 x1) x2) x0) x0) : (d3 (op (op (op x0 x1) x2) x0) x0) = (op (op x0 (d1 (op (op (op x0 x1) x2) x0) x0)) x0)).trans ((e22 x0 x1 x2) : (op (op x0 (d1 (op (op (op x0 x1) x2) x0) x0)) x0) = x2))
  obtain ⟨d4, e52⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x0) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) x1), fun x0 x1 => rfl⟩
  have e53 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x0) = (d4 x1 x0) := fun x0 x1 => ((e52 x1 x0).symm : (op (op (op x0 x1) x1) x0) = (d4 x1 x0))
  have e54 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e52 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op (op x1 x0) x0) x1) x1)).trans ((e26 x1 x0 x0) : (d3 (op (op (op x1 x0) x0) x1) x1) = x0))
  have e72 : ∀ (x0 x1 : M), (d3 (op (d3 x0 x1) x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e24 x1 x0).symm) : (d3 (op (d3 x0 x1) x1) x1) = (d3 (op (op (op x1 (d1 x0 x1)) x1) x1) x1)).trans ((e26 x1 (d1 x0 x1) x1) : (d3 (op (op (op x1 (d1 x0 x1)) x1) x1) x1) = x1))
  have e140 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e26 x1 x0 x0).symm) : (d3 (op x0 x1) x1) = (d3 (op (d3 (op (op (op x1 x0) x0) x1) x1) x1) x1)).trans ((e72 (op (op (op x1 x0) x0) x1) x1) : (d3 (op (d3 (op (op (op x1 x0) x0) x1) x1) x1) x1) = x1))
  have e149 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e54 x0 x1).symm : x0 = (d3 (d4 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e53 x1 x0).symm) : (d3 (d4 x0 x1) x1) = (d3 (op (op (op x1 x0) x0) x1) x1))).trans ((e140 (op (op x1 x0) x0) x1) : (d3 (op (op (op x1 x0) x0) x1) x1) = x1))
  intro ua ub
  exact (e149 ua ua).symm.trans (e149 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x1 (op (op (op x0 x1) x0) x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
