import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x0)) x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x0)) x2)) x1) x1) := e0
  have e12 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op x1 x1)) x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op x1 x1)) x2)) x0) x0) = x1)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e25 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e24 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e242 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (d1 x1) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (e25 x1).symm) : (op (op (op x0 (op (d1 x1) x2)) x0) x0) = (op (op (op x0 (op (op x1 (op x1 x1)) x2)) x0) x0)).trans ((e12 x0 x1 x2) : (op (op (op x0 (op (op x1 (op x1 x1)) x2)) x0) x0) = x1))
  have e245 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op (op x3 x0) x0)) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (op (d1 h) x2)), (e242 x0 h x2)⟩) (op x0 (op (d1 (op (op x3 x0) x0)) x2)) x3 (e242 x0 (op (op x3 x0) x0) x2)
  have e250 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 (op (op x1 x0) x0)) x2)) = x1 := fun x0 x1 x2 => ((e245 x0 x2 x1) : (op x0 (op (d1 (op (op x1 x0) x0)) x2)) = x1)
  have e395 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e250 (d1 x2) x1 x0).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (d1 x2) (op (d1 (op (op x1 (d1 x2)) (d1 x2))) x0))) x0) x0)).trans ((e242 x0 x2 (op (d1 (op (op x1 (d1 x2)) (d1 x2))) x0)) : (op (op (op x0 (op (d1 x2) (op (d1 (op (op x1 (d1 x2)) (d1 x2))) x0))) x0) x0) = x2))
  intro ua ub
  exact (e395 ua ua ua).symm.trans (e395 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x0)) x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
