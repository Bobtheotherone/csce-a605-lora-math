import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x0 x2) (op x0 x0)) x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x0 x2) (op x0 x0)) x3)) x1) x1) := e0
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op (op x1 x2) (op x1 x1)) x3)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op (op x1 x2) (op x1 x1)) x3)) x0) x0) = x1)
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op (op x0 x0) (op x0 x0)) x0) := ⟨fun x0 => (op (op (op x0 x0) (op x0 x0)) x0), fun x0 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e28 x1)) : (op (op (op x0 (d3 x1)) x0) x0) = (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) x1)) x0) x0)).trans ((e6 x0 x1 x1 x1) : (op (op (op x0 (op (op (op x1 x1) (op x1 x1)) x1)) x0) x0) = x1))
  have e62 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h)), (e30 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0))) x2 (e30 x0 (op (op x2 x0) x0))
  have e63 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0))) = x1 := fun x0 x1 => ((e62 x0 x1) : (op x0 (d3 (op (op x1 x0) x0))) = x1)
  have e130 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e63 (op (op x2 x0) (op x2 x2)) x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (op (op x2 x0) (op x2 x2)) (d3 (op (op x1 (op (op x2 x0) (op x2 x2))) (op (op x2 x0) (op x2 x2)))))) x0) x0)).trans ((e6 x0 x2 x0 (d3 (op (op x1 (op (op x2 x0) (op x2 x2))) (op (op x2 x0) (op x2 x2))))) : (op (op (op x0 (op (op (op x2 x0) (op x2 x2)) (d3 (op (op x1 (op (op x2 x0) (op x2 x2))) (op (op x2 x0) (op x2 x2)))))) x0) x0) = x2))
  intro ua ub
  exact (e130 ua ua ua).symm.trans (e130 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x0 x2) (op x0 x0)) x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
