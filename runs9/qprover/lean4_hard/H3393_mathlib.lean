import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 x1) (op (op (op x0 x1) (op (op x0 x3) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 x1) (op (op (op x0 x1) (op (op x0 x3) x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x0) (op (op x2 x3) x2)) x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x0) (op (op x2 x3) x2)) x0))) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op (op x0 x2) x0)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op (op x0 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x2) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x1) (op (op x0 x2) x0)) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (d1 x2 x0 x3) x0))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (e9 x2 x0 x3).symm) : (op x0 (op (op x1 x0) (op (d1 x2 x0 x3) x0))) = (op x0 (op (op x1 x0) (op (op (op x2 x0) (op (op x2 x3) x2)) x0)))).trans ((e4 x0 x1 x2 x3) : (op x0 (op (op x1 x0) (op (op (op x2 x0) (op (op x2 x3) x2)) x0))) = x2))
  have e23 : ∀ (x0 x1 x3 x4 : M), (op (d1 (op x0 (op (op x1 x0) x4)) x0 x3) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 (op (op x1 x0) h))) (fun (h : M) => ⟨(op (d1 h x0 x3) x0), (e16 x0 x1 h x3)⟩) (op (d1 (op x0 (op (op x1 x0) x4)) x0 x3) x0) x4 (e16 x0 x1 (op x0 (op (op x1 x0) x4)) x3)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d3 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e24 x2 x0)) : (op x0 (op (op x1 x0) (d3 x2 x0))) = (op x0 (op (op x1 x0) (op (d1 x2 x0 x2) x0)))).trans ((e16 x0 x1 x2 x2) : (op x0 (op (op x1 x0) (op (d1 x2 x0 x2) x0))) = x2))
  have e28 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 (op (op x1 x0) x2)) x0 x3) x0) = x2 := fun x0 x1 x2 x3 => ((e23 x0 x1 x3 x2) : (op (d1 (op x0 (op (op x1 x0) x2)) x0 x3) x0) = x2)
  have e174 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d3 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (d3 x2 x0)))) (e28 x0 x0 x1 x0).symm) : (op x0 (op x1 (d3 x2 x0))) = (op x0 (op (op (d1 (op x0 (op (op x0 x0) x1)) x0 x0) x0) (d3 x2 x0)))).trans ((e26 x0 (d1 (op x0 (op (op x0 x0) x1)) x0 x0) x2) : (op x0 (op (op (d1 (op x0 (op (op x0 x0) x1)) x0 x0) x0) (d3 x2 x0))) = x2))
  have e208 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e28 (d3 x2 x0) x0 x1 x0).symm) : (op x0 x1) = (op x0 (op (d1 (op (d3 x2 x0) (op (op x0 (d3 x2 x0)) x1)) (d3 x2 x0) x0) (d3 x2 x0)))).trans ((e174 x0 (d1 (op (d3 x2 x0) (op (op x0 (d3 x2 x0)) x1)) (d3 x2 x0) x0) x2) : (op x0 (op (d1 (op (d3 x2 x0) (op (op x0 (d3 x2 x0)) x1)) (d3 x2 x0) x0) (d3 x2 x0))) = x2))
  intro ua ub
  exact (e208 ua ua ua).symm.trans (e208 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 x1) (op (op (op x0 x1) (op (op x0 x3) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
