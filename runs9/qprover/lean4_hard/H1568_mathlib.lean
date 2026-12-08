import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op x2 x1))) := e0
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = x1)
  have e36 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x0 x3) x0)) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 (op h x0)) (op x2 x0)), (e8 x0 h x2)⟩) (op (op x0 (op (op x0 x3) x0)) (op x2 x0)) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e37⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 x1)) (op x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) (op x0 x1)), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (op x1 x0)) = (d1 x1 x0) := fun x0 x1 => ((e37 x1 x0).symm : (op (op x0 (op x1 x0)) (op x1 x0)) = (d1 x1 x0))
  have e40 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e37 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 (op (op x0 x1) x0)) (op (op x0 x1) x0))).trans ((e36 x0 (op x0 x1) x1) : (op (op x0 (op (op x0 x1) x0)) (op (op x0 x1) x0)) = x1))
  have e42 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 (op x3 (op x2 x0))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x2 x0)))) (fun (h : M) => ⟨(op x0 (op h x0)), (e8 x0 h x2)⟩) (op x0 (op (op x0 (op x3 (op x2 x0))) x0)) x3 (e8 x0 (op x0 (op x3 (op x2 x0))) x2)
  have e43 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 (op x2 x0))) x0)) = x1 := fun x0 x1 x2 => ((e42 x0 x2 x1) : (op x0 (op (op x0 (op x1 (op x2 x0))) x0)) = x1)
  have e128 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x0 h) x0))) (e43 x0 x1 x0).symm) : (op x0 (op (op x0 x1) x0)) = (op x0 (op (op x0 (op x0 (op (op x0 (op x1 (op x0 x0))) x0))) x0))).trans ((e43 x0 x0 (op x0 (op x1 (op x0 x0)))) : (op x0 (op (op x0 (op x0 (op (op x0 (op x1 (op x0 x0))) x0))) x0)) = x0))
  have e165 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e128 x0 x1).symm : x0 = (op x0 (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (op h (op (op x0 x1) x0))) (e128 x0 x1).symm) : (op x0 (op (op x0 x1) x0)) = (op (op x0 (op (op x0 x1) x0)) (op (op x0 x1) x0)))).trans ((e38 x0 (op x0 x1)) : (op (op x0 (op (op x0 x1) x0)) (op (op x0 x1) x0)) = (d1 (op x0 x1) x0))).trans ((e40 x0 x1) : (d1 (op x0 x1) x0) = x1))
  intro ua ub
  exact (e165 ua ua).symm.trans (e165 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
