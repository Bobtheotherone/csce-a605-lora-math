import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 x1) x0)) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 x1) x0)) (op (op x1 x1) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) x1)) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x2 x0) x1)) (op (op x0 x0) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2 x0) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (e9 x1 x2 x0).symm) : (op x0 (op (d1 x1 x2 x0) (op (op x0 x0) x0))) = (op x0 (op (op x1 (op (op x2 x0) x1)) (op (op x0 x0) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op (op x1 (op (op x2 x0) x1)) (op (op x0 x0) x0))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x2 x0) (op (op x0 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2 x0) (op (op x0 x0) x0)), (e16 x0 h x2)⟩) (op (d1 (op x0 x3) x2 x0) (op (op x0 x0) x0)) x3 (e16 x0 (op x0 x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) (op (op x1 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1) x0) (op (op x0 x0) x0))).trans ((e17 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1) x0) (op (op x0 x0) x0)) = x1))
  have e23 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op (op x0 x0) x0))) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (fun (h : M) => ⟨(d1 h x2 x0), (e16 x0 h x2)⟩) (d1 (op x0 (op x3 (op (op x0 x0) x0))) x2 x0) x3 (e16 x0 (op x0 (op x3 (op (op x0 x0) x0))) x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op (op x0 x0) x0))) x2 x0) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (d1 (op x0 (op x1 (op (op x0 x0) x0))) x2 x0) = x1)
  have e31 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) x0) = (op (op x1 x2) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (op x0 (op (op x1 x2) x0)) x0)).trans ((e21 x0 (op (op x1 x2) x0)) : (d2 (op x0 (op (op x1 x2) x0)) x0) = (op (op x1 x2) x0)))
  have e43 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op (d1 x0 x3 x2) (op (op x2 x2) x2))) x1 x2)).trans ((e24 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op (d1 x0 x3 x2) (op (op x2 x2) x2))) x1 x2) = (d1 x0 x3 x2)))
  have e94 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => ((((e31 x2 x0 x1).symm : (op (op x0 x1) x2) = (d2 (d1 x2 x0 x1) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e43 x2 x3 x1 x0).symm) : (d2 (d1 x2 x0 x1) x2) = (d2 (d1 x2 x3 x1) x2))).trans ((e31 x2 x3 x1) : (d2 (d1 x2 x3 x1) x2) = (op (op x3 x1) x2)))
  have e118 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e24 x0 (op x0 x1) x0).symm : (op x0 x1) = (d1 (op x0 (op (op x0 x1) (op (op x0 x0) x0))) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x0 x0)) (e94 x2 x1 (op (op x0 x0) x0) x0).symm) : (d1 (op x0 (op (op x0 x1) (op (op x0 x0) x0))) x0 x0) = (d1 (op x0 (op (op x2 x1) (op (op x0 x0) x0))) x0 x0))).trans ((e24 x0 (op x2 x1) x0) : (d1 (op x0 (op (op x2 x1) (op (op x0 x0) x0))) x0 x0) = (op x2 x1)))
  have e133 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x0 x0) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e118 (d1 x2 x0 x0) (op (op x0 x0) x0) x1).symm) : (op x0 (op x1 (op (op x0 x0) x0))) = (op x0 (op (d1 x2 x0 x0) (op (op x0 x0) x0)))).trans ((e16 x0 x2 x0) : (op x0 (op (d1 x2 x0 x0) (op (op x0 x0) x0))) = x2))
  intro ua ub
  exact (e133 ua ua ua).symm.trans (e133 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 x1) x0)) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
