import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x1 x1) x2)) (op (op x0 x1) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x1 x1) x2)) (op (op x0 x1) x0))) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op (op x0 x0) x1)) (op (op x2 x0) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op (op x0 x0) x1)) (op (op x2 x0) x2))) x0) = x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x1 (op (op x1 x1) x0)) (op (op x0 x1) x0))) := ⟨fun x0 x1 => (op x1 (op (op x1 (op (op x1 x1) x0)) (op (op x0 x1) x0))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op x1 (op (op x1 (op (op x1 x1) x0)) (op (op x0 x1) x0))) x1)).trans ((e2 x1 x0 x0) : (op (op x1 (op (op x1 (op (op x1 x1) x0)) (op (op x0 x1) x0))) x1) = x0))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op (op x1 x1) x0)) (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op (op x1 (op (op x1 x1) x0)) (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e10 x1 x0)) : (op (op x0 (d2 x1 x0)) x0) = (op (op x0 (op (op x0 (op (op x0 x0) x1)) (op (op x1 x0) x1))) x0)).trans ((e2 x0 x1 x1) : (op (op x0 (op (op x0 (op (op x0 x0) x1)) (op (op x1 x0) x1))) x0) = x1))
  have e21 : ∀ (x0 x2 : M), (op x0 (d2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d2 h x0)), (e12 x0 h)⟩) (op x0 (d2 (op x2 x0) x0)) x2 (e12 x0 (op x2 x0))
  have e22 : ∀ (x0 x1 : M), (op x0 (d2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e21 x0 x1) : (op x0 (d2 (op x1 x0) x0)) = x1)
  have e33 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) (op (op x2 x0) x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 h) (op (op x2 x0) x2))) x0)) (e22 (op x0 x0) x1).symm) : (op (op x0 (op (op x0 x1) (op (op x2 x0) x2))) x0) = (op (op x0 (op (op x0 (op (op x0 x0) (d2 (op x1 (op x0 x0)) (op x0 x0)))) (op (op x2 x0) x2))) x0)).trans ((e2 x0 (d2 (op x1 (op x0 x0)) (op x0 x0)) x2) : (op (op x0 (op (op x0 (op (op x0 x0) (d2 (op x1 (op x0 x0)) (op x0 x0)))) (op (op x2 x0) x2))) x0) = x2))
  have e52 : ∀ (x0 x1 x3 : M), (op x0 (op (op x0 x1) (op (op (op x3 x0) x0) (op x3 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op x0 x1) (op (op h x0) h))), (e33 x0 x1 h)⟩) (op x0 (op (op x0 x1) (op (op (op x3 x0) x0) (op x3 x0)))) x3 (e33 x0 x1 (op x3 x0))
  have e53 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op (op (op x2 x0) x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e52 x0 x1 x2) : (op x0 (op (op x0 x1) (op (op (op x2 x0) x0) (op x2 x0)))) = x2)
  have e82 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op (op x2 x0) x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h (op (op x2 x0) x2))) x0)) (e53 x0 x0 x1).symm) : (op (op x0 (op x1 (op (op x2 x0) x2))) x0) = (op (op x0 (op (op x0 (op (op x0 x0) (op (op (op x1 x0) x0) (op x1 x0)))) (op (op x2 x0) x2))) x0)).trans ((e33 x0 (op (op x0 x0) (op (op (op x1 x0) x0) (op x1 x0))) x2) : (op (op x0 (op (op x0 (op (op x0 x0) (op (op (op x1 x0) x0) (op x1 x0)))) (op (op x2 x0) x2))) x0) = x2))
  have e98 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e6 x1 (op (op x2 x0) x2)).symm) : (op (op x0 x1) x0) = (op (op x0 (op (d1 x1 (op (op x2 x0) x2)) (op (op x2 x0) x2))) x0)).trans ((e82 x0 (d1 x1 (op (op x2 x0) x2)) x2) : (op (op x0 (op (d1 x1 (op (op x2 x0) x2)) (op (op x2 x0) x2))) x0) = x2))
  intro ua ub
  exact (e98 ua ua ua).symm.trans (e98 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op (op x1 x1) x2)) (op (op x0 x1) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
