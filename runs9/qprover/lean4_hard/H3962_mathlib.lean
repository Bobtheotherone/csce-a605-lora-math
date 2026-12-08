import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x1)) (op x2 x3)) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x1)) (op x2 x3)) (op x1 (op x1 x0))) x1) := e0
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 x0)) (op x1 x2)) (op x0 (op x0 x3))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x0 x0)) (op x1 x2)) (op x0 (op x0 x3))) x0) = x3)
  obtain ⟨d1, e18⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e19 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e18 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e39 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0) (op x1 x2)) (op x0 (op x0 x3))) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) (op x0 (op x0 x3))) x0)) (e19 x0).symm) : (op (op (op (d1 x0) (op x1 x2)) (op x0 (op x0 x3))) x0) = (op (op (op (op x0 (op x0 x0)) (op x1 x2)) (op x0 (op x0 x3))) x0)).trans ((e8 x0 x1 x2 x3) : (op (op (op (op x0 (op x0 x0)) (op x1 x2)) (op x0 (op x0 x3))) x0) = x3))
  obtain ⟨d2, e41⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x1) (op x0 x0)) (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op (op (d1 x1) (op x0 x0)) (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e41 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x1) (op x0 x0)) (op x1 (op x1 x0))) x1)).trans ((e39 x1 x0 x0 x0) : (op (op (op (d1 x1) (op x0 x0)) (op x1 (op x1 x0))) x1) = x0))
  have e46 : ∀ (x0 x1 x2 x4 : M), (op x0 (op x0 (op (op (op (d1 x0) (op x1 x2)) x4) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op (d1 x0) (op x1 x2)) h) x0)) (fun (h : M) => ⟨(op x0 (op x0 h)), (e39 x0 x1 x2 h)⟩) (op x0 (op x0 (op (op (op (d1 x0) (op x1 x2)) x4) x0))) x4 (e39 x0 x1 x2 (op (op (op (d1 x0) (op x1 x2)) x4) x0))
  have e47 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (d1 x0) (op x1 x2)) x3) x0))) = x3 := fun x0 x1 x2 x3 => ((e46 x0 x1 x2 x3) : (op x0 (op x0 (op (op (op (d1 x0) (op x1 x2)) x3) x0))) = x3)
  have e129 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x1 x2))) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 (op x1 x2))) x1)) (e47 (d1 x1) x0 x0 x0).symm) : (op (op x0 (op x1 (op x1 x2))) x1) = (op (op (op (d1 x1) (op (d1 x1) (op (op (op (d1 (d1 x1)) (op x0 x0)) x0) (d1 x1)))) (op x1 (op x1 x2))) x1)).trans ((e39 x1 (d1 x1) (op (op (op (d1 (d1 x1)) (op x0 x0)) x0) (d1 x1)) x2) : (op (op (op (d1 x1) (op (d1 x1) (op (op (op (d1 (d1 x1)) (op x0 x0)) x0) (d1 x1)))) (op x1 (op x1 x2))) x1) = x2))
  have e153 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e43 x0 (op x1 (op x1 x2))).symm) : (op x0 x1) = (op (op (d2 x0 (op x1 (op x1 x2))) (op x1 (op x1 x2))) x1)).trans ((e129 (d2 x0 (op x1 (op x1 x2))) x1 x2) : (op (op (d2 x0 (op x1 (op x1 x2))) (op x1 (op x1 x2))) x1) = x2))
  intro ua ub
  exact (e153 ua ua ua).symm.trans (e153 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x1)) (op x2 x3)) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
