import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) (op x0 x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) (op x0 x1)) (op x1 x0)) x1) := e0
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) (op x3 x0)) (op x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x1 x2)) (op x3 x0)) (op x0 x3)) x0) = x3)
  have e27 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 x2)) (op (op x4 x0) x0)) (op x0 (op x4 x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x1 x2)) (op h x0)) (op x0 h)), (e14 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 x2)) (op (op x4 x0) x0)) (op x0 (op x4 x0))) x4 (e14 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 x0)) (op x0 x1)) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 (op x0 x0)) (op x0 x1)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e28 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x0 x0)) (op x0 x1)) (op x1 x0)) x1)).trans ((e14 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 x0)) (op x0 x1)) (op x1 x0)) x1) = x0))
  have e31 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e28 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x1)) (op x1 (op x0 x1)))).trans ((e27 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op x1 (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x1)) (op x1 (op x0 x1))) = x0))
  have e33 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) (op x2 x0)) (op x0 x2)) x0)) (e14 x0 x0 x0 x1).symm) : (op (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0) = (op (op (op (op x0 (op (op (op (op x0 (op x0 x0)) (op x1 x0)) (op x0 x1)) x0)) (op x2 x0)) (op x0 x2)) x0)).trans ((e14 x0 (op (op (op x0 (op x0 x0)) (op x1 x0)) (op x0 x1)) x0 x2) : (op (op (op (op x0 (op (op (op (op x0 (op x0 x0)) (op x1 x0)) (op x0 x1)) x0)) (op x2 x0)) (op x0 x2)) x0) = x2))
  have e62 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) = (d1 x2 x0) := fun x0 x1 x2 => (((e31 (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0).symm : (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) = (d1 (op (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e33 x0 x1 x2)) : (d1 (op (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0) x0) = (d1 x2 x0)))
  have e69 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (d1 (d1 x2 x0) (op x0 x2)) := fun x0 x1 x2 => (((e31 (op (op x0 x1) (op x2 x0)) (op x0 x2)).symm : (op (op x0 x1) (op x2 x0)) = (d1 (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) (op x0 x2))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x2))) (e62 x0 x1 x2)) : (d1 (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) (op x0 x2)) = (d1 (d1 x2 x0) (op x0 x2))))
  have e78 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d1 (d1 x2 x0) (op x0 x2)) (op x2 x0)) := fun x0 x1 x2 => (((e31 (op x0 x1) (op x2 x0)).symm : (op x0 x1) = (d1 (op (op x0 x1) (op x2 x0)) (op x2 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e69 x0 x1 x2)) : (d1 (op (op x0 x1) (op x2 x0)) (op x2 x0)) = (d1 (d1 (d1 x2 x0) (op x0 x2)) (op x2 x0))))
  have e103 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e31 (op x0 x1) (op x0 x0)).symm : (op x0 x1) = (d1 (op (op x0 x1) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e69 x0 x1 x0)) : (d1 (op (op x0 x1) (op x0 x0)) (op x0 x0)) = (d1 (d1 (d1 x0 x0) (op x0 x0)) (op x0 x0)))).trans ((e78 x0 x2 x0).symm : (d1 (d1 (d1 x0 x0) (op x0 x0)) (op x0 x0)) = (op x0 x2)))
  have e112 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e103 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e30 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e114 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x0)) x3) = (d1 x2 x0) := fun x0 x1 x2 x3 => (((e103 (op (op x0 x1) (op x2 x0)) (op x0 x2) x3).symm : (op (op (op x0 x1) (op x2 x0)) x3) = (op (op (op x0 x1) (op x2 x0)) (op x0 x2))).trans ((e62 x0 x1 x2) : (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) = (d1 x2 x0)))
  have e140 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (op x1 x2)) = x3 := fun x0 x1 x2 x3 => (((((e114 (op x1 x2) (op x3 x1) x0 x0).symm : (d1 x0 (op x1 x2)) = (op (op (op (op x1 x2) (op x3 x1)) (op x0 (op x1 x2))) x0)).trans ((congrArg (fun (h : M) => (op (op h (op x0 (op x1 x2))) x0)) (e69 x1 x2 x3)) : (op (op (op (op x1 x2) (op x3 x1)) (op x0 (op x1 x2))) x0) = (op (op (d1 (d1 x3 x1) (op x1 x3)) (op x0 (op x1 x2))) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e112 (d1 x3 x1) (op x1 x3) (op x0 (op x1 x2)))) : (op (op (d1 (d1 x3 x1) (op x1 x3)) (op x0 (op x1 x2))) x0) = (op (d1 x3 x1) x0))).trans ((e112 x3 x1 x0) : (op (d1 x3 x1) x0) = x3))
  intro ua ub
  exact (e140 ua ua ua ua).symm.trans (e140 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x2 x3)) (op x0 x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
