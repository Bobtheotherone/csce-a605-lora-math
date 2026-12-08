import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x0)) x1) x0) (op (op x1 x1) x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x0)) x1) x0) (op (op x1 x1) x2)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) x1) (op (op x0 x0) x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 (op x0 x1)) x0) x1) (op (op x0 x0) x2)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 x0)) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) x1) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 x1)) x0) x1) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op (op x0 (op x0 x1)) x0) x1) = (d1 x1 x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op (op x1 x1) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 x1) x2))) (e9 x1 x0).symm) : (op (d1 x0 x1) (op (op x1 x1) x2)) = (op (op (op (op x1 (op x1 x0)) x1) x0) (op (op x1 x1) x2))).trans ((e4 x1 x0 x2) : (op (op (op (op x1 (op x1 x0)) x1) x0) (op (op x1 x1) x2)) = x0))
  have e16 : ∀ (x1 x2 x3 : M), (d1 (op x3 (op (op x1 x1) x2)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op (op x1 x1) x2))) (fun (h : M) => ⟨(d1 h x1), (e15 h x1 x2)⟩) (d1 (op x3 (op (op x1 x1) x2)) x1) x3 (e15 (op x3 (op (op x1 x1) x2)) x1 x2)
  have e17 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op (op x1 x1) x2)) x1) = x0 := fun x0 x1 x2 => ((e16 x1 x2 x0) : (d1 (op x0 (op (op x1 x1) x2)) x1) = x0)
  have e20 : ∀ (x1 x2 x3 : M), (op (d1 x3 x1) (op (op x1 x1) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h (op (op x1 x1) x2)), (e17 h x1 x2)⟩) (op (d1 x3 x1) (op (op x1 x1) x2)) x3 (e17 (d1 x3 x1) x1 x2)
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op x0 (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e21 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (op (op x1 x1) x0)) x1)).trans ((e17 x0 x1 x0) : (d1 (op x0 (op (op x1 x1) x0)) x1) = x0))
  have e24 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e21 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (d1 x0 x1) (op (op x1 x1) (d1 x0 x1)))).trans ((e20 x1 (d1 x0 x1) x0) : (op (d1 x0 x1) (op (op x1 x1) (d1 x0 x1))) = x0))
  have e29 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x1) x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 x1) x2))) (e23 x0 x1).symm) : (op x0 (op (op x1 x1) x2)) = (op (d1 (d2 x0 x1) x1) (op (op x1 x1) x2))).trans ((e15 (d2 x0 x1) x1 x2) : (op (d1 (d2 x0 x1) x1) (op (op x1 x1) x2)) = (d2 x0 x1)))
  have e36 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x0) x1) x2) = (d2 (op (op x2 (d2 x2 x0)) x2) x0) := fun x0 x1 x2 => ((((e9 x2 (op (op x0 x0) x1)).symm : (d1 (op (op x0 x0) x1) x2) = (op (op (op x2 (op x2 (op (op x0 x0) x1))) x2) (op (op x0 x0) x1))).trans ((e29 (op (op x2 (op x2 (op (op x0 x0) x1))) x2) x0 x1) : (op (op (op x2 (op x2 (op (op x0 x0) x1))) x2) (op (op x0 x0) x1)) = (d2 (op (op x2 (op x2 (op (op x0 x0) x1))) x2) x0))).trans ((congrArg (fun (h : M) => (d2 (op (op x2 h) x2) x0)) (e29 x2 x0 x1)) : (d2 (op (op x2 (op x2 (op (op x0 x0) x1))) x2) x0) = (d2 (op (op x2 (d2 x2 x0)) x2) x0)))
  have e38 : ∀ (x0 x1 : M), (op (op (d2 (op x0 x0) x0) (op x0 x0)) x1) = (d1 x1 (op x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x0 x0)) x1)) (e29 (op x0 x0) x0 x1).symm) : (op (op (d2 (op x0 x0) x0) (op x0 x0)) x1) = (op (op (op (op x0 x0) (op (op x0 x0) x1)) (op x0 x0)) x1)).trans ((e9 (op x0 x0) x1) : (op (op (op (op x0 x0) (op (op x0 x0) x1)) (op x0 x0)) x1) = (d1 x1 (op x0 x0))))
  have e39 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x1) x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e29 (op x1 x1) x2 x0).symm) : (op x0 (d2 (op x1 x1) x2)) = (op x0 (op (op x1 x1) (op (op x2 x2) x0)))).trans ((e29 x0 x1 (op (op x2 x2) x0)) : (op x0 (op (op x1 x1) (op (op x2 x2) x0))) = (d2 x0 x1)))
  have e48 : ∀ (x0 x1 x2 : M), (d1 (d2 (op x0 x0) x1) x2) = (d2 (op (op x2 (d2 x2 x0)) x2) x0) := fun x0 x1 x2 => ((((e9 x2 (d2 (op x0 x0) x1)).symm : (d1 (d2 (op x0 x0) x1) x2) = (op (op (op x2 (op x2 (d2 (op x0 x0) x1))) x2) (d2 (op x0 x0) x1))).trans ((e39 (op (op x2 (op x2 (d2 (op x0 x0) x1))) x2) x0 x1) : (op (op (op x2 (op x2 (d2 (op x0 x0) x1))) x2) (d2 (op x0 x0) x1)) = (d2 (op (op x2 (op x2 (d2 (op x0 x0) x1))) x2) x0))).trans ((congrArg (fun (h : M) => (d2 (op (op x2 h) x2) x0)) (e39 x2 x0 x1)) : (d2 (op (op x2 (op x2 (d2 (op x0 x0) x1))) x2) x0) = (d2 (op (op x2 (d2 x2 x0)) x2) x0)))
  have e76 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 x0) x1) x2) = (d1 (d2 (op x0 x0) x3) x2) := fun x0 x1 x2 x3 => (((e36 x0 x1 x2) : (d1 (op (op x0 x0) x1) x2) = (d2 (op (op x2 (d2 x2 x0)) x2) x0)).trans ((e48 x0 x3 x2).symm : (d2 (op (op x2 (d2 x2 x0)) x2) x0) = (d1 (d2 (op x0 x0) x3) x2)))
  have e80 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x0) x1) x2) = (op x0 x0) := fun x0 x1 x2 => (((e76 x0 x1 x2 x2) : (d1 (op (op x0 x0) x1) x2) = (d1 (d2 (op x0 x0) x2) x2)).trans ((e23 (op x0 x0) x2) : (d1 (d2 (op x0 x0) x2) x2) = (op x0 x0)))
  have e81 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x1) = (d2 (op x0 x0) x2) := fun x0 x1 x2 => ((((e24 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d2 (d1 (op (op x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e76 x0 x1 x0 x2)) : (d2 (d1 (op (op x0 x0) x1) x0) x0) = (d2 (d1 (d2 (op x0 x0) x2) x0) x0))).trans ((e24 (d2 (op x0 x0) x2) x0) : (d2 (d1 (d2 (op x0 x0) x2) x0) x0) = (d2 (op x0 x0) x2)))
  have e100 : ∀ (x0 x1 : M), (d2 (op (op x0 (d2 x0 x1)) x0) x1) = (op x1 x1) := fun x0 x1 => ((((e48 x1 x0 x0).symm : (d2 (op (op x0 (d2 x0 x1)) x0) x1) = (d1 (d2 (op x1 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e81 x1 x0 x0).symm) : (d1 (d2 (op x1 x1) x0) x0) = (d1 (op (op x1 x1) x0) x0))).trans ((e80 x1 x0 x0) : (d1 (op (op x1 x1) x0) x0) = (op x1 x1)))
  have e113 : ∀ (x0 x1 : M), (d1 (op x0 x0) x0) = (op (op x1 (d2 x1 x0)) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e100 x1 x0).symm) : (d1 (op x0 x0) x0) = (d1 (d2 (op (op x1 (d2 x1 x0)) x1) x0) x0)).trans ((e23 (op (op x1 (d2 x1 x0)) x1) x0) : (d1 (d2 (op (op x1 (d2 x1 x0)) x1) x0) x0) = (op (op x1 (d2 x1 x0)) x1)))
  have e130 : ∀ (x0 x1 : M), (op (op x0 (d2 x0 (op x1 x1))) x0) = (op x1 x1) := fun x0 x1 => (((e113 (op x1 x1) x0).symm : (op (op x0 (d2 x0 (op x1 x1))) x0) = (d1 (op (op x1 x1) (op x1 x1)) (op x1 x1))).trans ((e80 x1 (op x1 x1) (op x1 x1)) : (d1 (op (op x1 x1) (op x1 x1)) (op x1 x1)) = (op x1 x1)))
  have e138 : ∀ (x0 x1 : M), (op x0 x0) = (op (d2 (op x1 x1) x1) (op x1 x1)) := fun x0 x1 => (((e130 (op x1 x1) x0).symm : (op x0 x0) = (op (op (op x1 x1) (d2 (op x1 x1) (op x0 x0))) (op x1 x1))).trans ((congrArg (fun (h : M) => (op h (op x1 x1))) (e39 (op x1 x1) x1 (op x0 x0))) : (op (op (op x1 x1) (d2 (op x1 x1) (op x0 x0))) (op x1 x1)) = (op (d2 (op x1 x1) x1) (op x1 x1))))
  have e152 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1) = (op x0 (d1 x2 (op x3 x3))) := fun x0 x1 x2 x3 => ((((e29 x0 x1 x2).symm : (d2 x0 x1) = (op x0 (op (op x1 x1) x2))).trans ((congrArg (fun (h : M) => (op x0 (op h x2))) (e138 x1 x3)) : (op x0 (op (op x1 x1) x2)) = (op x0 (op (op (d2 (op x3 x3) x3) (op x3 x3)) x2)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e38 x3 x2)) : (op x0 (op (op (d2 (op x3 x3) x3) (op x3 x3)) x2)) = (op x0 (d1 x2 (op x3 x3)))))
  have e177 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e23 x1 (op x0 x0)).symm) : (op x0 x1) = (op x0 (d1 (d2 x1 (op x0 x0)) (op x0 x0)))).trans ((e152 x0 x2 (d2 x1 (op x0 x0)) x0).symm : (op x0 (d1 (d2 x1 (op x0 x0)) (op x0 x0))) = (d2 x0 x2)))
  have e217 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e177 x0 x1 x2)) : (d1 (op x0 x1) x2) = (d1 (d2 x0 x2) x2)).trans ((e23 x0 x2) : (d1 (d2 x0 x2) x2) = x0))
  have e255 : ∀ (x0 x1 : M), (d2 (op x0 x0) x0) = x1 := fun x0 x1 => ((((e217 (d2 (op x0 x0) x0) (op x0 x0) x0).symm : (d2 (op x0 x0) x0) = (d1 (op (d2 (op x0 x0) x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e138 x1 x0).symm) : (d1 (op (d2 (op x0 x0) x0) (op x0 x0)) x0) = (d1 (op x1 x1) x0))).trans ((e217 x1 x1 x0) : (d1 (op x1 x1) x0) = x1))
  intro ua ub
  exact (e255 ua ua).symm.trans (e255 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x0)) x1) x0) (op (op x1 x1) x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
