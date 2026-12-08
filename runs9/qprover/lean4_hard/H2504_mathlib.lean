import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x2 (op (op x3 x3) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x2 (op (op x3 x3) x0)) x1))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op (op x3 x3) x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op (op x3 x3) x1)) x0))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 x4) (op x0 (op x0 x4))) (op (op x2 (op (op x3 x3) (op x0 x4))) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x0 h)) (op (op x2 (op (op x3 x3) h)) x0)), (e2 x0 h x2 x3)⟩) (op (op (op x0 x4) (op x0 (op x0 x4))) (op (op x2 (op (op x3 x3) (op x0 x4))) x0)) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x0)) (op (op x0 (op (op x0 x0) x0)) x1)) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) (op (op x0 (op (op x0 x0) x0)) x1)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op x0 x1)) (op (op x1 (op (op x1 x1) x1)) x0)))).trans ((e2 x0 x1 x1 x1) : (op x0 (op (op x1 (op x0 x1)) (op (op x1 (op (op x1 x1) x1)) x0))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x0))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x0)) = x1))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x2 (op (op x3 x3) (op x0 x1))) x0)) = x1 := fun x0 x1 x2 x3 => ((e3 x0 x2 x3 x1) : (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x2 (op (op x3 x3) (op x0 x1))) x0)) = x1)
  have e21 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (e8 x1 x2 (op (op x0 x0) (op x1 x2)) x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (op (op x1 x2) (op x1 (op x1 x2))) (op (op (op (op x0 x0) (op x1 x2)) (op (op x0 x0) (op x1 x2))) x1)) x0)))).trans ((e2 x0 x1 (op (op x1 x2) (op x1 (op x1 x2))) (op (op x0 x0) (op x1 x2))) : (op x0 (op (op x1 (op x0 x1)) (op (op (op (op x1 x2) (op x1 (op x1 x2))) (op (op (op (op x0 x0) (op x1 x2)) (op (op x0 x0) (op x1 x2))) x1)) x0))) = x1))
  have e31 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 x1)) = (d1 x0 x1) := fun x0 x1 x2 => (((e7 x1 (op (op x0 (op x1 x0)) (op x2 x1))).symm : (op (op x0 (op x1 x0)) (op x2 x1)) = (d1 (op x1 (op (op x0 (op x1 x0)) (op x2 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e21 x1 x0 x2)) : (d1 (op x1 (op (op x0 (op x1 x0)) (op x2 x1))) x1) = (d1 x0 x1)))
  have e40 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d1 x2 x1) (op x2 (op x1 x2))) := fun x0 x1 x2 => (((e7 (op x2 (op x1 x2)) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x2 (op x1 x2)) (op x0 x1)) (op x2 (op x1 x2)))).trans ((congrArg (fun (h : M) => (d1 h (op x2 (op x1 x2)))) (e31 x2 x1 x0)) : (d1 (op (op x2 (op x1 x2)) (op x0 x1)) (op x2 (op x1 x2))) = (d1 (d1 x2 x1) (op x2 (op x1 x2)))))
  have e45 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 x0 x1) (op x0 (op x1 x0))) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e40 x2 x1 x0).symm) : (d1 (d1 (d1 x0 x1) (op x0 (op x1 x0))) x2) = (d1 (op x2 x1) x2)).trans ((e7 x2 x1) : (d1 (op x2 x1) x2) = x1))
  have e52 : ∀ (x0 x2 x3 : M), (d1 (d1 x0 (d1 x3 x2)) (op x0 (op (d1 x3 x2) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(d1 (d1 x0 h) (op x0 (op h x0))), (e45 x0 h x2)⟩) (d1 (d1 x0 (d1 x3 x2)) (op x0 (op (d1 x3 x2) x0))) x3 (e45 x0 (d1 x3 x2) x2)
  obtain ⟨d2, e53⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 (d1 x0 x0) (op x0 (op x0 x0))) := ⟨fun x0 => (d1 (d1 x0 x0) (op x0 (op x0 x0))), fun x0 => rfl⟩
  have e54 : ∀ (x0 : M), (d1 (d1 x0 x0) (op x0 (op x0 x0))) = (d2 x0) := fun x0 => ((e53 x0).symm : (d1 (d1 x0 x0) (op x0 (op x0 x0))) = (d2 x0))
  have e55 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e53 x0)) : (d1 (d2 x0) x1) = (d1 (d1 (d1 x0 x0) (op x0 (op x0 x0))) x1)).trans ((e45 x0 x0 x1) : (d1 (d1 (d1 x0 x0) (op x0 (op x0 x0))) x1) = x0))
  have e56 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = x0 := fun x0 x1 => (((e53 (d1 x0 x1)) : (d2 (d1 x0 x1)) = (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (op (d1 x0 x1) (op (d1 x0 x1) (d1 x0 x1))))).trans ((e52 (d1 x0 x1) x1 x0) : (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (op (d1 x0 x1) (op (d1 x0 x1) (d1 x0 x1)))) = x0))
  have e69 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e55 x1 x0).symm) : (op x0 x1) = (op x0 (d1 (d2 x1) x0))).trans ((e6 x0 (d2 x1)) : (op x0 (d1 (d2 x1) x0)) = (d2 x1)))
  have e73 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d2 (op x2 x1)) := fun x0 x1 x2 => (((e56 (d1 x0 x1) (op x0 (op x1 x0))).symm : (d1 x0 x1) = (d2 (d1 (d1 x0 x1) (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e40 x2 x1 x0).symm) : (d2 (d1 (d1 x0 x1) (op x0 (op x1 x0)))) = (d2 (op x2 x1))))
  have e75 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e56 x0 x2).symm) : (d1 x0 x1) = (d1 (d2 (d1 x0 x2)) x1)).trans ((e55 (d1 x0 x2) x1) : (d1 (d2 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e81 : ∀ (x0 : M), (d1 x0 x0) = (d2 (d2 x0)) := fun x0 => (((e56 (d1 x0 x0) (op x0 (op x0 x0))).symm : (d1 x0 x0) = (d2 (d1 (d1 x0 x0) (op x0 (op x0 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e54 x0)) : (d2 (d1 (d1 x0 x0) (op x0 (op x0 x0)))) = (d2 (d2 x0))))
  have e82 : ∀ (x0 : M), (d2 (d2 (d2 x0))) = x0 := fun x0 => (((e81 (d2 x0)).symm : (d2 (d2 (d2 x0))) = (d1 (d2 x0) (d2 x0))).trans ((e55 x0 (d2 x0)) : (d1 (d2 x0) (d2 x0)) = x0))
  have e83 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 (d2 x0)) := fun x0 x1 => (((e75 x0 x0 x1).symm : (d1 x0 x1) = (d1 x0 x0)).trans ((e81 x0) : (d1 x0 x0) = (d2 (d2 x0))))
  have e85 : ∀ (x0 x1 : M), (d2 (d2 x0)) = (d2 (d2 x1)) := fun x0 x1 => ((((e83 x0 x1).symm : (d2 (d2 x0)) = (d1 x0 x1)).trans ((e73 x0 x1 x0) : (d1 x0 x1) = (d2 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d2 h)) (e69 x0 x1)) : (d2 (op x0 x1)) = (d2 (d2 x1))))
  have e86 : ∀ (x0 x1 : M), (d2 (d2 x0)) = x1 := fun x0 x1 => (((e85 (d2 x1) x0).symm : (d2 (d2 x0)) = (d2 (d2 (d2 x1)))).trans ((e82 x1) : (d2 (d2 (d2 x1))) = x1))
  intro ua ub
  exact (e86 ua ua).symm.trans (e86 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x2 (op (op x3 x3) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
