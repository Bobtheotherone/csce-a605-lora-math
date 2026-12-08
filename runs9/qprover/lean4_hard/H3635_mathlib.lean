import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x2 x1) x3)) x1) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x2 x1) x3)) x1) x0) (op x1 x3)) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x1 x0) x2)) x0) x3) (op x0 x2)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op (op x1 x0) x2)) x0) x3) (op x0 x2)) x0) = x3)
  have e3 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 (op (op x1 x0) x2)) x0) (op x4 x0)) (op x0 x2)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op (op x1 x0) x2)) x0) h) (op x0 x2)), (e2 x0 x1 x2 h)⟩) (op (op (op (op x0 (op (op x1 x0) x2)) x0) (op x4 x0)) (op x0 x2)) x4 (e2 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op (op x0 x1) x0)) x1) x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op (op x1 (op (op x0 x1) x0)) x1) x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 (op (op x0 x1) x0)) x1) x0) (op x1 x0)) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op (op (op x1 (op (op x0 x1) x0)) x1) x0) (op x1 x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op (op (op x0 x1) x1) (op x0 x1))) x1) (op x0 x1)) (op x1 (op x0 x1)))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op x1 (op (op (op x0 x1) x1) (op x0 x1))) x1) (op x0 x1)) (op x1 (op x0 x1))) = x0))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x0) x2)) x0) (op x3 x0)) (op x0 x2)) = x3 := fun x0 x1 x2 x3 => ((e3 x0 x1 x2 x3) : (op (op (op (op x0 (op (op x1 x0) x2)) x0) (op x3 x0)) (op x0 x2)) = x3)
  obtain ⟨d3, e29⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op x0 (op x1 x2)) x1) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 x2)) x1), fun x0 x1 x2 => rfl⟩
  have e30 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e29 x0 x1 x2).symm : (op (op x0 (op x1 x2)) x1) = (d3 x0 x1 x2))
  have e42 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 (op x1 x2)) x1 x2) = (op x0 x1) := fun x0 x1 x2 => (((e30 (d1 x0 (op x1 x2)) x1 x2).symm : (d3 (d1 x0 (op x1 x2)) x1 x2) = (op (op (d1 x0 (op x1 x2)) (op x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e6 x0 (op x1 x2))) : (op (op (d1 x0 (op x1 x2)) (op x1 x2)) x1) = (op x0 x1)))
  have e219 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op (op x0 (op (op x1 x0) x2)) x0) x4) (op x0 x2)) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 (op (op x1 x0) x2)) x0) h) (op x0 x2))) (fun (h : M) => ⟨(op h x0), (e8 x0 x1 x2 h)⟩) (op (op (op (op (op x0 (op (op x1 x0) x2)) x0) x4) (op x0 x2)) x0) x4 (e8 x0 x1 x2 (op (op (op (op x0 (op (op x1 x0) x2)) x0) x4) (op x0 x2)))
  have e220 : ∀ (x0 x1 x2 x3 : M), (d3 (op (op (op x0 (op (op x1 x0) x2)) x0) x3) x0 x2) = x3 := fun x0 x1 x2 x3 => (((e30 (op (op (op x0 (op (op x1 x0) x2)) x0) x3) x0 x2).symm : (d3 (op (op (op x0 (op (op x1 x0) x2)) x0) x3) x0 x2) = (op (op (op (op (op x0 (op (op x1 x0) x2)) x0) x3) (op x0 x2)) x0)).trans ((e219 x0 x1 x2 x3) : (op (op (op (op (op x0 (op (op x1 x0) x2)) x0) x3) (op x0 x2)) x0) = x3))
  have e260 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op (op x1 x0) x2)) x0) (d3 x4 x0 x2)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (d3 h x0 x2)) (fun (h : M) => ⟨(op (op (op x0 (op (op x1 x0) x2)) x0) h), (e220 x0 x1 x2 h)⟩) (op (op (op x0 (op (op x1 x0) x2)) x0) (d3 x4 x0 x2)) x4 (e220 x0 x1 x2 (d3 x4 x0 x2))
  obtain ⟨d5, e261⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (op (op (op x1 (op (op x0 x1) x2)) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 (op (op x0 x1) x2)) x1) x0), fun x0 x1 x2 => rfl⟩
  have e264 : ∀ (x0 x1 x2 : M), (d5 (d3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e261 (d3 x0 x1 x2) x1 x2) : (d5 (d3 x0 x1 x2) x1 x2) = (op (op (op x1 (op (op (d3 x0 x1 x2) x1) x2)) x1) (d3 x0 x1 x2))).trans ((e260 x1 (d3 x0 x1 x2) x2 x0) : (op (op (op x1 (op (op (d3 x0 x1 x2) x1) x2)) x1) (d3 x0 x1 x2)) = x0))
  have e266 : ∀ (x0 x1 x2 x3 : M), (d3 (op (op (op x0 (op x1 x2)) x0) x3) x0 x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d3 (op (op (op x0 (op h x2)) x0) x3) x0 x2)) (e6 x1 x0).symm) : (d3 (op (op (op x0 (op x1 x2)) x0) x3) x0 x2) = (d3 (op (op (op x0 (op (op (d1 x1 x0) x0) x2)) x0) x3) x0 x2)).trans ((e220 x0 (d1 x1 x0) x2 x3) : (d3 (op (op (op x0 (op (op (d1 x1 x0) x0) x2)) x0) x3) x0 x2) = x3))
  have e287 : ∀ (x0 x1 x2 : M), (d5 (op x0 x1) x1 x2) = (d1 x0 (op x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x1 x2)) (e42 x0 x1 x2).symm) : (d5 (op x0 x1) x1 x2) = (d5 (d3 (d1 x0 (op x1 x2)) x1 x2) x1 x2)).trans ((e264 (d1 x0 (op x1 x2)) x1 x2) : (d5 (d3 (d1 x0 (op x1 x2)) x1 x2) x1 x2) = (d1 x0 (op x1 x2))))
  have e378 : ∀ (x0 x1 x2 : M), (d3 (op (d3 x0 x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op h x2) x0 x1)) (e30 x0 x0 x1).symm) : (d3 (op (d3 x0 x0 x1) x2) x0 x1) = (d3 (op (op (op x0 (op x0 x1)) x0) x2) x0 x1)).trans ((e266 x0 x0 x1 x2) : (d3 (op (op (op x0 (op x0 x1)) x0) x2) x0 x1) = x2))
  have e400 : ∀ (x0 x1 x3 : M), (op (d3 x0 x0 x1) (d3 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d3 h x0 x1)) (fun (h : M) => ⟨(op (d3 x0 x0 x1) h), (e378 x0 x1 h)⟩) (op (d3 x0 x0 x1) (d3 x3 x0 x1)) x3 (e378 x0 x1 (d3 x3 x0 x1))
  have e401 : ∀ (x0 x1 x2 : M), (op (d3 x0 x0 x1) (d3 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e400 x0 x1 x2) : (op (d3 x0 x0 x1) (d3 x2 x0 x1)) = x2)
  have e410 : ∀ (x0 x1 x2 : M), (d3 x0 x0 x1) = (d1 x2 (d3 x2 x0 x1)) := fun x0 x1 x2 => (((e7 (d3 x0 x0 x1) (d3 x2 x0 x1)).symm : (d3 x0 x0 x1) = (d1 (op (d3 x0 x0 x1) (d3 x2 x0 x1)) (d3 x2 x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (d3 x2 x0 x1))) (e401 x0 x1 x2)) : (d1 (op (d3 x0 x0 x1) (d3 x2 x0 x1)) (d3 x2 x0 x1)) = (d1 x2 (d3 x2 x0 x1))))
  have e461 : ∀ (x0 x1 x2 : M), (d5 (d1 x0 (d3 x0 x1 x2)) x1 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x1 x2)) (e410 x1 x2 x0).symm) : (d5 (d1 x0 (d3 x0 x1 x2)) x1 x2) = (d5 (d3 x1 x1 x2) x1 x2)).trans ((e264 x1 x1 x2) : (d5 (d3 x1 x1 x2) x1 x2) = x1))
  have e490 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x2)) (op x0 x2)) = x0 := fun x0 x1 x2 => (((((e287 (op x0 (op x1 x2)) x0 x2).symm : (d1 (op x0 (op x1 x2)) (op x0 x2)) = (d5 (op (op x0 (op x1 x2)) x0) x0 x2)).trans ((congrArg (fun (h : M) => (d5 h x0 x2)) (e7 (op (op x0 (op x1 x2)) x0) x0).symm) : (d5 (op (op x0 (op x1 x2)) x0) x0 x2) = (d5 (d1 (op (op (op x0 (op x1 x2)) x0) x0) x0) x0 x2))).trans ((congrArg (fun (h : M) => (d5 (d1 (op (op (op x0 (op x1 x2)) x0) x0) h) x0 x2)) (e266 x0 x1 x2 x0).symm) : (d5 (d1 (op (op (op x0 (op x1 x2)) x0) x0) x0) x0 x2) = (d5 (d1 (op (op (op x0 (op x1 x2)) x0) x0) (d3 (op (op (op x0 (op x1 x2)) x0) x0) x0 x2)) x0 x2))).trans ((e461 (op (op (op x0 (op x1 x2)) x0) x0) x0 x2) : (d5 (d1 (op (op (op x0 (op x1 x2)) x0) x0) (d3 (op (op (op x0 (op x1 x2)) x0) x0) x0 x2)) x0 x2) = x0))
  have e498 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) (op x0 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) (op x0 x2))) (e6 x1 x2).symm) : (d1 (op x0 x1) (op x0 x2)) = (d1 (op x0 (op (d1 x1 x2) x2)) (op x0 x2))).trans ((e490 x0 (d1 x1 x2) x2) : (d1 (op x0 (op (d1 x1 x2) x2)) (op x0 x2)) = x0))
  have e538 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 (op x0 x2)) := fun x0 x1 x2 => (((e6 (op x0 x1) (op x0 x2)).symm : (op x0 x1) = (op (d1 (op x0 x1) (op x0 x2)) (op x0 x2))).trans ((congrArg (fun (h : M) => (op h (op x0 x2))) (e498 x0 x1 x2)) : (op (d1 (op x0 x1) (op x0 x2)) (op x0 x2)) = (op x0 (op x0 x2))))
  have e591 : ∀ (x0 x1 x2 x3 x4 : M), (op (op (op (op x0 (op (op x1 x0) x2)) x0) (op (op (op x0 (op (op x1 x0) x2)) x0) x3)) (op x0 x2)) = x4 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op h (op x0 x2))) (e538 (op (op x0 (op (op x1 x0) x2)) x0) (op x4 x0) x3).symm) : (op (op (op (op x0 (op (op x1 x0) x2)) x0) (op (op (op x0 (op (op x1 x0) x2)) x0) x3)) (op x0 x2)) = (op (op (op (op x0 (op (op x1 x0) x2)) x0) (op x4 x0)) (op x0 x2))).trans ((e8 x0 x1 x2 x4) : (op (op (op (op x0 (op (op x1 x0) x2)) x0) (op x4 x0)) (op x0 x2)) = x4))
  intro ua ub
  exact (e591 ua ua ua ua ua).symm.trans (e591 ua ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x2 x1) x3)) x1) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
