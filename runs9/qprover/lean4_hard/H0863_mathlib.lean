import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 x1) (op x0 x2)) (op x0 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 x1) (op x0 x2)) (op x0 x0))) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x1 x0) (op x1 x2)) (op x1 x1))) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op (op x1 x0) (op x1 x2)) (op x1 x1))) x0) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x0 x1) (op x0 x2)) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op (op x0 x1) (op x0 x2)) (op x0 x0)) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x0 x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e9 x1 x0 x2).symm) : (op (op (op x0 (d1 x1 x0 x2)) x0) x0) = (op (op (op x0 (op (op (op x1 x0) (op x1 x2)) (op x1 x1))) x0) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op (op (op x1 x0) (op x1 x2)) (op x1 x1))) x0) x0) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op (op x0 (d1 (op x3 x0) x0 x2)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x0 x2)) x0), (e16 x0 h x2)⟩) (op (op x0 (d1 (op x3 x0) x0 x2)) x0) x3 (e16 x0 (op x3 x0) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x1 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x1 x0)) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x1 x0)) x1) x1)).trans ((e16 x1 x0 x0) : (op (op (op x1 (d1 x0 x1 x0)) x1) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) x1 (op x0 x1))) x1)).trans ((e17 x1 (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) x1 (op x0 x1))) x1) = x0))
  have e23 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x3 x0) x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e16 x0 h x2)⟩) (op x0 (d1 (op (op x3 x0) x0) x0 x2)) x3 (e16 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e24 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d3 x1 x0))
  have e26 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e24 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op x1 (d1 x0 x1 x0)) x1) x1)).trans ((e16 x1 x0 x0) : (op (op (op x1 (d1 x0 x1 x0)) x1) x1) = x0))
  have e28 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op (op x1 x0) x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (op x0 (d1 (op (op x1 x0) x0) x0 x2)) = x1)
  have e29 : ∀ (x0 x2 x3 : M), (d1 (op (op (op x0 x3) x0) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e16 x0 h x2)⟩) (d1 (op (op (op x0 x3) x0) x0) x0 x2) x3 (e16 x0 (op (op (op x0 x3) x0) x0) x2)
  have e30 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x0) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e29 x0 x2 x1) : (d1 (op (op (op x0 x1) x0) x0) x0 x2) = x1)
  have e77 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op (op x0 x1) x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op (op x0 x1) x1) x1 x2))) (e28 x1 x0 x2).symm) : (d2 x0 (d1 (op (op x0 x1) x1) x1 x2)) = (d2 (op x1 (d1 (op (op x0 x1) x1) x1 x2)) (d1 (op (op x0 x1) x1) x1 x2))).trans ((e21 x1 (d1 (op (op x0 x1) x1) x1 x2)) : (d2 (op x1 (d1 (op (op x0 x1) x1) x1 x2)) (d1 (op (op x0 x1) x1) x1 x2)) = x1))
  have e90 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e30 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op (op (op x1 (d1 x0 x1 x0)) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op (op h x1) x1) x1 x2)) (e25 x1 x0)) : (d1 (op (op (op x1 (d1 x0 x1 x0)) x1) x1) x1 x2) = (d1 (op (op (d3 x0 x1) x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e26 x0 x1)) : (d1 (op (op (d3 x0 x1) x1) x1) x1 x2) = (d1 x0 x1 x2)))
  obtain ⟨d4, e137⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op (op x1 x0) x0) x0 x0) := ⟨fun x0 x1 => (d1 (op (op x1 x0) x0) x0 x0), fun x0 x1 => rfl⟩
  have e139 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e137 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op (op x0 x1) x1) x1 x1))).trans ((e77 x0 x1 x1) : (d2 x0 (d1 (op (op x0 x1) x1) x1 x1)) = x1))
  have e145 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e139 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (d2 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e20 x1 (d4 x0 x1)) : (op (d2 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e162 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x0 x0)) = (d1 x0 x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op x0 x0))) (e145 x0 x2).symm) : (op (op (op x0 x1) x2) (op x0 x0)) = (op (op (op x0 x1) (op x0 (d4 x0 x2))) (op x0 x0))).trans ((e9 x0 x1 (d4 x0 x2)) : (op (op (op x0 x1) (op x0 (d4 x0 x2))) (op x0 x0)) = (d1 x0 x1 (d4 x0 x2)))).trans ((e90 x0 x1 (d4 x0 x2)).symm : (d1 x0 x1 (d4 x0 x2)) = (d1 x0 x1 x0)))
  have e299 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (op x2 (op x0 x0)) := fun x0 x1 x2 => (((e162 x0 x1 (d4 (op x0 x1) x2)).symm : (d1 x0 x1 x0) = (op (op (op x0 x1) (d4 (op x0 x1) x2)) (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e145 (op x0 x1) x2)) : (op (op (op x0 x1) (d4 (op x0 x1) x2)) (op x0 x0)) = (op x2 (op x0 x0))))
  have e309 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = x2 := fun x0 x1 x2 => (((e299 x0 x1 (d2 x2 (op x0 x0))) : (d1 x0 x1 x0) = (op (d2 x2 (op x0 x0)) (op x0 x0))).trans ((e20 x2 (op x0 x0)) : (op (d2 x2 (op x0 x0)) (op x0 x0)) = x2))
  intro ua ub
  exact (e309 ua ua ua).symm.trans (e309 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 x1) (op x0 x2)) (op x0 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
