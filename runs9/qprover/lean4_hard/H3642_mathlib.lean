import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x0 x1)) (op x0 x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x0 x1)) (op x0 x2)) x0)) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x1 (op x1 x0)) (op x1 x2)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op (op x1 (op x1 x0)) (op x1 x2)) x1)) x0) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 (op x0 x1)) (op x0 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op (op x0 (op x0 x1)) (op x0 x2)) x0) = (d1 x0 x1 x2))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x0 x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e9 x1 x0 x2).symm) : (op (op (op x0 (d1 x1 x0 x2)) x0) x0) = (op (op (op x0 (op (op (op x1 (op x1 x0)) (op x1 x2)) x1)) x0) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op (op (op x1 (op x1 x0)) (op x1 x2)) x1)) x0) x0) = x1))
  have e15 : ∀ (x0 x2 x3 : M), (op (op x0 (d1 (op x3 x0) x0 x2)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x0 x2)) x0), (e14 x0 h x2)⟩) (op (op x0 (d1 (op x3 x0) x0 x2)) x0) x3 (e14 x0 (op x3 x0) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x1 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x1 x0)) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e16 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x1 x0)) x1) x1)).trans ((e14 x1 x0 x0) : (op (op (op x1 (d1 x0 x1 x0)) x1) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e16 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) x1 (op x0 x1))) x1)).trans ((e15 x1 (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) x1 (op x0 x1))) x1) = x0))
  have e21 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x3 x0) x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e14 x0 h x2)⟩) (op x0 (d1 (op (op x3 x0) x0) x0 x2)) x3 (e14 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d3, e22⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e22 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d3 x1 x0))
  have e24 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e22 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op x1 (d1 x0 x1 x0)) x1) x1)).trans ((e14 x1 x0 x0) : (op (op (op x1 (d1 x0 x1 x0)) x1) x1) = x0))
  have e26 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op (op x1 x0) x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e21 x0 x2 x1) : (op x0 (d1 (op (op x1 x0) x0) x0 x2)) = x1)
  have e27 : ∀ (x0 x2 x3 : M), (d1 (op (op (op x0 x3) x0) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e14 x0 h x2)⟩) (d1 (op (op (op x0 x3) x0) x0) x0 x2) x3 (e14 x0 (op (op (op x0 x3) x0) x0) x2)
  have e28 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x0) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e27 x0 x2 x1) : (d1 (op (op (op x0 x1) x0) x0) x0 x2) = x1)
  have e73 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op (op x0 x1) x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op (op x0 x1) x1) x1 x2))) (e26 x1 x0 x2).symm) : (d2 x0 (d1 (op (op x0 x1) x1) x1 x2)) = (d2 (op x1 (d1 (op (op x0 x1) x1) x1 x2)) (d1 (op (op x0 x1) x1) x1 x2))).trans ((e19 x1 (d1 (op (op x0 x1) x1) x1 x2)) : (d2 (op x1 (d1 (op (op x0 x1) x1) x1 x2)) (d1 (op (op x0 x1) x1) x1 x2)) = x1))
  have e85 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e28 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op (op (op x1 (d1 x0 x1 x0)) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op (op h x1) x1) x1 x2)) (e23 x1 x0)) : (d1 (op (op (op x1 (d1 x0 x1 x0)) x1) x1) x1 x2) = (d1 (op (op (d3 x0 x1) x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e24 x0 x1)) : (d1 (op (op (d3 x0 x1) x1) x1) x1 x2) = (d1 x0 x1 x2)))
  obtain ⟨d4, e125⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op (op x1 x0) x0) x0 x0) := ⟨fun x0 x1 => (d1 (op (op x1 x0) x0) x0 x0), fun x0 x1 => rfl⟩
  have e127 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e125 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op (op x0 x1) x1) x1 x1))).trans ((e73 x0 x1 x1) : (d2 x0 (d1 (op (op x0 x1) x1) x1 x1)) = x1))
  have e133 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e127 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (d2 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e18 x1 (d4 x0 x1)) : (op (d2 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e149 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x2) x0) = (d1 x0 x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e133 x0 x2).symm) : (op (op (op x0 (op x0 x1)) x2) x0) = (op (op (op x0 (op x0 x1)) (op x0 (d4 x0 x2))) x0)).trans ((e9 x0 x1 (d4 x0 x2)) : (op (op (op x0 (op x0 x1)) (op x0 (d4 x0 x2))) x0) = (d1 x0 x1 (d4 x0 x2)))).trans ((e85 x0 x1 (d4 x0 x2)).symm : (d1 x0 x1 (d4 x0 x2)) = (d1 x0 x1 x0)))
  have e257 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e133 (op x1 (op x1 x2)) x0).symm) : (op x0 x1) = (op (op (op x1 (op x1 x2)) (d4 (op x1 (op x1 x2)) x0)) x1)).trans ((e149 x1 x2 (d4 (op x1 (op x1 x2)) x0)) : (op (op (op x1 (op x1 x2)) (d4 (op x1 (op x1 x2)) x0)) x1) = (d1 x1 x2 x1)))
  have e266 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = x2 := fun x0 x1 x2 => (((e257 (d2 x2 x0) x0 x1).symm : (d1 x0 x1 x0) = (op (d2 x2 x0) x0)).trans ((e18 x2 x0) : (op (d2 x2 x0) x0) = x2))
  intro ua ub
  exact (e266 ua ua ua).symm.trans (e266 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x0 x1)) (op x0 x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
