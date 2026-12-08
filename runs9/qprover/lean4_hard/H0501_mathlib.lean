import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x0 x1) (op (op x0 x2) x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x0 x1) (op (op x0 x2) x1)) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) (op (op x1 x2) x0)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op x1 x0) (op (op x1 x2) x0)) x1)) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 x1) (op (op x0 x2) x1)) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 x1) (op (op x0 x2) x1)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 x2) x1)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op (op x0 x1) (op (op x0 x2) x1)) x0) = (d1 x0 x1 x2))
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e9 x1 x0 x2).symm) : (op (op x0 (d1 x1 x0 x2)) x0) = (op (op x0 (op (op (op x1 x0) (op (op x1 x2) x0)) x1)) x0)).trans ((e4 x0 x1 x2) : (op (op x0 (op (op (op x1 x0) (op (op x1 x2) x0)) x1)) x0) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e17 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x0 x2)) x3 (e17 x0 (op x3 x0) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e19 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d2 x1 x0))
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (d1 x0 x1 x0)) x1)).trans ((e17 x1 x0 x0) : (op (op x1 (d1 x0 x1 x0)) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e18 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e18 x0 x2 x1) : (op x0 (d1 (op x1 x0) x0 x2)) = x1)
  have e24 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e17 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x0 x2) x3 (e17 x0 (op (op x0 x3) x0) x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (d1 (op (op x0 x1) x0) x0 x2) = x1)
  have e46 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x1 x2))) (e23 x1 x0 x2).symm) : (d2 x0 (d1 (op x0 x1) x1 x2)) = (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2))).trans ((e22 x1 (d1 (op x0 x1) x1 x2)) : (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2)) = x1))
  have e53 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e25 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op (op x1 (d1 x0 x1 x0)) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x1 x2)) (e20 x1 x0)) : (d1 (op (op x1 (d1 x0 x1 x0)) x1) x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e21 x0 x1)) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  obtain ⟨d3, e79⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e81 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e79 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 x1) x1 x1))).trans ((e46 x0 x1 x1) : (d2 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e87 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e81 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e21 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e100 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x2 x1)) x0) = (d1 x0 x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) (op h x1)) x0)) (e87 x0 x2).symm) : (op (op (op x0 x1) (op x2 x1)) x0) = (op (op (op x0 x1) (op (op x0 (d3 x0 x2)) x1)) x0)).trans ((e9 x0 x1 (d3 x0 x2)) : (op (op (op x0 x1) (op (op x0 (d3 x0 x2)) x1)) x0) = (d1 x0 x1 (d3 x0 x2)))).trans ((e53 x0 x1 (d3 x0 x2)).symm : (d1 x0 x1 (d3 x0 x2)) = (d1 x0 x1 x0)))
  have e154 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (d1 x0 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e21 x2 x1).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 x1) (op (d2 x2 x1) x1)) x0)).trans ((e100 x0 x1 (d2 x2 x1)) : (op (op (op x0 x1) (op (d2 x2 x1) x1)) x0) = (d1 x0 x1 x0)))
  have e179 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e87 (op x1 x2) x0).symm) : (op x0 x1) = (op (op (op x1 x2) (d3 (op x1 x2) x0)) x1)).trans ((e154 x1 x2 (d3 (op x1 x2) x0)) : (op (op (op x1 x2) (d3 (op x1 x2) x0)) x1) = (d1 x1 x2 x1)))
  have e188 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = x2 := fun x0 x1 x2 => (((e179 (d2 x2 x0) x0 x1).symm : (d1 x0 x1 x0) = (op (d2 x2 x0) x0)).trans ((e21 x2 x0) : (op (d2 x2 x0) x0) = x2))
  intro ua ub
  exact (e188 ua ua ua).symm.trans (e188 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x0 x1) (op (op x0 x2) x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
