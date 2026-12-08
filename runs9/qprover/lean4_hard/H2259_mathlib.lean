import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x0) (op x3 x0))) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x0) (op x3 x0))) (op x1 x1)))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op (op x2 x1) (op x3 x1))) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op (op x2 x1) (op x3 x1))) (op x0 x0)))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x0) (op x2 x0))) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x0) (op x2 x0))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x1 x0) (op x2 x0))) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (d1 x1 x2 x3) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h (op x0 x0))))) (e9 x1 x2 x3).symm) : (op x0 (op x0 (op (d1 x1 x2 x3) (op x0 x0)))) = (op x0 (op x0 (op (op x1 (op (op x2 x1) (op x3 x1))) (op x0 x0))))).trans ((e4 x0 x1 x2 x3) : (op x0 (op x0 (op (op x1 (op (op x2 x1) (op x3 x1))) (op x0 x0)))) = x1))
  have e17 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (d1 (op x0 x4) x2 x3) (op x0 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x2 x3) (op x0 x0))), (e16 x0 h x2 x3)⟩) (op x0 (op (d1 (op x0 x4) x2 x3) (op x0 x0))) x4 (e16 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x0 x0) (op x1 x1))) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x0 x0) (op x1 x1))), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x1 x1) (op x0 x0))))).trans ((e16 x0 x1 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x1) (op x0 x0)))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) (op x0 x1) (op x0 x1)) (op x0 x0)))).trans ((e17 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) (op x0 x1) (op x0 x1)) (op x0 x0))) = x1))
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x0 x0) (op x1 x1)) := ⟨fun x0 x1 => (op (d1 x0 x0 x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (d1 x0 x0 x0) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e24 x0 x1).symm : (op (d1 x0 x0 x0) (op x1 x1)) = (d3 x0 x1))
  have e26 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e24 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x1 x1) (op x0 x0))))).trans ((e16 x0 x1 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x1) (op x0 x0)))) = x1))
  have e29 : ∀ (x0 x2 x3 x4 : M), (d1 (op x0 (op x0 (op x4 (op x0 x0)))) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h (op x0 x0))))) (fun (h : M) => ⟨(d1 h x2 x3), (e16 x0 h x2 x3)⟩) (d1 (op x0 (op x0 (op x4 (op x0 x0)))) x2 x3) x4 (e16 x0 (op x0 (op x0 (op x4 (op x0 x0)))) x2 x3)
  have e30 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x0 (op x1 (op x0 x0)))) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e29 x0 x2 x3 x1) : (d1 (op x0 (op x0 (op x1 (op x0 x0)))) x2 x3) = x1)
  have e46 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e21 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e26 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e91 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (d1 x0 x1 x0)) x2 x3) = (op x1 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2 x3)) (e9 x0 x1 x0).symm) : (d1 (op x0 (d1 x0 x1 x0)) x2 x3) = (d1 (op x0 (op x0 (op (op x1 x0) (op x0 x0)))) x2 x3)).trans ((e30 x0 (op x1 x0) x2 x3) : (d1 (op x0 (op x0 (op (op x1 x0) (op x0 x0)))) x2 x3) = (op x1 x0)))
  have e96 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((((e30 x0 (d1 x0 x0 x0) x1 x2).symm : (d1 x0 x0 x0) = (d1 (op x0 (op x0 (op (d1 x0 x0 x0) (op x0 x0)))) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op x0 (op x0 h)) x1 x2)) (e25 x0 x0)) : (d1 (op x0 (op x0 (op (d1 x0 x0 x0) (op x0 x0)))) x1 x2) = (d1 (op x0 (op x0 (d3 x0 x0))) x1 x2))).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x1 x2)) (e46 x0 x0)) : (d1 (op x0 (op x0 (d3 x0 x0))) x1 x2) = (d1 (op x0 (d2 x0 x0)) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e20 x0 x0)) : (d1 (op x0 (d2 x0 x0)) x1 x2) = (d1 x0 x1 x2)))
  have e189 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e91 x0 x0 x0 x0).symm : (op x0 x0) = (d1 (op x0 (d1 x0 x0 x0)) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x0 x0)) (e96 x0 x1 x0)) : (d1 (op x0 (d1 x0 x0 x0)) x0 x0) = (d1 (op x0 (d1 x0 x1 x0)) x0 x0))).trans ((e91 x0 x1 x0 x0) : (d1 (op x0 (d1 x0 x1 x0)) x0 x0) = (op x1 x0)))
  have e204 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((e30 x0 (op x0 x0) x0 x0).symm : (op x0 x0) = (d1 (op x0 (op x0 (op (op x0 x0) (op x0 x0)))) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 (op x0 h)) x0 x0)) (e189 (op x0 x0) x1)) : (d1 (op x0 (op x0 (op (op x0 x0) (op x0 x0)))) x0 x0) = (d1 (op x0 (op x0 (op x1 (op x0 x0)))) x0 x0))).trans ((e30 x0 x1 x0 x0) : (d1 (op x0 (op x0 (op x1 (op x0 x0)))) x0 x0) = x1))
  intro ua ub
  exact (e204 ua ua).symm.trans (e204 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x0) (op x3 x0))) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
