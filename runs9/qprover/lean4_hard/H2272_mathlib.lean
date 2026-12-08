import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op (op x0 x2) (op x1 x0)) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op (op x0 x2) (op x1 x0)) x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op (op (op x1 x2) (op x0 x1)) x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op (op (op x1 x2) (op x0 x1)) x1)) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op (op x0 x1) (op x2 x0)) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x0 x1) (op x2 x0)) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) (op x2 x0)) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op (op x0 x1) (op x2 x0)) x0)) = (d1 x0 x1 x2))
  have e15 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e9 x1 x2 x0).symm) : (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = (op x0 (op x0 (op (op x1 (op (op (op x1 x2) (op x0 x1)) x1)) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op x1 (op (op (op x1 x2) (op x0 x1)) x1)) x0))) = x1))
  have e16 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x2 x0) x0)), (e15 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x2 x0) x0)) x3 (e15 x0 (op x0 x3) x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x0 x1) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x0 x1) x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e17 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e15 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e17 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0))).trans ((e16 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0)) = x1))
  have e22 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op x0 x3)) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e15 x0 h x2)⟩) (op (d1 (op x0 (op x0 x3)) x2 x0) x0) x3 (e15 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d3, e23⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => ((e23 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d3 x0 x1))
  have e25 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e23 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e15 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e26 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e23 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0)).trans ((e22 x0 (op x0 (op x0 x1)) x1) : (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0) = x1))
  have e27 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e22 x0 x2 x1) : (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1)
  have e28 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 (op x3 x0))) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d1 h x2 x0), (e15 x0 h x2)⟩) (d1 (op x0 (op x0 (op x3 x0))) x2 x0) x3 (e15 x0 (op x0 (op x0 (op x3 x0))) x2)
  have e29 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1 := fun x0 x1 x2 => ((e28 x0 x2 x1) : (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1)
  have e34 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x0)) x0)) = (d1 x0 (d2 x1 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h (op x2 x0)) x0))) (e19 x0 x1).symm) : (op x0 (op (op x1 (op x2 x0)) x0)) = (op x0 (op (op (op x0 (d2 x1 x0)) (op x2 x0)) x0))).trans ((e9 x0 (d2 x1 x0) x2) : (op x0 (op (op (op x0 (d2 x1 x0)) (op x2 x0)) x0)) = (d1 x0 (d2 x1 x0) x2)))
  have e44 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e20 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e25 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e47 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d3 x0 x2) := fun x0 x1 x2 => (((e26 x2 (op (d1 x0 x1 x2) x2)).symm : (op (d1 x0 x1 x2) x2) = (d3 (op x2 (op x2 (op (d1 x0 x1 x2) x2))) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e15 x2 x0 x1)) : (d3 (op x2 (op x2 (op (d1 x0 x1 x2) x2))) x2) = (d3 x0 x2)))
  have e74 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 (op x1 x0)) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 (op x1 x0)) x2 x1))) (e27 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 (op x1 x0)) x2 x1)) = (d2 (op (d1 (op x1 (op x1 x0)) x2 x1) x1) (d1 (op x1 (op x1 x0)) x2 x1))).trans ((e20 (d1 (op x1 (op x1 x0)) x2 x1) x1) : (d2 (op (d1 (op x1 (op x1 x0)) x2 x1) x1) (d1 (op x1 (op x1 x0)) x2 x1)) = x1))
  have e87 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((((e29 x1 (d1 x0 x0 x1) x2).symm : (d1 x0 x0 x1) = (d1 (op x1 (op x1 (op (d1 x0 x0 x1) x1))) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (op x1 (op x1 h)) x2 x1)) (e24 x0 x1)) : (d1 (op x1 (op x1 (op (d1 x0 x0 x1) x1))) x2 x1) = (d1 (op x1 (op x1 (d3 x0 x1))) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e25 x1 x0)) : (d1 (op x1 (op x1 (d3 x0 x1))) x2 x1) = (d1 x0 x2 x1)))
  obtain ⟨d4, e128⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op x0 (op x0 x1)) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 (op x0 x1)) x0 x0), fun x0 x1 => rfl⟩
  have e130 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e128 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1))).trans ((e74 x0 x1 x1) : (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1)) = x1))
  have e136 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e130 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (d2 x1 (d4 x0 x1)))).trans ((e19 (d4 x0 x1) x1) : (op (d4 x0 x1) (d2 x1 (d4 x0 x1))) = x1))
  have e912 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x0)) x0)) = (d1 x0 x0 x2) := fun x0 x1 x2 => (((e34 x0 x1 x2) : (op x0 (op (op x1 (op x2 x0)) x0)) = (d1 x0 (d2 x1 x0) x2)).trans ((e87 x0 x2 (d2 x1 x0)).symm : (d1 x0 (d2 x1 x0) x2) = (d1 x0 x0 x2)))
  have e923 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (op x0 (op x2 x0)) := fun x0 x1 x2 => (((e912 x0 (d4 (op x1 x0) x2) x1).symm : (d1 x0 x0 x1) = (op x0 (op (op (d4 (op x1 x0) x2) (op x1 x0)) x0))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (e136 (op x1 x0) x2)) : (op x0 (op (op (d4 (op x1 x0) x2) (op x1 x0)) x0)) = (op x0 (op x2 x0))))
  have e941 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d1 x1 x1 x2) := fun x0 x1 x2 => ((((e44 x1 x0).symm : (d2 x0 x1) = (op x1 (d3 x0 x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e47 x0 x0 x1).symm) : (op x1 (d3 x0 x1)) = (op x1 (op (d1 x0 x0 x1) x1)))).trans ((e923 x1 x2 (d1 x0 x0 x1)).symm : (op x1 (op (d1 x0 x0 x1) x1)) = (d1 x1 x1 x2)))
  have e1017 : ∀ (x0 x1 x2 : M), (op x0 (d1 x0 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e941 x2 x0 x1).symm) : (op x0 (d1 x0 x0 x1)) = (op x0 (d2 x2 x0))).trans ((e19 x0 x2) : (op x0 (d2 x2 x0)) = x2))
  intro ua ub
  exact (e1017 ua ua ua).symm.trans (e1017 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op (op x0 x2) (op x1 x0)) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
