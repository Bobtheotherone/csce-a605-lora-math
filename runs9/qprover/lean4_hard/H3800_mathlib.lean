import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) (op (op (op x2 x1) (op x0 x1)) x1)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) (op (op (op x2 x1) (op x0 x1)) x1)) x1)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) (op (op (op x2 x0) (op x1 x0)) x0)) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x1) (op (op (op x2 x0) (op x1 x0)) x0)) x0)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x0) (op (op (op x1 x2) (op x0 x2)) x2)) := ⟨fun x0 x1 x2 => (op (op x0 x0) (op (op (op x1 x2) (op x0 x2)) x2)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x2) (op x0 x2)) x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x0) (op (op (op x1 x2) (op x0 x2)) x2)) = (d1 x0 x1 x2))
  have e15 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2 x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e9 x1 x2 x0).symm) : (op x0 (op (d1 x1 x2 x0) x0)) = (op x0 (op (op (op x1 x1) (op (op (op x2 x0) (op x1 x0)) x0)) x0))).trans ((e4 x0 x1 x2) : (op x0 (op (op (op x1 x1) (op (op (op x2 x0) (op x1 x0)) x0)) x0)) = x1))
  have e16 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e15 x0 h x2)⟩) (op (d1 (op x0 x3) x2 x0) x0) x3 (e15 x0 (op x0 x3) x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => ((e17 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d2 x0 x1))
  have e19 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e17 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1 x0) x0))).trans ((e15 x0 x1 x1) : (op x0 (op (d1 x1 x1 x0) x0)) = x1))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e17 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1) x0) x0)).trans ((e16 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1) x0) x0) = x1))
  have e21 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e16 x0 x2 x1) : (op (d1 (op x0 x1) x2 x0) x0) = x1)
  have e22 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 x0)) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(d1 h x2 x0), (e15 x0 h x2)⟩) (d1 (op x0 (op x3 x0)) x2 x0) x3 (e15 x0 (op x0 (op x3 x0)) x2)
  have e23 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x0)) x2 x0) = x1 := fun x0 x1 x2 => ((e22 x0 x2 x1) : (d1 (op x0 (op x1 x0)) x2 x0) = x1)
  have e31 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) (op x0 x0)) = (op (op (op x1 x2) (op x0 x2)) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e9 x0 x1 x2).symm) : (d2 (d1 x0 x1 x2) (op x0 x0)) = (d2 (op (op x0 x0) (op (op (op x1 x2) (op x0 x2)) x2)) (op x0 x0))).trans ((e20 (op x0 x0) (op (op (op x1 x2) (op x0 x2)) x2)) : (d2 (op (op x0 x0) (op (op (op x1 x2) (op x0 x2)) x2)) (op x0 x0)) = (op (op (op x1 x2) (op x0 x2)) x2)))
  have e35 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x0 x1))) (e18 x0 x1).symm) : (d2 (d2 x0 x1) (d1 x0 x0 x1)) = (d2 (op (d1 x0 x0 x1) x1) (d1 x0 x0 x1))).trans ((e20 (d1 x0 x0 x1) x1) : (d2 (op (d1 x0 x0 x1) x1) (d1 x0 x0 x1)) = x1))
  have e41 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 x0) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 x0) x2 x1))) (e21 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 x0) x2 x1)) = (d2 (op (d1 (op x1 x0) x2 x1) x1) (d1 (op x1 x0) x2 x1))).trans ((e20 (d1 (op x1 x0) x2 x1) x1) : (d2 (op (d1 (op x1 x0) x2 x1) x1) (d1 (op x1 x0) x2 x1)) = x1))
  have e46 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e15 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op (d1 x0 x3 x2) x2)) x1 x2)).trans ((e23 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op (d1 x0 x3 x2) x2)) x1 x2) = (d1 x0 x3 x2)))
  have e73 : ∀ (x0 x2 x3 : M), (d1 (op (d2 x0 x3) x0) x2 (d2 x0 x3)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op h x0) x2 h), (e41 x0 h x2)⟩) (d1 (op (d2 x0 x3) x0) x2 (d2 x0 x3)) x3 (e41 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e74⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x0 x1) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 x1) x0 x0), fun x0 x1 => rfl⟩
  have e75 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0 x0) = (d3 x0 x1) := fun x0 x1 => ((e74 x0 x1).symm : (d1 (op x0 x1) x0 x0) = (d3 x0 x1))
  have e76 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e74 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x1 x0) x1 x1))).trans ((e41 x0 x1 x1) : (d2 x0 (d1 (op x1 x0) x1 x1)) = x1))
  have e77 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e74 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1))).trans ((e73 x0 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e82 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e76 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e19 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e86 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((e77 (d2 x0 x1) (d1 x0 x0 x1)).symm : (d1 x0 x0 x1) = (d3 (d2 (d2 x0 x1) (d1 x0 x0 x1)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e35 x0 x1)) : (d3 (d2 (d2 x0 x1) (d1 x0 x0 x1)) (d2 x0 x1)) = (d3 x1 (d2 x0 x1))))
  have e89 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((e75 x0 (d2 x1 x0)).symm : (d3 x0 (d2 x1 x0)) = (d1 (op x0 (d2 x1 x0)) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e19 x0 x1)) : (d1 (op x0 (d2 x1 x0)) x0 x0) = (d1 x1 x0 x0)))
  have e107 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d1 x0 x1 x1) := fun x0 x1 => (((e86 x0 x1) : (d1 x0 x0 x1) = (d3 x1 (d2 x0 x1))).trans ((e89 x1 x0) : (d3 x1 (d2 x0 x1)) = (d1 x0 x1 x1)))
  have e108 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((e107 x0 x1).symm : (d1 x0 x1 x1) = (d1 x0 x0 x1)).trans ((e46 x0 x0 x1 x2) : (d1 x0 x0 x1) = (d1 x0 x2 x1)))
  have e434 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x2) = (d2 (d1 x1 x2 x2) (op x1 x1)) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op h (op x1 x2)) x2)) (e82 x2 x0).symm) : (op (op x0 (op x1 x2)) x2) = (op (op (op (d3 x2 x0) x2) (op x1 x2)) x2)).trans ((e31 x1 (d3 x2 x0) x2).symm : (op (op (op (d3 x2 x0) x2) (op x1 x2)) x2) = (d2 (d1 x1 (d3 x2 x0) x2) (op x1 x1)))).trans ((congrArg (fun (h : M) => (d2 h (op x1 x1))) (e108 x1 x2 (d3 x2 x0)).symm) : (d2 (d1 x1 (d3 x2 x0) x2) (op x1 x1)) = (d2 (d1 x1 x2 x2) (op x1 x1))))
  have e508 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 (d1 x2 x1 x1) (op x2 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e82 (op x2 x1) x0).symm) : (op x0 x1) = (op (op (d3 (op x2 x1) x0) (op x2 x1)) x1)).trans ((e434 (d3 (op x2 x1) x0) x2 x1) : (op (op (d3 (op x2 x1) x0) (op x2 x1)) x1) = (d2 (d1 x2 x1 x1) (op x2 x2))))
  have e584 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x1) (op x0 x0)) = x2 := fun x0 x1 x2 => (((e508 (d3 x1 x2) x1 x0).symm : (d2 (d1 x0 x1 x1) (op x0 x0)) = (op (d3 x1 x2) x1)).trans ((e82 x1 x2) : (op (d3 x1 x2) x1) = x2))
  intro ua ub
  exact (e584 ua ua ua).symm.trans (e584 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) (op (op (op x2 x1) (op x0 x1)) x1)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
