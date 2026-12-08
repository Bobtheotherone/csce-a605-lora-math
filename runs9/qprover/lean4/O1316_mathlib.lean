import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 x0) (op x0 x0))) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 x0) (op x0 x0))) (op (op x1 x1) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x1) (op x1 x1))) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x2 x1) (op x1 x1))) (op (op x0 x0) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 x0) (op x0 x0))) := ⟨fun x0 x1 => (op x0 (op (op x1 x0) (op x0 x0))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) (op x0 x0))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op (op x1 x0) (op x0 x0))) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (e9 x1 x2).symm) : (op x0 (op (d1 x1 x2) (op (op x0 x0) x0))) = (op x0 (op (op x1 (op (op x2 x1) (op x1 x1))) (op (op x0 x0) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op (op x1 (op (op x2 x1) (op x1 x1))) (op (op x0 x0) x0))) = x1))
  have e16 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x2) (op (op x0 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2) (op (op x0 x0) x0)), (e15 x0 h x2)⟩) (op (d1 (op x0 x3) x2) (op (op x0 x0) x0)) x3 (e15 x0 (op x0 x3) x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0) (op (op x1 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x0) (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x0) (op (op x1 x1) x1)) = (d2 x0 x1) := fun x0 x1 => ((e17 x0 x1).symm : (op (d1 x0 x0) (op (op x1 x1) x1)) = (d2 x0 x1))
  have e19 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e17 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1) (op (op x0 x0) x0)))).trans ((e15 x0 x1 x1) : (op x0 (op (d1 x1 x1) (op (op x0 x0) x0))) = x1))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e17 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1)) (op (op x0 x0) x0))).trans ((e16 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1)) (op (op x0 x0) x0)) = x1))
  have e21 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x2) (op (op x0 x0) x0)) = x1 := fun x0 x1 x2 => ((e16 x0 x2 x1) : (op (d1 (op x0 x1) x2) (op (op x0 x0) x0)) = x1)
  have e22 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op (op x0 x0) x0))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (fun (h : M) => ⟨(d1 h x2), (e15 x0 h x2)⟩) (d1 (op x0 (op x3 (op (op x0 x0) x0))) x2) x3 (e15 x0 (op x0 (op x3 (op (op x0 x0) x0))) x2)
  have e23 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op (op x0 x0) x0))) x2) = x1 := fun x0 x1 x2 => ((e22 x0 x2 x1) : (d1 (op x0 (op x1 (op (op x0 x0) x0))) x2) = x1)
  have e29 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d2 (d1 x1 x0) x1) := fun x0 x1 => (((e20 x1 (op (op x0 x1) (op x1 x1))).symm : (op (op x0 x1) (op x1 x1)) = (d2 (op x1 (op (op x0 x1) (op x1 x1))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e9 x1 x0)) : (d2 (op x1 (op (op x0 x1) (op x1 x1))) x1) = (d2 (d1 x1 x0) x1)))
  have e32 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (d2 (d2 x1 x0) (d1 x1 x1)) := fun x0 x1 => (((e20 (d1 x1 x1) (op (op x0 x0) x0)).symm : (op (op x0 x0) x0) = (d2 (op (d1 x1 x1) (op (op x0 x0) x0)) (d1 x1 x1))).trans ((congrArg (fun (h : M) => (d2 h (d1 x1 x1))) (e18 x1 x0)) : (d2 (op (d1 x1 x1) (op (op x0 x0) x0)) (d1 x1 x1)) = (d2 (d2 x1 x0) (d1 x1 x1))))
  have e37 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x0) = (d2 x1 (d1 (op x0 x1) x2)) := fun x0 x1 x2 => (((e20 (d1 (op x0 x1) x2) (op (op x0 x0) x0)).symm : (op (op x0 x0) x0) = (d2 (op (d1 (op x0 x1) x2) (op (op x0 x0) x0)) (d1 (op x0 x1) x2))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x2))) (e21 x0 x1 x2)) : (d2 (op (d1 (op x0 x1) x2) (op (op x0 x0) x0)) (d1 (op x0 x1) x2)) = (d2 x1 (d1 (op x0 x1) x2))))
  have e43 : ∀ (x0 x1 : M), (d1 x0 x0) = (d1 x0 x1) := fun x0 x1 => ((((e23 x0 (d1 x0 x0) x1).symm : (d1 x0 x0) = (d1 (op x0 (op (d1 x0 x0) (op (op x0 x0) x0))) x1)).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x1)) (e18 x0 x0)) : (d1 (op x0 (op (d1 x0 x0) (op (op x0 x0) x0))) x1) = (d1 (op x0 (d2 x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e19 x0 x0)) : (d1 (op x0 (d2 x0 x0)) x1) = (d1 x0 x1)))
  have e132 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x1 (d2 (d2 x2 x0) (d1 x2 x2)))) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 (op x0 (op x1 h)) x3)) (e32 x0 x2).symm) : (d1 (op x0 (op x1 (d2 (d2 x2 x0) (d1 x2 x2)))) x3) = (d1 (op x0 (op x1 (op (op x0 x0) x0))) x3)).trans ((e23 x0 x1 x3) : (d1 (op x0 (op x1 (op (op x0 x0) x0))) x3) = x1))
  have e151 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 (d1 (op x1 x0) x2)) (op x1 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x1))) (e37 x1 x0 x2).symm) : (d2 (d2 x0 (d1 (op x1 x0) x2)) (op x1 x1)) = (d2 (op (op x1 x1) x1) (op x1 x1))).trans ((e20 (op x1 x1) x1) : (d2 (op (op x1 x1) x1) (op x1 x1)) = x1))
  have e1596 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (d1 x4 x3) (d2 (d2 x2 x0) (d1 x2 x2)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d1 h x3)) (fun (h : M) => ⟨(op x0 (op h (d2 (d2 x2 x0) (d1 x2 x2)))), (e132 x0 h x2 x3)⟩) (op x0 (op (d1 x4 x3) (d2 (d2 x2 x0) (d1 x2 x2)))) x4 (e132 x0 (d1 x4 x3) x2 x3)
  obtain ⟨d3, e1597⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (op x0 (d2 (d2 x0 x0) (d1 x0 x0)))) := ⟨fun x0 => (op x0 (op x0 (d2 (d2 x0 x0) (d1 x0 x0)))), fun x0 => rfl⟩
  have e1600 : ∀ (x0 x1 : M), (d3 (d1 x0 x1)) = x0 := fun x0 x1 => (((e1597 (d1 x0 x1)) : (d3 (d1 x0 x1)) = (op (d1 x0 x1) (op (d1 x0 x1) (d2 (d2 (d1 x0 x1) (d1 x0 x1)) (d1 (d1 x0 x1) (d1 x0 x1)))))).trans ((e1596 (d1 x0 x1) (d1 x0 x1) x1 x0) : (op (d1 x0 x1) (op (d1 x0 x1) (d2 (d2 (d1 x0 x1) (d1 x0 x1)) (d1 (d1 x0 x1) (d1 x0 x1))))) = x0))
  obtain ⟨d4, e1603⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x0 (d2 (d2 x0 x1) (d1 x0 x0))) := ⟨fun x0 x1 => (op x0 (d2 (d2 x0 x1) (d1 x0 x0))), fun x0 x1 => rfl⟩
  have e1605 : ∀ (x0 x1 x2 : M), (d1 (op x0 (d4 x1 x0)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e1603 x1 x0)) : (d1 (op x0 (d4 x1 x0)) x2) = (d1 (op x0 (op x1 (d2 (d2 x1 x0) (d1 x1 x1)))) x2)).trans ((e132 x0 x1 x1 x2) : (d1 (op x0 (op x1 (d2 (d2 x1 x0) (d1 x1 x1)))) x2) = x1))
  have e1689 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (d2 (d4 x1 x0) x1) := fun x0 x1 => (((e37 x0 (d4 x1 x0) x0) : (op (op x0 x0) x0) = (d2 (d4 x1 x0) (d1 (op x0 (d4 x1 x0)) x0))).trans ((congrArg (fun (h : M) => (d2 (d4 x1 x0) h)) (e1605 x0 x1 x0)) : (d2 (d4 x1 x0) (d1 (op x0 (d4 x1 x0)) x0)) = (d2 (d4 x1 x0) x1)))
  have e1695 : ∀ (x0 x1 : M), (op x0 (d4 x1 x0)) = (d3 x1) := fun x0 x1 => (((e1600 (op x0 (d4 x1 x0)) x0).symm : (op x0 (d4 x1 x0)) = (d3 (d1 (op x0 (d4 x1 x0)) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e1605 x0 x1 x0)) : (d3 (d1 (op x0 (d4 x1 x0)) x0)) = (d3 x1)))
  have e1798 : ∀ (x0 x1 : M), (d2 (d3 x0) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1695 x1 x0).symm) : (d2 (d3 x0) x1) = (d2 (op x1 (d4 x0 x1)) x1)).trans ((e20 x1 (d4 x0 x1)) : (d2 (op x1 (d4 x0 x1)) x1) = (d4 x0 x1)))
  have e1802 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 (d1 (op x1 (d3 x0)) x2)) (op x1 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x1))) (e1798 x0 (d1 (op x1 (d3 x0)) x2)).symm) : (d2 (d4 x0 (d1 (op x1 (d3 x0)) x2)) (op x1 x1)) = (d2 (d2 (d3 x0) (d1 (op x1 (d3 x0)) x2)) (op x1 x1))).trans ((e151 (d3 x0) x1 x2) : (d2 (d2 (d3 x0) (d1 (op x1 (d3 x0)) x2)) (op x1 x1)) = x1))
  have e1946 : ∀ (x0 x1 x2 x3 : M), (d2 (d4 x0 x1) x0) = (d2 x2 (d1 (op x1 x2) x3)) := fun x0 x1 x2 x3 => (((e1689 x1 x0).symm : (d2 (d4 x0 x1) x0) = (op (op x1 x1) x1)).trans ((e37 x1 x2 x3) : (op (op x1 x1) x1) = (d2 x2 (d1 (op x1 x2) x3))))
  have e2499 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d1 (op (d1 (op x1 (d3 (op x1 x1))) x2) x0) x3)) = x1 := fun x0 x1 x2 x3 => (((e1946 (op x1 x1) (d1 (op x1 (d3 (op x1 x1))) x2) x0 x3).symm : (d2 x0 (d1 (op (d1 (op x1 (d3 (op x1 x1))) x2) x0) x3)) = (d2 (d4 (op x1 x1) (d1 (op x1 (d3 (op x1 x1))) x2)) (op x1 x1))).trans ((e1802 (op x1 x1) x1 x2) : (d2 (d4 (op x1 x1) (d1 (op x1 (d3 (op x1 x1))) x2)) (op x1 x1)) = x1))
  obtain ⟨d5, e7243⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (op (d1 (op x0 (d3 (op x0 x0))) x0) x1) x0) := ⟨fun x0 x1 => (d1 (op (d1 (op x0 (d3 (op x0 x0))) x0) x1) x0), fun x0 x1 => rfl⟩
  have e7245 : ∀ (x0 x1 : M), (d2 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e7243 x1 x0)) : (d2 x0 (d5 x1 x0)) = (d2 x0 (d1 (op (d1 (op x1 (d3 (op x1 x1))) x1) x0) x1))).trans ((e2499 x0 x1 x1 x1) : (d2 x0 (d1 (op (d1 (op x1 (d3 (op x1 x1))) x1) x0) x1)) = x1))
  obtain ⟨d7, e7255⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (d1 (op x0 (d3 (op x0 x0))) x0) := ⟨fun x0 => (d1 (op x0 (d3 (op x0 x0))) x0), fun x0 => rfl⟩
  have e7257 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op (d7 x1) x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 (d1 (op h x0) x2))) (e7255 x1)) : (d2 x0 (d1 (op (d7 x1) x0) x2)) = (d2 x0 (d1 (op (d1 (op x1 (d3 (op x1 x1))) x1) x0) x2))).trans ((e2499 x0 x1 x1 x2) : (d2 x0 (d1 (op (d1 (op x1 (d3 (op x1 x1))) x1) x0) x2)) = x1))
  have e7298 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e7245 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d2 x1 (d5 x0 x1)))).trans ((e19 (d5 x0 x1) x1) : (op (d5 x0 x1) (d2 x1 (d5 x0 x1))) = x1))
  have e7475 : ∀ (x0 x2 x3 : M), (op (d7 (d2 x0 (d1 x3 x2))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 (d1 h x2))) (fun (h : M) => ⟨(op (d7 h) x0), (e7257 x0 h x2)⟩) (op (d7 (d2 x0 (d1 x3 x2))) x0) x3 (e7257 x0 (d2 x0 (d1 x3 x2)) x2)
  have e7476 : ∀ (x0 x1 x2 : M), (op (d7 (d2 x0 (d1 x1 x2))) x0) = x1 := fun x0 x1 x2 => ((e7475 x0 x2 x1) : (op (d7 (d2 x0 (d1 x1 x2))) x0) = x1)
  have e7786 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 (d1 x1 x1) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x1 x1))) (e7476 x1 x0 x0).symm) : (op x0 (op x1 x1)) = (op (op (d7 (d2 x1 (d1 x0 x0))) x1) (op x1 x1))).trans ((e29 (d7 (d2 x1 (d1 x0 x0))) x1) : (op (op (d7 (d2 x1 (d1 x0 x0))) x1) (op x1 x1)) = (d2 (d1 x1 (d7 (d2 x1 (d1 x0 x0)))) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e43 x1 (d7 (d2 x1 (d1 x0 x0)))).symm) : (d2 (d1 x1 (d7 (d2 x1 (d1 x0 x0)))) x1) = (d2 (d1 x1 x1) x1)))
  have e9236 : ∀ (x0 x1 : M), (d2 (d1 x0 x0) x0) = x1 := fun x0 x1 => (((e7786 (d5 (op x0 x0) x1) x0).symm : (d2 (d1 x0 x0) x0) = (op (d5 (op x0 x0) x1) (op x0 x0))).trans ((e7298 (op x0 x0) x1) : (op (d5 (op x0 x0) x1) (op x0 x0)) = x1))
  intro ua ub
  exact (e9236 ua ua).symm.trans (e9236 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 x0) (op x0 x0))) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
