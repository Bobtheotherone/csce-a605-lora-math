import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x2) x1) (op x0 (op x0 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x2) x1) (op x0 (op x0 (op x1 x1))))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x2) x0) (op x1 (op x1 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x2) x0) (op x1 (op x1 (op x0 x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x3) x2) x0) (op (op x0 x3) (op (op x0 x3) (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op h x2) x0) (op h (op h (op x0 x0)))), (e2 x0 h x2)⟩) (op (op (op (op x0 x3) x2) x0) (op (op x0 x3) (op (op x0 x3) (op x0 x0)))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x0) x1) (op x0 (op x0 (op x1 x1)))) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) (op x0 (op x0 (op x1 x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op (op x1 x1) x0) (op x1 (op x1 (op x0 x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op (op (op x1 x1) x0) (op x1 (op x1 (op x0 x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op x0 x1) (op (op x0 x1) (op x0 x0))))).trans ((e3 x0 (op x0 x1) x1) : (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op x0 x1) (op (op x0 x1) (op x0 x0)))) = x1))
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0))))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) (op x2 (op x2 (op x0 x0)))))) (e2 x2 x1 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0))))) = (op x0 (op (op (op x2 (op (op (op x1 x0) x2) (op x1 (op x1 (op x2 x2))))) x0) (op x2 (op x2 (op x0 x0)))))).trans ((e2 x0 x2 (op (op (op x1 x0) x2) (op x1 (op x1 (op x2 x2))))) : (op x0 (op (op (op x2 (op (op (op x1 x0) x2) (op x1 (op x1 (op x2 x2))))) x0) (op x2 (op x2 (op x0 x0))))) = x2))
  have e20 : ∀ (x0 x1 x3 : M), (op (op x0 (op (op x1 x0) x3)) (op (op x0 (op (op x1 x0) x3)) (op x0 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op (op x1 x0) h))) (fun (h : M) => ⟨(op h (op h (op x0 x0))), (e9 x0 x1 h)⟩) (op (op x0 (op (op x1 x0) x3)) (op (op x0 (op (op x1 x0) x3)) (op x0 x0))) x3 (e9 x0 x1 (op x0 (op (op x1 x0) x3)))
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op x0 (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op x0 (op x1 x1))), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x1))) = (d2 x0 x1) := fun x0 x1 => ((e21 x0 x1).symm : (op x0 (op x0 (op x1 x1))) = (d2 x0 x1))
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d2 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e21 x2 x0)) : (op x0 (op (op x1 x0) (d2 x2 x0))) = (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0)))))).trans ((e9 x0 x1 x2) : (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0))))) = x2))
  have e24 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op (op x1 x0) x2)) x0) = x2 := fun x0 x1 x2 => (((e21 (op x0 (op (op x1 x0) x2)) x0) : (d2 (op x0 (op (op x1 x0) x2)) x0) = (op (op x0 (op (op x1 x0) x2)) (op (op x0 (op (op x1 x0) x2)) (op x0 x0)))).trans ((e20 x0 x1 x2) : (op (op x0 (op (op x1 x0) x2)) (op (op x0 (op (op x1 x0) x2)) (op x0 x0))) = x2))
  have e29 : ∀ (x0 x1 x3 : M), (op (op x1 x0) (d2 (op x0 x3) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x1 x0) (d2 h x0)), (e23 x0 x1 h)⟩) (op (op x1 x0) (d2 (op x0 x3) x0)) x3 (e23 x0 x1 (op x0 x3))
  have e30 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d2 (op x1 x2) x1)) = x2 := fun x0 x1 x2 => ((e29 x1 x0 x2) : (op (op x0 x1) (d2 (op x1 x2) x1)) = x2)
  have e38 : ∀ (x0 x1 x3 : M), (op x0 (op (op x1 x0) (d2 x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op x0 (op (op x1 x0) h)), (e24 x0 x1 h)⟩) (op x0 (op (op x1 x0) (d2 x3 x0))) x3 (e24 x0 x1 (d2 x3 x0))
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x1)) = (d3 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op x0 (op (op x1 x0) x1)) = (d3 x1 x0))
  have e42 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e39 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op x1 (op (op (d2 x0 x1) x1) (d2 x0 x1)))).trans ((e38 x1 (d2 x0 x1) x0) : (op x1 (op (op (d2 x0 x1) x1) (d2 x0 x1))) = x0))
  have e43 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (d2 (op x2 x0) x2) := fun x0 x1 x2 => (((e24 x2 x1 (d1 x0 (op x1 x2))).symm : (d1 x0 (op x1 x2)) = (d2 (op x2 (op (op x1 x2) (d1 x0 (op x1 x2)))) x2)).trans ((congrArg (fun (h : M) => (d2 (op x2 h) x2)) (e6 (op x1 x2) x0)) : (d2 (op x2 (op (op x1 x2) (d1 x0 (op x1 x2)))) x2) = (d2 (op x2 x0) x2)))
  have e60 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (d3 x0 x1) x1) := fun x0 x1 => (((e7 x1 (op (op x0 x1) x0)).symm : (op (op x0 x1) x0) = (d1 (op x1 (op (op x0 x1) x0)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e40 x1 x0)) : (d1 (op x1 (op (op x0 x1) x0)) x1) = (d1 (d3 x0 x1) x1)))
  have e71 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e24 x1 x3 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d2 (op x1 (op (op x3 x1) x2)) x1))).trans ((e30 x0 x1 (op (op x3 x1) x2)) : (op (op x0 x1) (d2 (op x1 (op (op x3 x1) x2)) x1)) = (op (op x3 x1) x2)))
  have e121 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (d1 x1 x2)) x3) = (op x1 x3) := fun x0 x1 x2 x3 => (((e71 x2 (d1 x1 x2) x3 x0).symm : (op (op x0 (d1 x1 x2)) x3) = (op (op x2 (d1 x1 x2)) x3)).trans ((congrArg (fun (h : M) => (op h x3)) (e6 x2 x1)) : (op (op x2 (d1 x1 x2)) x3) = (op x1 x3)))
  have e265 : ∀ (x0 x1 x2 x3 : M), (d2 (op x0 (d1 x1 x2)) x3) = (d2 x1 x3) := fun x0 x1 x2 x3 => (((((e22 (op x0 (d1 x1 x2)) x3).symm : (d2 (op x0 (d1 x1 x2)) x3) = (op (op x0 (d1 x1 x2)) (op (op x0 (d1 x1 x2)) (op x3 x3)))).trans ((e121 x0 x1 x2 (op (op x0 (d1 x1 x2)) (op x3 x3))) : (op (op x0 (d1 x1 x2)) (op (op x0 (d1 x1 x2)) (op x3 x3))) = (op x1 (op (op x0 (d1 x1 x2)) (op x3 x3))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e121 x0 x1 x2 (op x3 x3))) : (op x1 (op (op x0 (d1 x1 x2)) (op x3 x3))) = (op x1 (op x1 (op x3 x3))))).trans ((e22 x1 x3) : (op x1 (op x1 (op x3 x3))) = (d2 x1 x3)))
  have e333 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => ((((e42 (op x0 (d1 x1 x2)) x0).symm : (op x0 (d1 x1 x2)) = (d3 (d2 (op x0 (d1 x1 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e265 x0 x1 x2 x0)) : (d3 (d2 (op x0 (d1 x1 x2)) x0) x0) = (d3 (d2 x1 x0) x0))).trans ((e42 x1 x0) : (d3 (d2 x1 x0) x0) = x1))
  have e353 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x2) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e43 x2 x0 x1).symm) : (op x0 (d2 (op x1 x2) x1)) = (op x0 (d1 x2 (op x0 x1)))).trans ((e333 x0 x2 (op x0 x1)) : (op x0 (d1 x2 (op x0 x1))) = x2))
  have e388 : ∀ (x0 x1 x3 : M), (op x1 (op x0 (d2 x3 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (d2 h x1))) (fun (h : M) => ⟨(op x1 h), (e353 x0 x1 h)⟩) (op x1 (op x0 (d2 x3 x1))) x3 (e353 x0 x1 (op x0 (d2 x3 x1)))
  have e389 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d2 x2 x0))) = x2 := fun x0 x1 x2 => ((e388 x1 x0 x2) : (op x0 (op x1 (d2 x2 x0))) = x2)
  have e415 : ∀ (x0 x1 : M), (d2 x0 (d2 x1 x0)) = (op x0 x1) := fun x0 x1 => (((e22 x0 (d2 x1 x0)).symm : (d2 x0 (d2 x1 x0)) = (op x0 (op x0 (op (d2 x1 x0) (d2 x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e389 x0 (d2 x1 x0) x1)) : (op x0 (op x0 (op (d2 x1 x0) (d2 x1 x0)))) = (op x0 x1)))
  have e420 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e333 x1 (d3 (d2 x0 x1) x2) x2).symm : (d3 (d2 x0 x1) x2) = (op x1 (d1 (d3 (d2 x0 x1) x2) x2))).trans ((congrArg (fun (h : M) => (op x1 h)) (e60 (d2 x0 x1) x2).symm) : (op x1 (d1 (d3 (d2 x0 x1) x2) x2)) = (op x1 (op (op (d2 x0 x1) x2) (d2 x0 x1))))).trans ((e389 x1 (op (d2 x0 x1) x2) x0) : (op x1 (op (op (d2 x0 x1) x2) (d2 x0 x1))) = x0))
  have e577 : ∀ (x0 x1 x2 : M), (d3 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x2)) (e415 x0 x1).symm) : (d3 (op x0 x1) x2) = (d3 (d2 x0 (d2 x1 x0)) x2)).trans ((e420 x0 (d2 x1 x0) x2) : (d3 (d2 x0 (d2 x1 x0)) x2) = x0))
  have e589 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1)) (e333 x2 x0 x0).symm) : (d3 x0 x1) = (d3 (op x2 (d1 x0 x0)) x1)).trans ((e577 x2 (d1 x0 x0) x1) : (d3 (op x2 (d1 x0 x0)) x1) = x2))
  intro ua ub
  exact (e589 ua ua ua).symm.trans (e589 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x2) x1) (op x0 (op x0 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
