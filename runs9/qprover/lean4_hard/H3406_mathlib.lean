import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op x2 (op (op x0 x0) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op x2 (op (op x0 x0) x1))))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 (op (op x1 x1) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 (op (op x1 x1) x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op x0 x0) x3) x0) (op x2 (op (op (op (op x0 x0) x3) (op (op x0 x0) x3)) x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (op h x0) (op x2 (op (op h h) x0)))), (e2 x0 h x2)⟩) (op x0 (op (op (op (op x0 x0) x3) x0) (op x2 (op (op (op (op x0 x0) x3) (op (op x0 x0) x3)) x0)))) x3 (e2 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) (op x0 (op (op x0 x0) x1)))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op x0 (op (op x0 x0) x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e4 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op x0 (op (op x1 x0) (op x1 (op (op x1 x1) x0)))))).trans ((e2 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op x1 x0) (op x1 (op (op x1 x1) x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e4 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op x0 (op (op (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0))))).trans ((e3 x0 (op (op x0 x0) x1) x1) : (op x0 (op (op (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0)))) = x1))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) (op x0 x3)) x0) (op x2 (op (op (op (op x0 x0) (op x0 x3)) (op (op x0 x0) (op x0 x3))) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op x0 h))) (fun (h : M) => ⟨(op (op h x0) (op x2 (op (op h h) x0))), (e2 x0 h x2)⟩) (op (op (op (op x0 x0) (op x0 x3)) x0) (op x2 (op (op (op (op x0 x0) (op x0 x3)) (op (op x0 x0) (op x0 x3))) x0))) x3 (e2 x0 (op (op x0 x0) (op x0 x3)) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op x0 (op (op x0 x0) x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 (op (op x0 x0) x1))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 (op (op x0 x0) x1))) = (d2 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op (op x0 x1) (op x0 (op (op x0 x0) x1))) = (d2 x0 x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) (op x0 x1)) x0) : (d2 (op (op x0 x0) (op x0 x1)) x0) = (op (op (op (op x0 x0) (op x0 x1)) x0) (op (op (op x0 x0) (op x0 x1)) (op (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1))) x0)))).trans ((e9 x0 (op (op x0 x0) (op x0 x1)) x1) : (op (op (op (op x0 x0) (op x0 x1)) x0) (op (op (op x0 x0) (op x0 x1)) (op (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1))) x0))) = x1))
  have e27 : ∀ (x0 x2 : M), (op (op x0 x0) (op x0 (d2 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op x0 h)), (e13 x0 h)⟩) (op (op x0 x0) (op x0 (d2 x2 x0))) x2 (e13 x0 (d2 x2 x0))
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e28 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d3 x1 x0))
  have e30 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e28 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e13 x1 x0) : (d2 (op (op x1 x1) (op x1 x0)) x1) = x0))
  have e31 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e28 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op x1 x1) (op x1 (d2 x0 x1)))).trans ((e27 x1 x0) : (op (op x1 x1) (op x1 (d2 x0 x1))) = x0))
  have e32 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (op (op x0 x0) x1))) = (d2 x0 x1) := fun x0 x1 x2 => (((e13 x1 (op (op x0 x1) (op x2 (op (op x0 x0) x1)))).symm : (op (op x0 x1) (op x2 (op (op x0 x0) x1))) = (d2 (op (op x1 x1) (op x1 (op (op x0 x1) (op x2 (op (op x0 x0) x1))))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e2 x1 x0 x2)) : (d2 (op (op x1 x1) (op x1 (op (op x0 x1) (op x2 (op (op x0 x0) x1))))) x1) = (d2 x0 x1)))
  have e50 : ∀ (x0 : M), (d3 (op (op x0 x0) x0) x0) = (d2 x0 x0) := fun x0 => (((e29 x0 (op (op x0 x0) x0)).symm : (d3 (op (op x0 x0) x0) x0) = (op (op x0 x0) (op x0 (op (op x0 x0) x0)))).trans ((e11 x0 x0) : (op (op x0 x0) (op x0 (op (op x0 x0) x0))) = (d2 x0 x0)))
  have e70 : ∀ (x0 : M), (op (op x0 x0) x0) = (d2 (d2 x0 x0) x0) := fun x0 => (((e30 (op (op x0 x0) x0) x0).symm : (op (op x0 x0) x0) = (d2 (d3 (op (op x0 x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e50 x0)) : (d2 (d3 (op (op x0 x0) x0) x0) x0) = (d2 (d2 x0 x0) x0)))
  have e82 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0)) (op x2 x1)) = (d2 x0 (d1 x1 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (d1 x1 x0)) (op x2 h))) (e6 x0 x1).symm) : (op (op x0 (d1 x1 x0)) (op x2 x1)) = (op (op x0 (d1 x1 x0)) (op x2 (op (op x0 x0) (d1 x1 x0))))).trans ((e32 x0 (d1 x1 x0) x2) : (op (op x0 (d1 x1 x0)) (op x2 (op (op x0 x0) (d1 x1 x0)))) = (d2 x0 (d1 x1 x0))))
  have e83 : ∀ (x0 x1 : M), (op x0 (d2 (d2 x1 x1) x1)) = (d1 (d2 x1 x1) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e70 x1).symm) : (op x0 (d2 (d2 x1 x1) x1)) = (op x0 (op (op x1 x1) x1))).trans ((e7 x1 (op x0 (op (op x1 x1) x1))).symm : (op x0 (op (op x1 x1) x1)) = (d1 (op (op x1 x1) (op x0 (op (op x1 x1) x1))) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e32 x1 x1 x0)) : (d1 (op (op x1 x1) (op x0 (op (op x1 x1) x1))) x1) = (d1 (d2 x1 x1) x1)))
  have e85 : ∀ (x0 x1 : M), (op (op x0 x1) (d3 x1 (op x0 x0))) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e29 (op x0 x0) x1).symm) : (op (op x0 x1) (d3 x1 (op x0 x0))) = (op (op x0 x1) (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) x1)))).trans ((e32 x0 x1 (op (op x0 x0) (op x0 x0))) : (op (op x0 x1) (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) x1))) = (d2 x0 x1)))
  have e99 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x0) x0) x1) = (d2 (d2 x0 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e83 (op x1 x1) x0).symm) : (d1 (d1 (d2 x0 x0) x0) x1) = (d1 (op (op x1 x1) (d2 (d2 x0 x0) x0)) x1)).trans ((e7 x1 (d2 (d2 x0 x0) x0)) : (d1 (op (op x1 x1) (d2 (d2 x0 x0) x0)) x1) = (d2 (d2 x0 x0) x0)))
  have e114 : ∀ (x0 : M), (d1 (d2 x0 x0) x0) = (d3 x0 (op x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e85 x0 x0).symm) : (d1 (d2 x0 x0) x0) = (d1 (op (op x0 x0) (d3 x0 (op x0 x0))) x0)).trans ((e7 x0 (d3 x0 (op x0 x0))) : (d1 (op (op x0 x0) (d3 x0 (op x0 x0))) x0) = (d3 x0 (op x0 x0))))
  have e132 : ∀ (x0 x1 : M), (d1 (d3 x0 (op x0 x0)) x1) = (d2 (d2 x0 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e114 x0).symm) : (d1 (d3 x0 (op x0 x0)) x1) = (d1 (d1 (d2 x0 x0) x0) x1)).trans ((e99 x0 x1) : (d1 (d1 (d2 x0 x0) x0) x1) = (d2 (d2 x0 x0) x0)))
  have e235 : ∀ (x0 x1 : M), (d2 x0 (d1 x1 x0)) = (d3 x1 (op x1 x1)) := fun x0 x1 => (((((e82 x0 x1 (op x1 x1)).symm : (d2 x0 (d1 x1 x0)) = (op (op x0 (d1 x1 x0)) (op (op x1 x1) x1))).trans ((congrArg (fun (h : M) => (op (op x0 (d1 x1 x0)) h)) (e70 x1)) : (op (op x0 (d1 x1 x0)) (op (op x1 x1) x1)) = (op (op x0 (d1 x1 x0)) (d2 (d2 x1 x1) x1)))).trans ((e83 (op x0 (d1 x1 x0)) x1) : (op (op x0 (d1 x1 x0)) (d2 (d2 x1 x1) x1)) = (d1 (d2 x1 x1) x1))).trans ((e114 x1) : (d1 (d2 x1 x1) x1) = (d3 x1 (op x1 x1))))
  have e250 : ∀ (x0 x1 : M), (d3 (d3 x0 (op x0 x0)) (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d1 x0 x1))) (e235 x1 x0).symm) : (d3 (d3 x0 (op x0 x0)) (d1 x0 x1)) = (d3 (d2 x1 (d1 x0 x1)) (d1 x0 x1))).trans ((e31 x1 (d1 x0 x1)) : (d3 (d2 x1 (d1 x0 x1)) (d1 x0 x1)) = x1))
  have e285 : ∀ (x0 x1 : M), (d3 (d3 (d3 x0 (op x0 x0)) (op (d3 x0 (op x0 x0)) (d3 x0 (op x0 x0)))) (d2 (d2 x0 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d3 (d3 x0 (op x0 x0)) (op (d3 x0 (op x0 x0)) (d3 x0 (op x0 x0)))) h)) (e132 x0 x1).symm) : (d3 (d3 (d3 x0 (op x0 x0)) (op (d3 x0 (op x0 x0)) (d3 x0 (op x0 x0)))) (d2 (d2 x0 x0) x0)) = (d3 (d3 (d3 x0 (op x0 x0)) (op (d3 x0 (op x0 x0)) (d3 x0 (op x0 x0)))) (d1 (d3 x0 (op x0 x0)) x1))).trans ((e250 (d3 x0 (op x0 x0)) x1) : (d3 (d3 (d3 x0 (op x0 x0)) (op (d3 x0 (op x0 x0)) (d3 x0 (op x0 x0)))) (d1 (d3 x0 (op x0 x0)) x1)) = x1))
  intro ua ub
  exact (e285 ua ua).symm.trans (e285 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op x2 (op (op x0 x0) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
