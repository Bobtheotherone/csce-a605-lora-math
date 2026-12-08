import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op x1 (op x0 x0)) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op x1 (op x0 x0)) x1) (op x2 x1))))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x2 x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 x3) (op (op (op x0 (op (op x0 x3) (op x0 x3))) x0) (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h (op (op (op x0 (op h h)) x0) (op x2 x0)))), (e2 x0 h x2)⟩) (op x0 (op (op x0 x3) (op (op (op x0 (op (op x0 x3) (op x0 x3))) x0) (op x2 x0)))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x0 (op (op (op x1 (op x0 x0)) x1) (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x0 (op (op (op x1 (op x0 x0)) x1) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x1 x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x1 x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op x0 x1) (op (op (op x0 (op (op x0 x1) (op x0 x1))) x0) (op (op x0 x1) x0))))).trans ((e3 x0 (op x0 x1) x1) : (op x0 (op (op x0 x1) (op (op (op x0 (op (op x0 x1) (op x0 x1))) x0) (op (op x0 x1) x0)))) = x1))
  have e9 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 x3)) (op (op (op x0 (op (op x0 (op x0 x3)) (op x0 (op x0 x3)))) x0) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op h (op (op (op x0 (op h h)) x0) (op x2 x0))), (e2 x0 h x2)⟩) (op (op x0 (op x0 x3)) (op (op (op x0 (op (op x0 (op x0 x3)) (op x0 (op x0 x3)))) x0) (op x2 x0))) x3 (e2 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op (op x1 (op x0 x0)) x1) (op x0 x1))) := ⟨fun x0 x1 => (op x0 (op (op (op x1 (op x0 x0)) x1) (op x0 x1))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (op (op (op x1 (op x0 x0)) x1) (op x0 x1))) = (d2 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op x0 (op (op (op x1 (op x0 x0)) x1) (op x0 x1))) = (d2 x0 x1))
  have e12 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x1 x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x1 x0))))) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e10 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) (op (op (op x0 (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) x0) (op (op x0 (op x0 x1)) x0)))).trans ((e9 x0 (op x0 (op x0 x1)) x1) : (op (op x0 (op x0 x1)) (op (op (op x0 (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) x0) (op (op x0 (op x0 x1)) x0))) = x1))
  have e23 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e7 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e12 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x0 x0)) x1) (op x2 x1))) = (d2 x0 x1) := fun x0 x1 x2 => (((e13 x1 (op x0 (op (op (op x1 (op x0 x0)) x1) (op x2 x1)))).symm : (op x0 (op (op (op x1 (op x0 x0)) x1) (op x2 x1))) = (d2 (op x1 (op x1 (op x0 (op (op (op x1 (op x0 x0)) x1) (op x2 x1))))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e2 x1 x0 x2)) : (d2 (op x1 (op x1 (op x0 (op (op (op x1 (op x0 x0)) x1) (op x2 x1))))) x1) = (d2 x0 x1)))
  have e27 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e6 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e13 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e35 : ∀ (x0 x1 : M), (op (op (op x0 (op x1 x1)) x0) (op x1 x0)) = (d1 (d2 x1 x0) x1) := fun x0 x1 => (((e7 x1 (op (op (op x0 (op x1 x1)) x0) (op x1 x0))).symm : (op (op (op x0 (op x1 x1)) x0) (op x1 x0)) = (d1 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x1 x0))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e11 x1 x0)) : (d1 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x1 x0))) x1) = (d1 (d2 x1 x0) x1)))
  have e39 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x1)) x0) (op x2 x0)) = (d1 (d2 x1 x0) x1) := fun x0 x1 x2 => (((e7 x1 (op (op (op x0 (op x1 x1)) x0) (op x2 x0))).symm : (op (op (op x0 (op x1 x1)) x0) (op x2 x0)) = (d1 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x2 x0))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e25 x1 x0 x2)) : (d1 (op x1 (op (op (op x0 (op x1 x1)) x0) (op x2 x0))) x1) = (d1 (d2 x1 x0) x1)))
  have e45 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x1) x0) (op (op x1 (op x0 x0)) x1)) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (op x1 (op x0 x0)) x1))) (e35 x1 x0).symm) : (d1 (d1 (d2 x0 x1) x0) (op (op x1 (op x0 x0)) x1)) = (d1 (op (op (op x1 (op x0 x0)) x1) (op x0 x1)) (op (op x1 (op x0 x0)) x1))).trans ((e7 (op (op x1 (op x0 x0)) x1) (op x0 x1)) : (d1 (op (op (op x1 (op x0 x0)) x1) (op x0 x1)) (op (op x1 (op x0 x0)) x1)) = (op x0 x1)))
  have e53 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d1 (d2 x2 x1) x2) (op (op x1 (op x2 x2)) x1)) := fun x0 x1 x2 => (((e7 (op (op x1 (op x2 x2)) x1) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op (op x1 (op x2 x2)) x1) (op x0 x1)) (op (op x1 (op x2 x2)) x1))).trans ((congrArg (fun (h : M) => (d1 h (op (op x1 (op x2 x2)) x1))) (e39 x1 x2 x0)) : (d1 (op (op (op x1 (op x2 x2)) x1) (op x0 x1)) (op (op x1 (op x2 x2)) x1)) = (d1 (d1 (d2 x2 x1) x2) (op (op x1 (op x2 x2)) x1))))
  have e65 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((e53 x0 x1 x2) : (op x0 x1) = (d1 (d1 (d2 x2 x1) x2) (op (op x1 (op x2 x2)) x1))).trans ((e45 x2 x1) : (d1 (d1 (d2 x2 x1) x2) (op (op x1 (op x2 x2)) x1)) = (op x2 x1)))
  have e66 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e65 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e6 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e68 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = (d1 x1 x2) := fun x0 x1 x2 => (((e65 x2 (d2 x1 x2) x0).symm : (op x0 (d2 x1 x2)) = (op x2 (d2 x1 x2))).trans ((e23 x2 x1) : (op x2 (d2 x1 x2)) = (d1 x1 x2)))
  have e69 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = (d1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e65 x2 x1 x0).symm) : (d2 (op x0 x1) x2) = (d2 (op x2 x1) x2)).trans ((e27 x2 x1) : (d2 (op x2 x1) x2) = (d1 x1 x2)))
  have e79 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 x0 x2) := fun x0 x1 x2 => (((e27 x2 (d1 x0 x1)).symm : (d1 (d1 x0 x1) x2) = (d2 (op x2 (d1 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e66 x2 x0 x1)) : (d2 (op x2 (d1 x0 x1)) x2) = (d2 x0 x2)))
  have e93 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d2 x1 x2)) x0) = x1 := fun x0 x1 x2 => (((((e39 (d2 x1 x2) x0 x0).symm : (d1 (d2 x0 (d2 x1 x2)) x0) = (op (op (op (d2 x1 x2) (op x0 x0)) (d2 x1 x2)) (op x0 (d2 x1 x2)))).trans ((congrArg (fun (h : M) => (op h (op x0 (d2 x1 x2)))) (e68 (op (d2 x1 x2) (op x0 x0)) x1 x2)) : (op (op (op (d2 x1 x2) (op x0 x0)) (d2 x1 x2)) (op x0 (d2 x1 x2))) = (op (d1 x1 x2) (op x0 (d2 x1 x2))))).trans ((congrArg (fun (h : M) => (op (d1 x1 x2) h)) (e68 x0 x1 x2)) : (op (d1 x1 x2) (op x0 (d2 x1 x2))) = (op (d1 x1 x2) (d1 x1 x2)))).trans ((e66 (d1 x1 x2) x1 x2) : (op (d1 x1 x2) (d1 x1 x2)) = x1))
  have e109 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x0)) = x2 := fun x0 x1 x2 => ((((e79 x0 (d2 x2 x0) (op x1 x0)).symm : (d2 x0 (op x1 x0)) = (d1 (d1 x0 (d2 x2 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e69 x1 x0 (d2 x2 x0)).symm) : (d1 (d1 x0 (d2 x2 x0)) (op x1 x0)) = (d1 (d2 (op x1 x0) (d2 x2 x0)) (op x1 x0)))).trans ((e93 (op x1 x0) x2 x0) : (d1 (d2 (op x1 x0) (d2 x2 x0)) (op x1 x0)) = x2))
  intro ua ub
  exact (e109 ua ua ua).symm.trans (e109 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op x1 (op x0 x0)) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
