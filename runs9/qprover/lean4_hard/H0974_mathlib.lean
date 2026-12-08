import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1))))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x0 x0)) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x0 x0)) (op x2 x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op x0 x3) x0) (op (op (op x0 x3) (op x0 x0)) (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op h x0) (op (op h (op x0 x0)) (op x2 x0)))), (e2 x0 h x2)⟩) (op x0 (op (op (op x0 x3) x0) (op (op (op x0 x3) (op x0 x0)) (op x2 x0)))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x0 x0)) (op x1 x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x0 x0)) (op x1 x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op x0 x1) x0) (op (op (op x0 x1) (op x0 x0)) (op (op x0 x1) x0))))).trans ((e3 x0 (op x0 x1) x1) : (op x0 (op (op (op x0 x1) x0) (op (op (op x0 x1) (op x0 x0)) (op (op x0 x1) x0)))) = x1))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x0 x3)) x0) (op (op (op x0 (op x0 x3)) (op x0 x0)) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op h x0) (op (op h (op x0 x0)) (op x2 x0))), (e2 x0 h x2)⟩) (op (op (op x0 (op x0 x3)) x0) (op (op (op x0 (op x0 x3)) (op x0 x0)) (op x2 x0))) x3 (e2 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1))) = (d2 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1))) = (d2 x0 x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e10 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op (op x0 (op x0 x1)) x0) (op (op (op x0 (op x0 x1)) (op x0 x0)) (op (op x0 (op x0 x1)) x0)))).trans ((e9 x0 (op x0 (op x0 x1)) x1) : (op (op (op x0 (op x0 x1)) x0) (op (op (op x0 (op x0 x1)) (op x0 x0)) (op (op x0 (op x0 x1)) x0))) = x1))
  have e27 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1))) = (d2 x0 x1) := fun x0 x1 x2 => (((e13 x1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1)))).symm : (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1))) = (d2 (op x1 (op x1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1))))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e2 x1 x0 x2)) : (d2 (op x1 (op x1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1))))) x1) = (d2 x0 x1)))
  have e29 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e6 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e13 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e39 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (op x0 x1)) = (d1 (d2 x0 x1) (op x0 x1)) := fun x0 x1 => (((e7 (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1))).symm : (op (op x0 (op x1 x1)) (op x0 x1)) = (d1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1))) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e11 x0 x1)) : (d1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1))) (op x0 x1)) = (d1 (d2 x0 x1) (op x0 x1))))
  have e52 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x0 x1)) = (op (op x0 (op x1 x1)) (op x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e27 x0 x1 x2).symm) : (d1 (d2 x0 x1) (op x0 x1)) = (d1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1))) (op x0 x1))).trans ((e7 (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1))) : (d1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1))) (op x0 x1)) = (op (op x0 (op x1 x1)) (op x2 x1))))
  have e57 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x1) (op x0 x1)) (op x0 (op x1 x1))) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 (op x1 x1)))) (e39 x0 x1).symm) : (d1 (d1 (d2 x0 x1) (op x0 x1)) (op x0 (op x1 x1))) = (d1 (op (op x0 (op x1 x1)) (op x0 x1)) (op x0 (op x1 x1)))).trans ((e7 (op x0 (op x1 x1)) (op x0 x1)) : (d1 (op (op x0 (op x1 x1)) (op x0 x1)) (op x0 (op x1 x1))) = (op x0 x1)))
  have e86 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e7 (op x2 (op x1 x1)) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x2 (op x1 x1)) (op x0 x1)) (op x2 (op x1 x1)))).trans ((congrArg (fun (h : M) => (d1 h (op x2 (op x1 x1)))) (e52 x2 x1 x0).symm) : (d1 (op (op x2 (op x1 x1)) (op x0 x1)) (op x2 (op x1 x1))) = (d1 (d1 (d2 x2 x1) (op x2 x1)) (op x2 (op x1 x1))))).trans ((e57 x2 x1) : (d1 (d1 (d2 x2 x1) (op x2 x1)) (op x2 (op x1 x1))) = (op x2 x1)))
  have e89 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e86 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e6 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e90 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e86 x2 x1 x0).symm) : (d1 (op x0 x1) x2) = (d1 (op x2 x1) x2)).trans ((e7 x2 x1) : (d1 (op x2 x1) x2) = x1))
  have e92 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = (d1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e86 x2 x1 x0).symm) : (d2 (op x0 x1) x2) = (d2 (op x2 x1) x2)).trans ((e29 x2 x1) : (d2 (op x2 x1) x2) = (d1 x1 x2)))
  have e126 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d2 (d2 x2 x1) x3) := fun x0 x1 x2 x3 => ((((e90 (op x2 (op x1 x1)) (op x0 x1) x3).symm : (op x0 x1) = (d1 (op (op x2 (op x1 x1)) (op x0 x1)) x3)).trans ((e92 (op x2 x1) (op (op x2 (op x1 x1)) (op x0 x1)) x3).symm : (d1 (op (op x2 (op x1 x1)) (op x0 x1)) x3) = (d2 (op (op x2 x1) (op (op x2 (op x1 x1)) (op x0 x1))) x3))).trans ((congrArg (fun (h : M) => (d2 h x3)) (e27 x2 x1 x0)) : (d2 (op (op x2 x1) (op (op x2 (op x1 x1)) (op x0 x1))) x3) = (d2 (d2 x2 x1) x3)))
  have e158 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d1 x2 x3) := fun x0 x1 x2 x3 => ((((e126 x0 x1 (d2 x0 x2) x3) : (op x0 x1) = (d2 (d2 (d2 x0 x2) x1) x3)).trans ((congrArg (fun (h : M) => (d2 h x3)) (e126 x0 x2 x0 x1).symm) : (d2 (d2 (d2 x0 x2) x1) x3) = (d2 (op x0 x2) x3))).trans ((e92 x0 x2 x3) : (d2 (op x0 x2) x3) = (d1 x2 x3)))
  have e168 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => ((((e27 x0 x1 x0).symm : (d2 x0 x1) = (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) h)) (e158 (op x0 (op x1 x1)) (op x0 x1) x2 x0)) : (op (op x0 x1) (op (op x0 (op x1 x1)) (op x0 x1))) = (op (op x0 x1) (d1 x2 x0)))).trans ((e89 (op x0 x1) x2 x0) : (op (op x0 x1) (d1 x2 x0)) = x2))
  intro ua ub
  exact (e168 ua ua ua).symm.trans (e168 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 (op x1 x1)) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
