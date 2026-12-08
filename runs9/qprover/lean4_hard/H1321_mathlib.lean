import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 (op x3 x0)) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 (op x3 x0)) (op x2 x1))))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x1 (op (op x2 (op x3 x1)) (op x2 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x1 (op (op x2 (op x3 x1)) (op x2 x0))))) = x1)
  have e7 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op x0 x4) (op (op x2 (op x3 (op x0 x4))) (op x2 x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h (op (op x2 (op x3 h)) (op x2 x0)))), (e4 x0 h x2 x3)⟩) (op x0 (op (op x0 x4) (op (op x2 (op x3 (op x0 x4))) (op x2 x0)))) x4 (e4 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x0 (op (op x0 (op x0 x0)) (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x0 (op (op x0 (op x0 x0)) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x1 (op (op x1 (op x1 x1)) (op x1 x0)))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x0 (op x1 (op (op x1 (op x1 x1)) (op x1 x0))))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op x0 x1) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x0))))).trans ((e7 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op x0 x1) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x0)))) = x1))
  have e12 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 x1) (op (op x2 (op x3 (op x0 x1))) (op x2 x0)))) = x1 := fun x0 x1 x2 x3 => ((e7 x0 x2 x3 x1) : (op x0 (op (op x0 x1) (op (op x2 (op x3 (op x0 x1))) (op x2 x0)))) = x1)
  have e13 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x0 x4)) (op (op x2 (op x3 (op x0 (op x0 x4)))) (op x2 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op h (op (op x2 (op x3 h)) (op x2 x0))), (e4 x0 h x2 x3)⟩) (op (op x0 (op x0 x4)) (op (op x2 (op x3 (op x0 (op x0 x4)))) (op x2 x0))) x4 (e4 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 (op x0 x0)) (op x0 x1))) := ⟨fun x0 x1 => (op x0 (op (op x0 (op x0 x0)) (op x0 x1))), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op x0 (op (op x0 (op x0 x0)) (op x0 x1))) = (d2 x0 x1) := fun x0 x1 => ((e14 x0 x1).symm : (op x0 (op (op x0 (op x0 x0)) (op x0 x1))) = (d2 x0 x1))
  have e17 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e14 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) x0)))).trans ((e13 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) x0))) = x1))
  have e35 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x2 x0)) (op x1 x3))) = (d2 x0 x3) := fun x0 x1 x2 x3 => (((e17 x3 (op x0 (op (op x1 (op x2 x0)) (op x1 x3)))).symm : (op x0 (op (op x1 (op x2 x0)) (op x1 x3))) = (d2 (op x3 (op x3 (op x0 (op (op x1 (op x2 x0)) (op x1 x3))))) x3)).trans ((congrArg (fun (h : M) => (d2 h x3)) (e4 x3 x0 x1 x2)) : (d2 (op x3 (op x3 (op x0 (op (op x1 (op x2 x0)) (op x1 x3))))) x3) = (d2 x0 x3)))
  have e37 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e10 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e17 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e66 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) (op (d2 x0 x1) (op x0 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x1) (op h (op x0 x0))))) (e15 x0 x1).symm) : (op x0 (op (op x0 x1) (op (d2 x0 x1) (op x0 x0)))) = (op x0 (op (op x0 x1) (op (op x0 (op (op x0 (op x0 x0)) (op x0 x1))) (op x0 x0))))).trans ((e12 x0 x1 x0 (op x0 (op x0 x0))) : (op x0 (op (op x0 x1) (op (op x0 (op (op x0 (op x0 x0)) (op x0 x1))) (op x0 x0)))) = x1))
  have e76 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x2 x0)) x3)) = (d2 x0 (d1 x3 x1)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x2 x0)) h))) (e10 x1 x3).symm) : (op x0 (op (op x1 (op x2 x0)) x3)) = (op x0 (op (op x1 (op x2 x0)) (op x1 (d1 x3 x1))))).trans ((e35 x0 x1 x2 (d1 x3 x1)) : (op x0 (op (op x1 (op x2 x0)) (op x1 (d1 x3 x1)))) = (d2 x0 (d1 x3 x1))))
  have e77 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 x0 x1) x0) = (op (op x2 (op x3 x0)) (op x2 x1)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0)) (e35 x0 x2 x3 x1).symm) : (d1 (d2 x0 x1) x0) = (d1 (op x0 (op (op x2 (op x3 x0)) (op x2 x1))) x0)).trans ((e11 x0 (op (op x2 (op x3 x0)) (op x2 x1))) : (d1 (op x0 (op (op x2 (op x3 x0)) (op x2 x1))) x0) = (op (op x2 (op x3 x0)) (op x2 x1))))
  have e104 : ∀ (x0 x2 : M), (op (op x0 (op x0 x2)) (op (d2 x0 (op x0 x2)) (op x0 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 h) (op (d2 x0 h) (op x0 x0))), (e66 x0 h)⟩) (op (op x0 (op x0 x2)) (op (d2 x0 (op x0 x2)) (op x0 x0))) x2 (e66 x0 (op x0 x2))
  have e105 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (op (d2 x0 (op x0 x1)) (op x0 x0))) = x1 := fun x0 x1 => ((e104 x0 x1) : (op (op x0 (op x0 x1)) (op (d2 x0 (op x0 x1)) (op x0 x0))) = x1)
  have e172 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (d1 (d2 (op x2 x2) x1) (op x2 x2)) := fun x0 x1 x2 => ((((e76 x0 x2 x2 x1).symm : (d2 x0 (d1 x1 x2)) = (op x0 (op (op x2 (op x2 x0)) x1))).trans ((congrArg (fun (h : M) => (op h (op (op x2 (op x2 x0)) x1))) (e105 x2 x0).symm) : (op x0 (op (op x2 (op x2 x0)) x1)) = (op (op (op x2 (op x2 x0)) (op (d2 x2 (op x2 x0)) (op x2 x2))) (op (op x2 (op x2 x0)) x1)))).trans ((e77 (op x2 x2) x1 (op x2 (op x2 x0)) (d2 x2 (op x2 x0))).symm : (op (op (op x2 (op x2 x0)) (op (d2 x2 (op x2 x0)) (op x2 x2))) (op (op x2 (op x2 x0)) x1)) = (d1 (d2 (op x2 x2) x1) (op x2 x2))))
  have e391 : ∀ (x0 x1 : M), (d2 x0 (d1 x1 x1)) = (d1 (d1 x1 x1) (op x1 x1)) := fun x0 x1 => (((e172 x0 x1 x1) : (d2 x0 (d1 x1 x1)) = (d1 (d2 (op x1 x1) x1) (op x1 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e37 x1 x1)) : (d1 (d2 (op x1 x1) x1) (op x1 x1)) = (d1 (d1 x1 x1) (op x1 x1))))
  have e421 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x1)) = (d1 (d1 x1 x1) (op x1 x1)) := fun x0 x1 => (((e37 (d1 x1 x1) x0).symm : (d1 x0 (d1 x1 x1)) = (d2 (op (d1 x1 x1) x0) (d1 x1 x1))).trans ((e391 (op (d1 x1 x1) x0) x1) : (d2 (op (d1 x1 x1) x0) (d1 x1 x1)) = (d1 (d1 x1 x1) (op x1 x1))))
  have e449 : ∀ (x0 x1 : M), (op (d1 x0 x0) (d1 (d1 x0 x0) (op x0 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 x0) h)) (e421 x1 x0).symm) : (op (d1 x0 x0) (d1 (d1 x0 x0) (op x0 x0))) = (op (d1 x0 x0) (d1 x1 (d1 x0 x0)))).trans ((e10 (d1 x0 x0) x1) : (op (d1 x0 x0) (d1 x1 (d1 x0 x0))) = x1))
  intro ua ub
  exact (e449 ua ua).symm.trans (e449 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 (op x3 x0)) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
