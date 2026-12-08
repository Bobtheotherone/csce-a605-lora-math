import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x0 x3)) (op x1 (op x1 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x0 x3)) (op x1 (op x1 x0))) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))) x0) x0) = x2)
  have e7 : ∀ (x0 x1 x3 x4 : M), (op (op (op (op x0 x1) (op (op x4 x0) x3)) (op x0 (op x0 (op x4 x0)))) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) (op h x3)) (op x0 (op x0 h))) x0), (e4 x0 x1 h x3)⟩) (op (op (op (op x0 x1) (op (op x4 x0) x3)) (op x0 (op x0 (op x4 x0)))) x0) x4 (e4 x0 x1 (op x4 x0) x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) (op x0 x0)) (op x1 (op x1 x0))) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x0 x0)) (op x1 (op x1 x0))) x1), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) (op x0 x0)) (op x1 (op x1 x0))) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op (op (op x1 x0) (op x0 x0)) (op x1 (op x1 x0))) x1) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op x1 (op x1 (op x0 x1)))) x1)).trans ((e7 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op x1 (op x1 (op x0 x1)))) x1) = x0))
  have e13 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 x1) (op (op (op x4 x0) x0) x3)) (op x0 (op x0 (op (op x4 x0) x0)))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 x1) (op h x3)) (op x0 (op x0 h))), (e4 x0 x1 h x3)⟩) (op (op (op x0 x1) (op (op (op x4 x0) x0) x3)) (op x0 (op x0 (op (op x4 x0) x0)))) x4 (e4 x0 x1 (op (op x4 x0) x0) x3)
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) (op x0 x0)) (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op (op (op x1 x0) (op x0 x0)) (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x1 x1)) (op x0 (op x0 x1))) = (d2 x1 x0) := fun x0 x1 => ((e14 x1 x0).symm : (op (op (op x0 x1) (op x1 x1)) (op x0 (op x0 x1))) = (d2 x1 x0))
  have e16 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e14 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op x1 x0) (op x0 x0)) (op x1 (op x1 x0))) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op (op (op x1 x0) (op x0 x0)) (op x1 (op x1 x0))) x1) x1) = x0))
  have e17 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e14 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op x1 (op x1 (op (op x0 x1) x1))))).trans ((e13 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op x1 (op x1 (op (op x0 x1) x1)))) = x0))
  have e32 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e11 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e16 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e34 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))) = (d2 x2 x0) := fun x0 x1 x2 x3 => (((e17 (op (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))) x0).symm : (op (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))) = (d2 (op (op (op (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e4 x0 x1 x2 x3)) : (d2 (op (op (op (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))) x0) x0) x0) = (d2 x2 x0)))
  have e52 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d1 (d2 x1 x0) (op x0 (op x0 x1))) := fun x0 x1 => (((e11 (op (op x0 x1) (op x1 x1)) (op x0 (op x0 x1))).symm : (op (op x0 x1) (op x1 x1)) = (d1 (op (op (op x0 x1) (op x1 x1)) (op x0 (op x0 x1))) (op x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h (op x0 (op x0 x1)))) (e15 x0 x1)) : (d1 (op (op (op x0 x1) (op x1 x1)) (op x0 (op x0 x1))) (op x0 (op x0 x1))) = (d1 (d2 x1 x0) (op x0 (op x0 x1)))))
  have e69 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op x2 x3)) = (d1 (d2 x2 x0) (op x0 (op x0 x2))) := fun x0 x1 x2 x3 => (((e11 (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))).symm : (op (op x0 x1) (op x2 x3)) = (d1 (op (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))) (op x0 (op x0 x2)))).trans ((congrArg (fun (h : M) => (d1 h (op x0 (op x0 x2)))) (e34 x0 x1 x2 x3)) : (d1 (op (op (op x0 x1) (op x2 x3)) (op x0 (op x0 x2))) (op x0 (op x0 x2))) = (d1 (d2 x2 x0) (op x0 (op x0 x2)))))
  have e117 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (op (op (op x1 x2) x1) (op x1 x1)) := fun x0 x1 x2 => ((((e34 x1 x2 x0 x0).symm : (d2 x0 x1) = (op (op (op x1 x2) (op x0 x0)) (op x1 (op x1 x0)))).trans ((e69 (op x1 x2) (op x0 x0) x1 (op x1 x0)) : (op (op (op x1 x2) (op x0 x0)) (op x1 (op x1 x0))) = (d1 (d2 x1 (op x1 x2)) (op (op x1 x2) (op (op x1 x2) x1))))).trans ((e52 (op x1 x2) x1).symm : (d1 (d2 x1 (op x1 x2)) (op (op x1 x2) (op (op x1 x2) x1))) = (op (op (op x1 x2) x1) (op x1 x1))))
  have e153 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d1 (d2 x2 x0) (op x0 x0)) := fun x0 x1 x2 => (((e11 (op (op x0 x1) x0) (op x0 x0)).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e117 x2 x0 x1).symm) : (d1 (op (op (op x0 x1) x0) (op x0 x0)) (op x0 x0)) = (d1 (d2 x2 x0) (op x0 x0))))
  have e201 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => ((((e10 (d2 x0 x1) (op x1 x1)).symm : (d2 x0 x1) = (op (d1 (d2 x0 x1) (op x1 x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (op h (op x1 x1))) (e153 x1 x0 x0).symm) : (op (d1 (d2 x0 x1) (op x1 x1)) (op x1 x1)) = (op (op (op x1 x0) x1) (op x1 x1)))).trans ((e117 x2 x1 x0).symm : (op (op (op x1 x0) x1) (op x1 x1)) = (d2 x2 x1)))
  have e203 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e32 x0 x1).symm : (d1 x0 x1) = (op (d2 x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e201 x2 x1 x0).symm) : (op (d2 x0 x1) x1) = (op (d2 x2 x1) x1))).trans ((e32 x2 x1) : (op (d2 x2 x1) x1) = (d1 x2 x1)))
  have e209 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e10 x0 x0).symm : x0 = (op (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e203 x1 x0 x0).symm) : (op (d1 x0 x0) x0) = (op (d1 x1 x0) x0))).trans ((e10 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e209 ua ua).symm.trans (e209 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x0 x3)) (op x1 (op x1 x0))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
