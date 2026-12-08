import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 x2)) (op x2 x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 x2)) (op x2 x0)) x2) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) x1) = x2)
  have e7 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) x0) (op (op x3 x1) x1)) (op x1 (op x3 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x0) (op h x1)) (op x1 h)), (e4 x0 x1 h)⟩) (op (op (op (op x0 x1) x0) (op (op x3 x1) x1)) (op x1 (op x3 x1))) x3 (e4 x0 x1 (op x3 x1))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x0 x1) x0) (op x0 x1)) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op (op x0 x1) x0) (op x0 x1)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x0) (op x0 x1)) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op (op (op x0 x1) x0) (op x0 x1)) (op x1 x0)) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x0 x1) x0) (op x0 x1)) (op x1 x0)) x1)).trans ((e4 x0 x1 x0) : (op (op (op (op (op x0 x1) x0) (op x0 x1)) (op x1 x0)) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op (op x0 x1) x1) (op x0 x1)) (op (op x0 x1) x1)) (op x1 (op x0 x1)))).trans ((e7 (op x0 x1) x1 x0) : (op (op (op (op (op x0 x1) x1) (op x0 x1)) (op (op x0 x1) x1)) (op x1 (op x0 x1))) = x0))
  have e21 : ∀ (x0 x1 : M), (op (op (d1 x0 x1) (op x0 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x0 x1)) x0)) (e9 x0 x1).symm) : (op (op (d1 x0 x1) (op x0 x1)) x0) = (op (op (op (op (op (op x0 x1) x0) (op x0 x1)) (op x1 x0)) (op x0 x1)) x0)).trans ((e4 (op x0 x1) x0 x1) : (op (op (op (op (op (op x0 x1) x0) (op x0 x1)) (op x1 x0)) (op x0 x1)) x0) = x1))
  have e27 : ∀ (x0 x2 : M), (op (d1 x0 (op x2 x0)) (op x0 (op x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (d1 x0 h) (op x0 h)), (e21 x0 h)⟩) (op (d1 x0 (op x2 x0)) (op x0 (op x2 x0))) x2 (e21 x0 (op x2 x0))
  have e28 : ∀ (x0 x1 : M), (op (d1 x0 (op x1 x0)) (op x0 (op x1 x0))) = x1 := fun x0 x1 => ((e27 x0 x1) : (op (d1 x0 (op x1 x0)) (op x0 (op x1 x0))) = x1)
  have e35 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x0 x1)) = (d1 x1 x0) := fun x0 x1 => (((e11 (op (d1 x0 x1) (op x0 x1)) x0).symm : (op (d1 x0 x1) (op x0 x1)) = (d1 (op (op (d1 x0 x1) (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e21 x0 x1)) : (d1 (op (op (d1 x0 x1) (op x0 x1)) x0) x0) = (d1 x1 x0)))
  have e44 : ∀ (x0 x1 : M), (d1 x0 (op x1 (op x0 x1))) = (d1 x1 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 (op x0 x1)))) (e28 x1 x0).symm) : (d1 x0 (op x1 (op x0 x1))) = (d1 (op (d1 x1 (op x0 x1)) (op x1 (op x0 x1))) (op x1 (op x0 x1)))).trans ((e11 (d1 x1 (op x0 x1)) (op x1 (op x0 x1))) : (d1 (op (d1 x1 (op x0 x1)) (op x1 (op x0 x1))) (op x1 (op x0 x1))) = (d1 x1 (op x0 x1))))
  have e55 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e35 x1 x0).symm) : (d1 (d1 x0 x1) (op x1 x0)) = (d1 (op (d1 x1 x0) (op x1 x0)) (op x1 x0))).trans ((e11 (d1 x1 x0) (op x1 x0)) : (d1 (op (d1 x1 x0) (op x1 x0)) (op x1 x0)) = (d1 x1 x0)))
  have e97 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x2 x1)) = (d1 x1 x2) := fun x0 x1 x2 => (((((e11 (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)).symm : (op (op (op x0 x1) x0) (op x2 x1)) = (d1 (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) (op x1 x2))).trans ((congrArg (fun (h : M) => (d1 (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) (op x1 h))) (e4 x0 x1 x2).symm) : (d1 (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) (op x1 x2)) = (d1 (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) (op x1 (op (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) x1))))).trans ((e44 (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) x1) : (d1 (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) (op x1 (op (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) x1))) = (d1 x1 (op (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) x1)))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e4 x0 x1 x2)) : (d1 x1 (op (op (op (op (op x0 x1) x0) (op x2 x1)) (op x1 x2)) x1)) = (d1 x1 x2)))
  have e128 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (op (op x2 x1) x2) := fun x0 x1 x2 => ((((e55 x1 x0).symm : (d1 x0 x1) = (d1 (d1 x1 x0) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e97 x2 x1 x0).symm) : (d1 (d1 x1 x0) (op x0 x1)) = (d1 (op (op (op x2 x1) x2) (op x0 x1)) (op x0 x1)))).trans ((e11 (op (op x2 x1) x2) (op x0 x1)) : (d1 (op (op (op x2 x1) x2) (op x0 x1)) (op x0 x1)) = (op (op x2 x1) x2)))
  have e146 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e128 x2 x1 x0).symm) : (op (op (op x0 x1) x0) x1) = (op (d1 x2 x1) x1)).trans ((e10 x2 x1) : (op (d1 x2 x1) x1) = x2))
  intro ua ub
  exact (e146 ua ua ua).symm.trans (e146 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 x2)) (op x2 x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
