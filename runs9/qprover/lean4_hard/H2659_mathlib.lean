import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x1) (op x1 (op x1 x3))) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x1) (op x1 (op x1 x3))) x0) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x3) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x3) x0) x0) = x3)
  have e7 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) (op x4 x0)) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) h) x0), (e4 x0 x1 x2 h)⟩) (op (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) (op x4 x0)) x0) x4 (e4 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op (op x1 x0) x1) (op x1 (op x1 x0))) x0) x1) := ⟨fun x0 x1 => (op (op (op (op (op x1 x0) x1) (op x1 (op x1 x0))) x0) x1), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op (op x1 x0) x1) (op x1 (op x1 x0))) x0) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op (op (op (op x1 x0) x1) (op x1 (op x1 x0))) x0) x1) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op (op x1 (op x0 x1)) x1) (op x1 (op x1 (op x0 x1)))) (op x0 x1)) x1)).trans ((e7 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op (op x1 (op x0 x1)) x1) (op x1 (op x1 (op x0 x1)))) (op x0 x1)) x1) = x0))
  have e13 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) (op (op x4 x0) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) h), (e4 x0 x1 x2 h)⟩) (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) (op (op x4 x0) x0)) x4 (e4 x0 x1 x2 (op (op x4 x0) x0))
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) x1) (op x1 (op x1 x0))) x0) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x1) (op x1 (op x1 x0))) x0), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x0) (op x0 (op x0 x1))) x1) = (d2 x1 x0) := fun x0 x1 => ((e14 x1 x0).symm : (op (op (op (op x0 x1) x0) (op x0 (op x0 x1))) x1) = (d2 x1 x0))
  have e17 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e14 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op (op x1 (op (op x0 x1) x1)) x1) (op x1 (op x1 (op (op x0 x1) x1)))) (op (op x0 x1) x1))).trans ((e13 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op (op (op x1 (op (op x0 x1) x1)) x1) (op x1 (op x1 (op (op x0 x1) x1)))) (op (op x0 x1) x1)) = x0))
  have e31 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x3) = (d2 x3 x0) := fun x0 x1 x2 x3 => (((e17 (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x3) x0).symm : (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x3) = (d2 (op (op (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x3) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e4 x0 x1 x2 x3)) : (d2 (op (op (op (op (op (op x0 x1) x0) (op x0 (op x0 x2))) x3) x0) x0) x0) = (d2 x3 x0)))
  have e33 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e10 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e17 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e44 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) (op x0 (op x0 x1))) = (d1 (d2 x1 x0) x1) := fun x0 x1 => (((e11 (op (op (op x0 x1) x0) (op x0 (op x0 x1))) x1).symm : (op (op (op x0 x1) x0) (op x0 (op x0 x1))) = (d1 (op (op (op (op x0 x1) x0) (op x0 (op x0 x1))) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e15 x0 x1)) : (d1 (op (op (op (op x0 x1) x0) (op x0 (op x0 x1))) x1) x1) = (d1 (d2 x1 x0) x1)))
  have e73 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 x0 x1) x0) = (op (op (op x1 x2) x1) (op x1 (op x1 x3))) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0)) (e31 x1 x2 x3 x0).symm) : (d1 (d2 x0 x1) x0) = (d1 (op (op (op (op x1 x2) x1) (op x1 (op x1 x3))) x0) x0)).trans ((e11 (op (op (op x1 x2) x1) (op x1 (op x1 x3))) x0) : (d1 (op (op (op (op x1 x2) x1) (op x1 (op x1 x3))) x0) x0) = (op (op (op x1 x2) x1) (op x1 (op x1 x3)))))
  have e81 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x1) x0) (op x1 (op x1 x0))) = (op (op x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 (op x1 x0)))) (e44 x1 x0).symm) : (d1 (d1 (d2 x0 x1) x0) (op x1 (op x1 x0))) = (d1 (op (op (op x1 x0) x1) (op x1 (op x1 x0))) (op x1 (op x1 x0)))).trans ((e11 (op (op x1 x0) x1) (op x1 (op x1 x0))) : (d1 (op (op (op x1 x0) x1) (op x1 (op x1 x0))) (op x1 (op x1 x0))) = (op (op x1 x0) x1)))
  have e87 : ∀ (x0 x1 x2 : M), (op (d1 (d2 x0 x1) x0) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e44 x1 x0).symm) : (op (d1 (d2 x0 x1) x0) x2) = (op (op (op (op x1 x0) x1) (op x1 (op x1 x0))) x2)).trans ((e31 x1 x0 x0 x2) : (op (op (op (op x1 x0) x1) (op x1 (op x1 x0))) x2) = (d2 x2 x1)))
  have e91 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x0) = (d1 (d2 x2 x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e87 x2 x1 x0).symm) : (d1 (d2 x0 x1) x0) = (d1 (op (d1 (d2 x2 x1) x2) x0) x0)).trans ((e11 (d1 (d2 x2 x1) x2) x0) : (d1 (op (d1 (d2 x2 x1) x2) x0) x0) = (d1 (d2 x2 x1) x2)))
  have e97 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x0) = (d1 (d1 x2 x1) (op x2 x1)) := fun x0 x1 x2 => (((e91 (op x2 x1) x1 x0).symm : (d1 (d2 x0 x1) x0) = (d1 (d2 (op x2 x1) x1) (op x2 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e33 x2 x1)) : (d1 (d2 (op x2 x1) x1) (op x2 x1)) = (d1 (d1 x2 x1) (op x2 x1))))
  have e126 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x0) = (d1 x2 (op (op x2 x1) x1)) := fun x0 x1 x2 => (((e97 x0 x1 (op x2 x1)) : (d1 (d2 x0 x1) x0) = (d1 (d1 (op x2 x1) x1) (op (op x2 x1) x1))).trans ((congrArg (fun (h : M) => (d1 h (op (op x2 x1) x1))) (e11 x2 x1)) : (d1 (d1 (op x2 x1) x1) (op (op x2 x1) x1)) = (d1 x2 (op (op x2 x1) x1))))
  have e909 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x0) = (d1 (d1 (d2 x2 x0) x2) (op x0 (op x0 x3))) := fun x0 x1 x2 x3 => (((e11 (op (op x0 x1) x0) (op x0 (op x0 x3))).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) (op x0 (op x0 x3))) (op x0 (op x0 x3)))).trans ((congrArg (fun (h : M) => (d1 h (op x0 (op x0 x3)))) (e73 x2 x0 x1 x3).symm) : (d1 (op (op (op x0 x1) x0) (op x0 (op x0 x3))) (op x0 (op x0 x3))) = (d1 (d1 (d2 x2 x0) x2) (op x0 (op x0 x3)))))
  have e4704 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (op (op x0 x2) x0) := fun x0 x1 x2 => (((e81 x1 x0).symm : (op (op x0 x1) x0) = (d1 (d1 (d2 x1 x0) x1) (op x0 (op x0 x1)))).trans ((e909 x0 x2 x1 x1).symm : (d1 (d1 (d2 x1 x0) x1) (op x0 (op x0 x1))) = (op (op x0 x2) x0)))
  have e4773 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e11 (op x0 x1) x0).symm : (op x0 x1) = (d1 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e4704 x0 x2 x1).symm) : (d1 (op (op x0 x1) x0) x0) = (d1 (op (op x0 x2) x0) x0))).trans ((e11 (op x0 x2) x0) : (d1 (op (op x0 x2) x0) x0) = (op x0 x2)))
  have e4848 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e4773 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e10 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e4935 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => ((((e4848 (d2 x0 x1) x0 x0).symm : (d2 x0 x1) = (op (d1 (d2 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e126 x0 x1 x2)) : (op (d1 (d2 x0 x1) x0) x0) = (op (d1 x2 (op (op x2 x1) x1)) x0))).trans ((e4848 x2 (op (op x2 x1) x1) x0) : (op (d1 x2 (op (op x2 x1) x1)) x0) = x2))
  intro ua ub
  exact (e4935 ua ua ua).symm.trans (e4935 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x1) (op x1 (op x1 x3))) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
