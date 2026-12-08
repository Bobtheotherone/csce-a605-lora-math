import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x0)) x0) (op x2 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x0)) x0) (op x2 x2)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x1)) x1) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) (op x0 x1)) x1) (op x2 x2)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x1) (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op (op x1 x1) (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x1)) x1) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op (op x0 x0) (op x0 x1)) x1) = (d1 x1 x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x2 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x2))) (e9 x1 x0).symm) : (op (d1 x0 x1) (op x2 x2)) = (op (op (op (op x1 x1) (op x1 x0)) x0) (op x2 x2))).trans ((e4 x1 x0 x2) : (op (op (op (op x1 x1) (op x1 x0)) x0) (op x2 x2)) = x0))
  have e16 : ∀ (x1 x2 x3 : M), (d1 (op x3 (op x2 x2)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x2 x2))) (fun (h : M) => ⟨(d1 h x1), (e15 h x1 x2)⟩) (d1 (op x3 (op x2 x2)) x1) x3 (e15 (op x3 (op x2 x2)) x1 x2)
  have e17 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x1)) x2) = x0 := fun x0 x1 x2 => ((e16 x2 x1 x0) : (d1 (op x0 (op x1 x1)) x2) = x0)
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e21 x0)) : (d1 (d2 x0) x1) = (d1 (op x0 (op x0 x0)) x1)).trans ((e17 x0 x0 x1) : (d1 (op x0 (op x0 x0)) x1) = x0))
  have e30 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e23 x0 x0).symm) : (op x0 (op x1 x1)) = (op (d1 (d2 x0) x0) (op x1 x1))).trans ((e15 (d2 x0) x0 x1) : (op (d1 (d2 x0) x0) (op x1 x1)) = (d2 x0)))
  have e34 : ∀ (x0 : M), (op (d2 (op x0 x0)) x0) = (d1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e30 (op x0 x0) x0).symm) : (op (d2 (op x0 x0)) x0) = (op (op (op x0 x0) (op x0 x0)) x0)).trans ((e9 x0 x0) : (op (op (op x0 x0) (op x0 x0)) x0) = (d1 x0 x0)))
  have e36 : ∀ (x0 x1 : M), (op x0 (d2 (op x1 x1))) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e30 (op x1 x1) x1).symm) : (op x0 (d2 (op x1 x1))) = (op x0 (op (op x1 x1) (op x1 x1)))).trans ((e30 x0 (op x1 x1)) : (op x0 (op (op x1 x1) (op x1 x1))) = (d2 x0)))
  have e37 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (op (op x1 x1) (d2 x1))) := fun x0 x1 => (((((e23 (op x0 x0) x1).symm : (op x0 x0) = (d1 (d2 (op x0 x0)) x1)).trans ((e9 x1 (d2 (op x0 x0))).symm : (d1 (d2 (op x0 x0)) x1) = (op (op (op x1 x1) (op x1 (d2 (op x0 x0)))) (d2 (op x0 x0))))).trans ((e36 (op (op x1 x1) (op x1 (d2 (op x0 x0)))) x0) : (op (op (op x1 x1) (op x1 (d2 (op x0 x0)))) (d2 (op x0 x0))) = (d2 (op (op x1 x1) (op x1 (d2 (op x0 x0))))))).trans ((congrArg (fun (h : M) => (d2 (op (op x1 x1) h))) (e36 x1 x0)) : (d2 (op (op x1 x1) (op x1 (d2 (op x0 x0))))) = (d2 (op (op x1 x1) (d2 x1)))))
  have e43 : ∀ (x0 : M), (d2 (d2 (d2 (d2 (op x0 x0))))) = (op x0 x0) := fun x0 => (((((congrArg (fun (h : M) => (d2 (d2 h))) (e36 (d2 (op x0 x0)) x0).symm) : (d2 (d2 (d2 (d2 (op x0 x0))))) = (d2 (d2 (op (d2 (op x0 x0)) (d2 (op x0 x0)))))).trans ((e36 (d2 (op (d2 (op x0 x0)) (d2 (op x0 x0)))) x0).symm : (d2 (d2 (op (d2 (op x0 x0)) (d2 (op x0 x0))))) = (op (d2 (op (d2 (op x0 x0)) (d2 (op x0 x0)))) (d2 (op x0 x0))))).trans ((e34 (d2 (op x0 x0))) : (op (d2 (op (d2 (op x0 x0)) (d2 (op x0 x0)))) (d2 (op x0 x0))) = (d1 (d2 (op x0 x0)) (d2 (op x0 x0))))).trans ((e23 (op x0 x0) (d2 (op x0 x0))) : (d1 (d2 (op x0 x0)) (d2 (op x0 x0))) = (op x0 x0)))
  have e54 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (d2 (d2 (op x1 x1)))) := fun x0 x1 => ((((e37 x0 (op x1 x1)) : (op x0 x0) = (d2 (op (op (op x1 x1) (op x1 x1)) (d2 (op x1 x1))))).trans ((congrArg (fun (h : M) => (d2 (op h (d2 (op x1 x1))))) (e30 (op x1 x1) x1)) : (d2 (op (op (op x1 x1) (op x1 x1)) (d2 (op x1 x1)))) = (d2 (op (d2 (op x1 x1)) (d2 (op x1 x1)))))).trans ((congrArg (fun (h : M) => (d2 h)) (e36 (d2 (op x1 x1)) x1)) : (d2 (op (d2 (op x1 x1)) (d2 (op x1 x1)))) = (d2 (d2 (d2 (op x1 x1))))))
  have e89 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (op x1 x1)) := fun x0 x1 => (((e43 x0).symm : (op x0 x0) = (d2 (d2 (d2 (d2 (op x0 x0)))))).trans ((congrArg (fun (h : M) => (d2 h)) (e54 x1 x0).symm) : (d2 (d2 (d2 (d2 (op x0 x0))))) = (d2 (op x1 x1))))
  have e96 : ∀ (x0 x1 : M), (d1 x0 x0) = (op (op x1 x1) x0) := fun x0 x1 => (((e34 x0).symm : (d1 x0 x0) = (op (d2 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e89 x1 x0).symm) : (op (d2 (op x0 x0)) x0) = (op (op x1 x1) x0)))
  have e127 : ∀ (x0 x1 : M), (d2 x0) = (op x1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h)) (e23 x0 (d2 x0)).symm) : (d2 x0) = (d2 (d1 (d2 x0) (d2 x0)))).trans ((congrArg (fun (h : M) => (d2 h)) (e96 (d2 x0) x0)) : (d2 (d1 (d2 x0) (d2 x0))) = (d2 (op (op x0 x0) (d2 x0))))).trans ((e37 x1 x0).symm : (d2 (op (op x0 x0) (d2 x0))) = (op x1 x1)))
  have e136 : ∀ (x0 x1 x2 : M), (d1 (op x0 x0) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e127 x2 x0).symm) : (d1 (op x0 x0) x1) = (d1 (d2 x2) x1)).trans ((e23 x2 x1) : (d1 (d2 x2) x1) = x2))
  intro ua ub
  exact (e136 ua ua ua).symm.trans (e136 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x0)) x0) (op x2 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
