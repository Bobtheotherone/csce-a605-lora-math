import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op (op x0 x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op (op x0 x1) (op x2 x1))))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op (op x1 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x1 (op x0 (op (op x1 x0) (op x2 x0))))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op x0 x3) (op x0 (op (op (op x0 x3) x0) (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op (op h x0) (op x2 x0)))), (e4 x0 h x2)⟩) (op (op x0 x3) (op x0 (op (op (op x0 x3) x0) (op x2 x0)))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op x0 x1) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op (op x1 x0) (op x1 x0)))))).trans ((e4 x0 x1 x1) : (op x0 (op x1 (op x0 (op (op x1 x0) (op x1 x0))))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op (op (op x0 x1) x0) (op (op x0 x1) x0))))).trans ((e7 x0 (op x0 x1) x1) : (op (op x0 x1) (op x0 (op (op (op x0 x1) x0) (op (op x0 x1) x0)))) = x1))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x0 x1) (op x2 x1)))) = (d1 x0 x1) := fun x0 x1 x2 => (((e11 x1 (op x0 (op x1 (op (op x0 x1) (op x2 x1))))).symm : (op x0 (op x1 (op (op x0 x1) (op x2 x1)))) = (d1 (op x1 (op x0 (op x1 (op (op x0 x1) (op x2 x1))))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e4 x1 x0 x2)) : (d1 (op x1 (op x0 (op x1 (op (op x0 x1) (op x2 x1))))) x1) = (d1 x0 x1)))
  have e21 : ∀ (x0 x1 : M), (op x0 (op (d1 x1 x0) (op x1 x1))) = (d1 x0 (d1 x1 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) (op x1 h)))) (e10 x0 x1).symm) : (op x0 (op (d1 x1 x0) (op x1 x1))) = (op x0 (op (d1 x1 x0) (op x1 (op x0 (d1 x1 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) (op h (op x0 (d1 x1 x0)))))) (e10 x0 x1).symm) : (op x0 (op (d1 x1 x0) (op x1 (op x0 (d1 x1 x0))))) = (op x0 (op (d1 x1 x0) (op (op x0 (d1 x1 x0)) (op x0 (d1 x1 x0))))))).trans ((e9 x0 (d1 x1 x0)) : (op x0 (op (d1 x1 x0) (op (op x0 (d1 x1 x0)) (op x0 (d1 x1 x0))))) = (d1 x0 (d1 x1 x0))))
  have e22 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) (op x1 x0))) = (d1 (d1 x1 x0) x1) := fun x0 x1 => (((e11 x1 (op x0 (op (op x1 x0) (op x1 x0)))).symm : (op x0 (op (op x1 x0) (op x1 x0))) = (d1 (op x1 (op x0 (op (op x1 x0) (op x1 x0)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e9 x1 x0)) : (d1 (op x1 (op x0 (op (op x1 x0) (op x1 x0)))) x1) = (d1 (d1 x1 x0) x1)))
  have e32 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (op x1 (op (op x0 x1) (op x2 x1))) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e17 x0 x1 x2).symm) : (d1 (d1 x0 x1) x0) = (d1 (op x0 (op x1 (op (op x0 x1) (op x2 x1)))) x0)).trans ((e11 x0 (op x1 (op (op x0 x1) (op x2 x1)))) : (d1 (op x0 (op x1 (op (op x0 x1) (op x2 x1)))) x0) = (op x1 (op (op x0 x1) (op x2 x1)))))
  have e35 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x0 x0)) = (d1 (d1 x1 (d1 x0 x1)) x1) := fun x0 x1 => (((e11 x1 (op (d1 x0 x1) (op x0 x0))).symm : (op (d1 x0 x1) (op x0 x0)) = (d1 (op x1 (op (d1 x0 x1) (op x0 x0))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e21 x1 x0)) : (d1 (op x1 (op (d1 x0 x1) (op x0 x0))) x1) = (d1 (d1 x1 (d1 x0 x1)) x1)))
  have e39 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x1)) = (d1 (d1 (d1 x0 x1) x0) x1) := fun x0 x1 => (((e11 x1 (op (op x0 x1) (op x0 x1))).symm : (op (op x0 x1) (op x0 x1)) = (d1 (op x1 (op (op x0 x1) (op x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e22 x1 x0)) : (d1 (op x1 (op (op x0 x1) (op x0 x1))) x1) = (d1 (d1 (d1 x0 x1) x0) x1)))
  have e47 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d1 (d1 (d1 x0 x1) x0) x1) := fun x0 x1 x2 => (((e11 x1 (op (op x0 x1) (op x2 x1))).symm : (op (op x0 x1) (op x2 x1)) = (d1 (op x1 (op (op x0 x1) (op x2 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e32 x0 x1 x2).symm) : (d1 (op x1 (op (op x0 x1) (op x2 x1))) x1) = (d1 (d1 (d1 x0 x1) x0) x1)))
  have e109 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d1 x0 x2))) = (op x0 x0) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op h (op x1 (d1 x0 x2)))) (e10 x2 x0).symm) : (op x0 (op x1 (d1 x0 x2))) = (op (op x2 (d1 x0 x2)) (op x1 (d1 x0 x2)))).trans ((e47 x2 (d1 x0 x2) x1) : (op (op x2 (d1 x0 x2)) (op x1 (d1 x0 x2))) = (d1 (d1 (d1 x2 (d1 x0 x2)) x2) (d1 x0 x2)))).trans ((congrArg (fun (h : M) => (d1 h (d1 x0 x2))) (e35 x0 x2).symm) : (d1 (d1 (d1 x2 (d1 x0 x2)) x2) (d1 x0 x2)) = (d1 (op (d1 x0 x2) (op x0 x0)) (d1 x0 x2)))).trans ((e11 (d1 x0 x2) (op x0 x0)) : (d1 (op (d1 x0 x2) (op x0 x0)) (d1 x0 x2)) = (op x0 x0)))
  have e119 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => ((((e11 x1 (op x0 (d1 x1 x2))).symm : (op x0 (d1 x1 x2)) = (d1 (op x1 (op x0 (d1 x1 x2))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e109 x1 x0 x2)) : (d1 (op x1 (op x0 (d1 x1 x2))) x1) = (d1 (op x1 x1) x1))).trans ((e11 x1 x1) : (d1 (op x1 x1) x1) = x1))
  have e130 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h x2), (e119 x0 h x2)⟩) (d1 (op x0 x3) x2) x3 (e119 x0 (op x0 x3) x2)
  have e131 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((e130 x0 x2 x1) : (d1 (op x0 x1) x2) = x1)
  have e145 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => (((((((e119 x2 (d1 x0 x1) x0).symm : (d1 x0 x1) = (op x2 (d1 (d1 x0 x1) x0))).trans ((congrArg (fun (h : M) => (op x2 h)) (e119 x1 (d1 (d1 x0 x1) x0) x1).symm) : (op x2 (d1 (d1 x0 x1) x0)) = (op x2 (op x1 (d1 (d1 (d1 x0 x1) x0) x1))))).trans ((congrArg (fun (h : M) => (op x2 (op x1 h))) (e39 x0 x1).symm) : (op x2 (op x1 (d1 (d1 (d1 x0 x1) x0) x1))) = (op x2 (op x1 (op (op x0 x1) (op x0 x1)))))).trans ((congrArg (fun (h : M) => (op x2 (op h (op (op x0 x1) (op x0 x1))))) (e131 x0 x1 x2).symm) : (op x2 (op x1 (op (op x0 x1) (op x0 x1)))) = (op x2 (op (d1 (op x0 x1) x2) (op (op x0 x1) (op x0 x1)))))).trans ((e21 x2 (op x0 x1)) : (op x2 (op (d1 (op x0 x1) x2) (op (op x0 x1) (op x0 x1)))) = (d1 x2 (d1 (op x0 x1) x2)))).trans ((congrArg (fun (h : M) => (d1 x2 h)) (e131 x0 x1 x2)) : (d1 x2 (d1 (op x0 x1) x2)) = (d1 x2 x1)))
  have e184 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e119 x0 x0 x0).symm : x0 = (op x0 (d1 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e145 x1 x0 x0).symm) : (op x0 (d1 x0 x0)) = (op x0 (d1 x1 x0)))).trans ((e119 x0 x1 x0) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e184 ua ua).symm.trans (e184 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x1 (op (op x0 x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
