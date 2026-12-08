import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1))))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op x0 (op (op x1 (op x0 (op x2 x3))) x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x1 (op x0 (op x0 (op (op x1 (op x0 (op x2 x3))) x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 x4) (op x0 (op x0 (op (op (op x0 x4) (op x0 (op x2 x3))) x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op x0 (op (op h (op x0 (op x2 x3))) x0)))), (e2 x0 h x2 x3)⟩) (op (op x0 x4) (op x0 (op x0 (op (op (op x0 x4) (op x0 (op x2 x3))) x0)))) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x0 x0))) x1)))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x0 x0))) x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op x0 (op (op x1 (op x0 (op x1 x1))) x0)))))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x1 (op x0 (op x0 (op (op x1 (op x0 (op x1 x1))) x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op x0 (op (op (op x0 x1) (op x0 (op (op x0 x1) (op x0 x1)))) x0))))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 x1) (op x0 (op x0 (op (op (op x0 x1) (op x0 (op (op x0 x1) (op x0 x1)))) x0)))) = x1))
  have e9 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 (op x0 (op x0 x0))))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op x0 (op h x0)))))) (e2 x1 x0 x0 x0).symm) : (op x0 (op x1 (op x0 (op x0 (op x0 x0))))) = (op x0 (op x1 (op x0 (op x0 (op (op x1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x0 x0))) x1))))) x0)))))).trans ((e2 x0 x1 x1 (op x1 (op (op x0 (op x1 (op x0 x0))) x1))) : (op x0 (op x1 (op x0 (op x0 (op (op x1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x0 x0))) x1))))) x0))))) = x1))
  have e19 : ∀ (x0 x2 : M), (op (op x0 x2) (op x0 (op x0 (op x0 x0)))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op x0 (op x0 x0)))), (e9 x0 h)⟩) (op (op x0 x2) (op x0 (op x0 (op x0 x0)))) x2 (e9 x0 (op x0 x2))
  have e20 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 (op x0 (op x0 x0)))) = x1 := fun x0 x1 => ((e19 x0 x1) : (op (op x0 x1) (op x0 (op x0 (op x0 x0)))) = x1)
  have e21 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 (op x1 x1)))) = (d1 x0 x1) := fun x0 x1 => (((e7 x1 (op x0 (op x1 (op x1 (op x1 x1))))).symm : (op x0 (op x1 (op x1 (op x1 x1)))) = (d1 (op x1 (op x0 (op x1 (op x1 (op x1 x1))))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e9 x1 x0)) : (d1 (op x1 (op x0 (op x1 (op x1 (op x1 x1))))) x1) = (d1 x0 x1)))
  have e28 : ∀ (x0 x1 : M), (d1 x0 (op x1 x0)) = (op x1 (op x1 (op x1 x1))) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e20 x1 x0).symm) : (d1 x0 (op x1 x0)) = (d1 (op (op x1 x0) (op x1 (op x1 (op x1 x1)))) (op x1 x0))).trans ((e7 (op x1 x0) (op x1 (op x1 (op x1 x1)))) : (d1 (op (op x1 x0) (op x1 (op x1 (op x1 x1)))) (op x1 x0)) = (op x1 (op x1 (op x1 x1)))))
  have e43 : ∀ (x0 x1 : M), (op x0 (op x0 x0)) = (d1 (d1 x1 (op x0 x1)) x0) := fun x0 x1 => (((e7 x0 (op x0 (op x0 x0))).symm : (op x0 (op x0 x0)) = (d1 (op x0 (op x0 (op x0 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e28 x1 x0).symm) : (d1 (op x0 (op x0 (op x0 x0))) x0) = (d1 (d1 x1 (op x0 x1)) x0)))
  have e48 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (op x2 x1))) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e28 x1 x2)) : (op x0 (d1 x1 (op x2 x1))) = (op x0 (op x2 (op x2 (op x2 x2))))).trans ((e21 x0 x2) : (op x0 (op x2 (op x2 (op x2 x2)))) = (d1 x0 x2)))
  have e53 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (d1 x2 (op x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e48 x0 x2 x1).symm) : (d1 (d1 x0 x1) x0) = (d1 (op x0 (d1 x2 (op x1 x2))) x0)).trans ((e7 x0 (d1 x2 (op x1 x2))) : (d1 (op x0 (d1 x2 (op x1 x2))) x0) = (d1 x2 (op x1 x2))))
  have e107 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 (op x1 x0)) x1) x1) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e43 x1 x0).symm) : (d1 (d1 (d1 x0 (op x1 x0)) x1) x1) = (d1 (op x1 (op x1 x1)) x1)).trans ((e7 x1 (op x1 x1)) : (d1 (op x1 (op x1 x1)) x1) = (op x1 x1)))
  have e141 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 (op x2 x3))) x1) = (op x1 x1) := fun x0 x1 x2 x3 => ((((((e7 x1 (op (op x0 (op x1 (op x2 x3))) x1)).symm : (op (op x0 (op x1 (op x2 x3))) x1) = (d1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e7 x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1))).symm) : (d1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)) x1) = (d1 (d1 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1))) x1) x1))).trans ((congrArg (fun (h : M) => (d1 (d1 h x1) x1)) (e7 x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))).symm) : (d1 (d1 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1))) x1) x1) = (d1 (d1 (d1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))) x0) x1) x1))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))) h) x1) x1)) (e2 x1 x0 x2 x3).symm) : (d1 (d1 (d1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))) x0) x1) x1) = (d1 (d1 (d1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))) (op x1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))))) x1) x1))).trans ((e107 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))) x1) : (d1 (d1 (d1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))) (op x1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))))) x1) x1) = (op x1 x1)))
  have e247 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 h)) x1)) (e6 x0 x2).symm) : (op (op x0 (op x1 x2)) x1) = (op (op x0 (op x1 (op x0 (d1 x2 x0)))) x1)).trans ((e141 x0 x1 x0 (d1 x2 x0)) : (op (op x0 (op x1 (op x0 (d1 x2 x0)))) x1) = (op x1 x1)))
  have e271 : ∀ (x0 x1 x2 : M), (op x0 x0) = (op (op x1 x2) x0) := fun x0 x1 x2 => (((e247 x1 x0 (d1 x2 x0)).symm : (op x0 x0) = (op (op x1 (op x0 (d1 x2 x0))) x0)).trans ((congrArg (fun (h : M) => (op (op x1 h) x0)) (e6 x0 x2)) : (op (op x1 (op x0 (d1 x2 x0))) x0) = (op (op x1 x2) x0)))
  have e288 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => (((e271 x0 x0 (d1 x1 x0)) : (op x0 x0) = (op (op x0 (d1 x1 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e6 x0 x1)) : (op (op x0 (d1 x1 x0)) x0) = (op x1 x0)))
  have e331 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e288 x0 x1)) : (d1 (op x0 x0) x1) = (d1 (op x1 x0) x1)).trans ((e7 x1 x0) : (d1 (op x1 x0) x1) = x0))
  have e370 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = x2 := fun x0 x1 x2 => (((e53 x0 x1 (op x2 x2)) : (d1 (d1 x0 x1) x0) = (d1 (op x2 x2) (op x1 (op x2 x2)))).trans ((e331 x2 (op x1 (op x2 x2))) : (d1 (op x2 x2) (op x1 (op x2 x2))) = x2))
  intro ua ub
  exact (e370 ua ua ua).symm.trans (e370 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op x1 (op (op x0 (op x1 (op x2 x3))) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
