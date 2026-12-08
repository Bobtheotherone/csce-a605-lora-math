import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 x1) (op (op x0 x1) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 x1) (op (op x0 x1) x1)))) := e0
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 x0) (op (op x2 x0) x0)))) = x2)
  have e46 : ∀ (x0 x1 x3 : M), (op (op x1 x0) (op (op (op x0 (op x0 x3)) x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op x1 x0) (op (op h x0) x0)), (e8 x0 x1 h)⟩) (op (op x1 x0) (op (op (op x0 (op x0 x3)) x0) x0)) x3 (e8 x0 x1 (op x0 (op x0 x3)))
  have e51 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op (op x1 (op x1 x2)) x1) x1)) = x2 := fun x0 x1 x2 => ((e46 x1 x0 x2) : (op (op x0 x1) (op (op (op x1 (op x1 x2)) x1) x1)) = x2)
  have e52 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 (op (op x1 x0) x3))) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (fun (h : M) => ⟨(op (op h x0) x0), (e8 x0 x1 h)⟩) (op (op (op x0 (op x0 (op (op x1 x0) x3))) x0) x0) x3 (e8 x0 x1 (op x0 (op x0 (op (op x1 x0) x3))))
  have e53 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op (op x1 x0) x2))) x0) x0) = x2 := fun x0 x1 x2 => ((e52 x0 x1 x2) : (op (op (op x0 (op x0 (op (op x1 x0) x2))) x0) x0) = x2)
  have e239 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e53 x1 x3 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (op (op x1 (op x1 (op (op x3 x1) x2))) x1) x1))).trans ((e51 x0 x1 (op (op x3 x1) x2)) : (op (op x0 x1) (op (op (op x1 (op x1 (op (op x3 x1) x2))) x1) x1)) = (op (op x3 x1) x2)))
  have e510 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e8 x0 x0 x0).symm : x0 = (op x0 (op x0 (op (op x0 x0) (op (op x0 x0) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op (op x0 x0) h)))) (e239 x1 x0 x0 x0).symm) : (op x0 (op x0 (op (op x0 x0) (op (op x0 x0) x0)))) = (op x0 (op x0 (op (op x0 x0) (op (op x1 x0) x0)))))).trans ((e8 x0 x0 x1) : (op x0 (op x0 (op (op x0 x0) (op (op x1 x0) x0)))) = x1))
  intro ua ub
  exact (e510 ua ua).symm.trans (e510 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 x1) (op (op x0 x1) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
