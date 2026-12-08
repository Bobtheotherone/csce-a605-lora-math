import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x1 (op x2 x0)) (op x1 (op x1 x3))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x1 (op x2 x0)) (op x1 (op x1 x3))) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x0 (op x1 x2)) (op x0 (op x0 x3))) x2)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 (op (op (op x0 (op x1 x2)) (op x0 (op x0 x3))) x2)) x0) = x2)
  have e3 : ∀ (x0 x1 x3 x4 : M), (op x0 (op (op (op x0 (op x1 (op x4 x0))) (op x0 (op x0 x3))) (op x4 x0))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op (op x0 (op x1 h)) (op x0 (op x0 x3))) h)), (e2 x0 x1 h x3)⟩) (op x0 (op (op (op x0 (op x1 (op x4 x0))) (op x0 (op x0 x3))) (op x4 x0))) x4 (e2 x0 x1 (op x4 x0) x3)
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op x0 (op x1 (op x2 x0))) (op x0 (op x0 x3))) (op x2 x0))) = x2 := fun x0 x1 x2 x3 => ((e3 x0 x1 x3 x2) : (op x0 (op (op (op x0 (op x1 (op x2 x0))) (op x0 (op x0 x3))) (op x2 x0))) = x2)
  have e67 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 (op x0 x2))) (op x1 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h (op x0 (op x0 x2))) (op x1 x0)))) (e8 x0 x0 x1 x0).symm) : (op x0 (op (op x1 (op x0 (op x0 x2))) (op x1 x0))) = (op x0 (op (op (op x0 (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 x0))) (op x1 x0))) (op x0 (op x0 x2))) (op x1 x0)))).trans ((e8 x0 (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 x0))) x1 x2) : (op x0 (op (op (op x0 (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 x0))) (op x1 x0))) (op x0 (op x0 x2))) (op x1 x0))) = x1))
  have e83 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x2)) (op x1 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 h)) (op x1 x0)))) (e8 x0 x0 x2 x0).symm) : (op x0 (op (op x1 (op x0 x2)) (op x1 x0))) = (op x0 (op (op x1 (op x0 (op x0 (op (op (op x0 (op x0 (op x2 x0))) (op x0 (op x0 x0))) (op x2 x0))))) (op x1 x0)))).trans ((e67 x0 x1 (op (op (op x0 (op x0 (op x2 x0))) (op x0 (op x0 x0))) (op x2 x0))) : (op x0 (op (op x1 (op x0 (op x0 (op (op (op x0 (op x0 (op x2 x0))) (op x0 (op x0 x0))) (op x2 x0))))) (op x1 x0))) = x1))
  have e119 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op x1 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 h) (op x1 x0)))) (e8 x0 x0 x2 x0).symm) : (op x0 (op (op x1 x2) (op x1 x0))) = (op x0 (op (op x1 (op x0 (op (op (op x0 (op x0 (op x2 x0))) (op x0 (op x0 x0))) (op x2 x0)))) (op x1 x0)))).trans ((e83 x0 x1 (op (op (op x0 (op x0 (op x2 x0))) (op x0 (op x0 x0))) (op x2 x0))) : (op x0 (op (op x1 (op x0 (op (op (op x0 (op x0 (op x2 x0))) (op x0 (op x0 x0))) (op x2 x0)))) (op x1 x0))) = x1))
  have e147 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e8 x2 x0 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op x2 (op (op (op x2 (op x0 (op x1 x2))) (op x2 (op x2 x0))) (op x1 x2))) (op x2 x0)))).trans ((e119 x0 x2 (op (op (op x2 (op x0 (op x1 x2))) (op x2 (op x2 x0))) (op x1 x2))) : (op x0 (op (op x2 (op (op (op x2 (op x0 (op x1 x2))) (op x2 (op x2 x0))) (op x1 x2))) (op x2 x0))) = x2))
  have e186 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e2 (op x2 x0) x0 x1 x0).symm) : (op x0 x1) = (op x0 (op (op (op x2 x0) (op (op (op (op x2 x0) (op x0 x1)) (op (op x2 x0) (op (op x2 x0) x0))) x1)) (op x2 x0)))).trans ((e147 x0 (op (op x2 x0) (op (op (op (op x2 x0) (op x0 x1)) (op (op x2 x0) (op (op x2 x0) x0))) x1)) x2) : (op x0 (op (op (op x2 x0) (op (op (op (op x2 x0) (op x0 x1)) (op (op x2 x0) (op (op x2 x0) x0))) x1)) (op x2 x0))) = x2))
  intro ua ub
  exact (e186 ua ua ua).symm.trans (e186 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x1 (op x2 x0)) (op x1 (op x1 x3))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
