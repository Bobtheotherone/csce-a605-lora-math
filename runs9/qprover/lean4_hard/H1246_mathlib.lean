import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x2 x0)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x2 x0)) (op x1 x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x2 x1)) (op x0 x0))) = x1)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x2 (op x0 x3))) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x2 h)) (op x0 x0)), (e4 x0 h x2)⟩) (op (op (op x0 x3) (op x2 (op x0 x3))) (op x0 x0)) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x0 x0)) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) (op x1 x1)), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e10 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x0))).trans ((e9 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x0)) = x1))
  have e15 : ∀ (x0 x2 x3 : M), (op (op x0 (op x3 (op x0 x0))) (op x2 (op x0 (op x3 (op x0 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x0 x0)))) (fun (h : M) => ⟨(op h (op x2 h)), (e4 x0 h x2)⟩) (op (op x0 (op x3 (op x0 x0))) (op x2 (op x0 (op x3 (op x0 x0))))) x3 (e4 x0 (op x0 (op x3 (op x0 x0))) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d2 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 x0)) = (d2 x0))
  have e18 : ∀ (x0 x1 : M), (op x0 (op (d2 x1) (op x0 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (e16 x1)) : (op x0 (op (d2 x1) (op x0 x0))) = (op x0 (op (op x1 (op x1 x1)) (op x0 x0)))).trans ((e4 x0 x1 x1) : (op x0 (op (op x1 (op x1 x1)) (op x0 x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 (op x0 x0)))) = x1 := fun x0 x1 => (((e16 (op x0 (op x1 (op x0 x0)))) : (d2 (op x0 (op x1 (op x0 x0)))) = (op (op x0 (op x1 (op x0 x0))) (op (op x0 (op x1 (op x0 x0))) (op x0 (op x1 (op x0 x0)))))).trans ((e15 x0 (op x0 (op x1 (op x0 x0))) x1) : (op (op x0 (op x1 (op x0 x0))) (op (op x0 (op x1 (op x0 x0))) (op x0 (op x1 (op x0 x0))))) = x1))
  have e35 : ∀ (x0 : M), (d1 (d2 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e17 x0).symm) : (d1 (d2 x0) x0) = (d1 (op x0 (op x0 x0)) x0)).trans ((e13 x0 (op x0 x0)) : (d1 (op x0 (op x0 x0)) x0) = (op x0 x0)))
  have e48 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d2 x0) := fun x0 x1 => (((e19 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d2 (op x0 (op (op x0 (op x1 x0)) (op x0 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e4 x0 x0 x1)) : (d2 (op x0 (op (op x0 (op x1 x0)) (op x0 x0)))) = (d2 x0)))
  have e72 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e35 x0).symm : (op x0 x0) = (d1 (d2 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e48 x0 x1).symm) : (d1 (d2 x0) x0) = (d1 (op x0 (op x1 x0)) x0))).trans ((e13 x0 (op x1 x0)) : (d1 (op x0 (op x1 x0)) x0) = (op x1 x0)))
  have e81 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) (op x0 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e72 (op x0 x0) (d2 x1))) : (op x0 (op (op x0 x0) (op x0 x0))) = (op x0 (op (d2 x1) (op x0 x0)))).trans ((e18 x0 x1) : (op x0 (op (d2 x1) (op x0 x0))) = x1))
  intro ua ub
  exact (e81 ua ua).symm.trans (e81 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x2 x0)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
