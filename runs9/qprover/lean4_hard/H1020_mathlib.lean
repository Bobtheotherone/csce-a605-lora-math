import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op x2 (op x1 x1)))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op x2 (op x0 x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x0 (op x0 x3))) (op x2 (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x0 h)) (op x2 (op x0 x0))), (e2 x0 h x2)⟩) (op (op (op x0 x3) (op x0 (op x0 x3))) (op x2 (op x0 x0))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x0)) (op x0 (op x1 x1))) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) (op x0 (op x1 x1))), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (op x0 (op x1 x1))) = (d1 x0 x1) := fun x0 x1 => ((e4 x0 x1).symm : (op (op x0 (op x1 x0)) (op x0 (op x1 x1))) = (d1 x0 x1))
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op x0 x1)) (op x1 (op x0 x0))))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 (op x0 x1)) (op x1 (op x0 x0)))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x1) (op x0 x0)))).trans ((e3 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x1) (op x0 x0))) = x1))
  have e16 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e7 x1 (op (op x0 (op x1 x0)) (op x2 (op x1 x1)))).symm : (op (op x0 (op x1 x0)) (op x2 (op x1 x1))) = (d1 (op x1 (op (op x0 (op x1 x0)) (op x2 (op x1 x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e2 x1 x0 x2)) : (d1 (op x1 (op (op x0 (op x1 x0)) (op x2 (op x1 x1)))) x1) = (d1 x0 x1)))
  have e19 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) h))) (e7 x0 x0).symm) : (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) x0)) = (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) (d1 (op x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) h))) (e5 (op x0 x0) x0).symm) : (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) (d1 (op x0 x0) x0))) = (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) (op (op (op x0 x0) (op x0 (op x0 x0))) (op (op x0 x0) (op x0 x0))))))).trans ((e2 (op x0 x0) x1 (op (op x0 x0) (op x0 (op x0 x0)))) : (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) (op (op (op x0 x0) (op x0 (op x0 x0))) (op (op x0 x0) (op x0 x0))))) = x1))
  obtain ⟨d3, e48⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op x0 (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e50 : ∀ (x0 x1 : M), (op (op x0 x0) (op (d3 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x0))) (e48 x1 x0)) : (op (op x0 x0) (op (d3 x1 x0) x0)) = (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) x0))).trans ((e19 x0 x1) : (op (op x0 x0) (op (op x1 (op (op x0 x0) x1)) x0)) = x1))
  have e65 : ∀ (x0 x2 : M), (op (d3 (op (op x0 x0) x2) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (d3 h x0) x0), (e50 x0 h)⟩) (op (d3 (op (op x0 x0) x2) x0) x0) x2 (e50 x0 (op (op x0 x0) x2))
  have e66 : ∀ (x0 x1 : M), (op (d3 (op (op x0 x0) x1) x0) x0) = x1 := fun x0 x1 => ((e65 x0 x1) : (op (d3 (op (op x0 x0) x1) x0) x0) = x1)
  have e116 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) x2) = (d1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) h)) (e66 (op x1 x1) x2).symm) : (op (op x0 (op x1 x0)) x2) = (op (op x0 (op x1 x0)) (op (d3 (op (op (op x1 x1) (op x1 x1)) x2) (op x1 x1)) (op x1 x1)))).trans ((e16 x0 x1 (d3 (op (op (op x1 x1) (op x1 x1)) x2) (op x1 x1))) : (op (op x0 (op x1 x0)) (op (d3 (op (op (op x1 x1) (op x1 x1)) x2) (op x1 x1)) (op x1 x1))) = (d1 x0 x1)))
  have e213 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = x2 := fun x0 x1 x2 => (((e116 x0 x1 (d1 x2 (op x0 (op x1 x0)))).symm : (d1 x0 x1) = (op (op x0 (op x1 x0)) (d1 x2 (op x0 (op x1 x0))))).trans ((e6 (op x0 (op x1 x0)) x2) : (op (op x0 (op x1 x0)) (d1 x2 (op x0 (op x1 x0)))) = x2))
  intro ua ub
  exact (e213 ua ua ua).symm.trans (e213 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op x2 (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
