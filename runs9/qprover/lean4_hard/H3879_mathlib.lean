import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op (op (op x0 x1) (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op (op (op x0 x1) (op x2 x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op (op x1 x0) (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x1 (op (op (op x1 x0) (op x2 x1)) x0))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op x0 x3) (op (op (op (op x0 x3) x0) (op x2 (op x0 x3))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op (op (op h x0) (op x2 h)) x0)), (e4 x0 h x2)⟩) (op (op x0 x3) (op (op (op (op x0 x3) x0) (op x2 (op x0 x3))) x0)) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op (op x0 x1) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x0 (op (op (op x0 x1) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op (op (op x0 x1) (op x0 x0)) x1)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op (op (op x0 x1) (op x0 x0)) x1)) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op (op (op x1 x0) (op x1 x1)) x0)))).trans ((e4 x0 x1 x1) : (op x0 (op x1 (op (op (op x1 x0) (op x1 x1)) x0))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op (op (op (op x0 x1) x0) (op (op x0 x1) (op x0 x1))) x0))).trans ((e7 x0 (op x0 x1) x1) : (op (op x0 x1) (op (op (op (op x0 x1) x0) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e20 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x0))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 (op h x0)))) (e11 x1 x0).symm) : (op x0 (op x1 (op x0 x0))) = (op x0 (op x1 (op (d1 (op x1 x0) x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x1 (op h x0)))) (e9 (op x1 x0) x1).symm) : (op x0 (op x1 (op (d1 (op x1 x0) x1) x0))) = (op x0 (op x1 (op (op (op x1 x0) (op (op (op (op x1 x0) x1) (op (op x1 x0) (op x1 x0))) x1)) x0))))).trans ((e4 x0 x1 (op (op (op x1 x0) x1) (op (op x1 x0) (op x1 x0)))) : (op x0 (op x1 (op (op (op x1 x0) (op (op (op (op x1 x0) x1) (op (op x1 x0) (op x1 x0))) x1)) x0))) = x1))
  have e26 : ∀ (x0 x2 : M), (op (op x0 x2) (op x0 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 x0)), (e20 x0 h)⟩) (op (op x0 x2) (op x0 x0)) x2 (e20 x0 (op x0 x2))
  have e27 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = x1 := fun x0 x1 => ((e26 x0 x1) : (op (op x0 x1) (op x0 x0)) = x1)
  have e31 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((e11 x1 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d1 (op x1 (op x0 (op x1 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e20 x1 x0)) : (d1 (op x1 (op x0 (op x1 x1))) x1) = (d1 x0 x1)))
  have e39 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x1 (op x0 x1)) := fun x0 x1 => (((e11 (op x0 x1) (op x0 x0)).symm : (op x0 x0) = (d1 (op (op x0 x1) (op x0 x0)) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e27 x0 x1)) : (d1 (op (op x0 x1) (op x0 x0)) (op x0 x1)) = (d1 x1 (op x0 x1))))
  have e40 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x1 h))) (e27 x0 x0).symm) : (op (op x0 x0) (op x1 x0)) = (op (op x0 x0) (op x1 (op (op x0 x0) (op x0 x0))))).trans ((e20 (op x0 x0) x1) : (op (op x0 x0) (op x1 (op (op x0 x0) (op x0 x0)))) = x1))
  have e52 : ∀ (x0 x1 : M), (d1 x0 (op (op x1 x1) x0)) = x1 := fun x0 x1 => ((((e39 (op x1 x1) x0).symm : (d1 x0 (op (op x1 x1) x0)) = (op (op x1 x1) (op x1 x1))).trans ((e31 (op x1 x1) x1) : (op (op x1 x1) (op x1 x1)) = (d1 (op x1 x1) x1))).trans ((e11 x1 x1) : (d1 (op x1 x1) x1) = x1))
  have e59 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e40 x0 x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (op (op x0 x0) (op x1 x0)) x0)))).trans ((e4 x0 x0 x1) : (op x0 (op x0 (op (op (op x0 x0) (op x1 x0)) x0))) = x0))
  have e115 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => (((((e11 (op x1 x1) (d1 x0 x1)).symm : (d1 x0 x1) = (d1 (op (op x1 x1) (d1 x0 x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (d1 (op (op x1 x1) h) (op x1 x1))) (e31 x0 x1).symm) : (d1 (op (op x1 x1) (d1 x0 x1)) (op x1 x1)) = (d1 (op (op x1 x1) (op x0 (op x1 x1))) (op x1 x1)))).trans ((congrArg (fun (h : M) => (d1 (op (op x1 x1) (op x0 (op x1 x1))) h)) (e59 (op x1 x1) x0).symm) : (d1 (op (op x1 x1) (op x0 (op x1 x1))) (op x1 x1)) = (d1 (op (op x1 x1) (op x0 (op x1 x1))) (op (op x1 x1) (op (op x1 x1) (op x0 (op x1 x1))))))).trans ((e52 (op (op x1 x1) (op x0 (op x1 x1))) x1) : (d1 (op (op x1 x1) (op x0 (op x1 x1))) (op (op x1 x1) (op (op x1 x1) (op x0 (op x1 x1))))) = x1))
  have e117 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e115 x1 x0).symm) : (op x0 x0) = (op x0 (d1 x1 x0))).trans ((e10 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e117 ua ua).symm.trans (e117 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op (op (op x0 x1) (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
