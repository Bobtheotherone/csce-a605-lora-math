import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x2) (op x1 x3))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x2) (op x1 x3))) (op x1 x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) (op x0 x3))) (op x0 x1)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x2) (op x0 x3))) (op x0 x1)) x0) = x1)
  have e7 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op x4 x0) x2) (op x0 x3))) (op x0 (op x4 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h x2) (op x0 x3))) (op x0 h)), (e4 x0 h x2 x3)⟩) (op (op x0 (op (op (op x4 x0) x2) (op x0 x3))) (op x0 (op x4 x0))) x4 (e4 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 x0) (op x1 x0))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) (op x1 x0))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op (op x1 x1) (op x0 x1))) (op x0 x1)) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op x0 (op (op x1 x1) (op x0 x1))) (op x0 x1)) = (d1 x1 x0))
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 x0) (op x1 x0))) (op x1 x0)) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op x1 (op (op x0 x0) (op x1 x0))) (op x1 x0)) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x1 (op x0 x1)))) (op x1 (op x0 x1)))).trans ((e7 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x1 (op x0 x1)))) (op x1 (op x0 x1))) = x0))
  have e12 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x0) x2) (op x0 x3))) (op x0 (op x1 x0))) = x1 := fun x0 x1 x2 x3 => ((e7 x0 x2 x3 x1) : (op (op x0 (op (op (op x1 x0) x2) (op x0 x3))) (op x0 (op x1 x0))) = x1)
  have e22 : ∀ (x0 x1 : M), (op (op (op x0 (d1 x1 x0)) (op x0 x0)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op x0 x0)) x0)) (e9 x0 x1).symm) : (op (op (op x0 (d1 x1 x0)) (op x0 x0)) x0) = (op (op (op x0 (op (op x0 (op (op x1 x1) (op x0 x1))) (op x0 x1))) (op x0 x0)) x0)).trans ((e4 x0 x0 (op (op x1 x1) (op x0 x1)) x1) : (op (op (op x0 (op (op x0 (op (op x1 x1) (op x0 x1))) (op x0 x1))) (op x0 x0)) x0) = x0))
  have e32 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x0 x0)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op x0 x0)) x0)) (e11 x1 x0).symm) : (op (op (op x0 x1) (op x0 x0)) x0) = (op (op (op x0 (d1 (op x1 x0) x0)) (op x0 x0)) x0)).trans ((e22 x0 (op x1 x0)) : (op (op (op x0 (d1 (op x1 x0) x0)) (op x0 x0)) x0) = x0))
  have e40 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d1 x0 x0) := fun x0 x1 => (((e11 (op (op x0 x1) (op x0 x0)) x0).symm : (op (op x0 x1) (op x0 x0)) = (d1 (op (op (op x0 x1) (op x0 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e32 x0 x1)) : (d1 (op (op (op x0 x1) (op x0 x0)) x0) x0) = (d1 x0 x0)))
  have e47 : ∀ (x0 x1 : M), (op x0 x1) = (d1 (d1 x0 x0) (op x0 x0)) := fun x0 x1 => (((e11 (op x0 x1) (op x0 x0)).symm : (op x0 x1) = (d1 (op (op x0 x1) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e40 x0 x1)) : (d1 (op (op x0 x1) (op x0 x0)) (op x0 x0)) = (d1 (d1 x0 x0) (op x0 x0))))
  have e56 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x0) (op x0 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e47 x0 x1).symm) : (d1 (d1 (d1 x0 x0) (op x0 x0)) x1) = (d1 (op x0 x1) x1)).trans ((e11 x0 x1) : (d1 (op x0 x1) x1) = x0))
  have e61 : ∀ (x1 x2 : M), (d1 (d1 (d1 x2 x1) (d1 x2 x1)) (op (d1 x2 x1) (d1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(d1 (d1 h h) (op h h)), (e56 h x1)⟩) (d1 (d1 (d1 x2 x1) (d1 x2 x1)) (op (d1 x2 x1) (d1 x2 x1))) x2 (e56 (d1 x2 x1) x1)
  obtain ⟨d2, e62⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 (d1 x0 x0) (op x0 x0)) := ⟨fun x0 => (d1 (d1 x0 x0) (op x0 x0)), fun x0 => rfl⟩
  have e63 : ∀ (x0 : M), (d1 (d1 x0 x0) (op x0 x0)) = (d2 x0) := fun x0 => ((e62 x0).symm : (d1 (d1 x0 x0) (op x0 x0)) = (d2 x0))
  have e64 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e62 x0)) : (d1 (d2 x0) x1) = (d1 (d1 (d1 x0 x0) (op x0 x0)) x1)).trans ((e56 x0 x1) : (d1 (d1 (d1 x0 x0) (op x0 x0)) x1) = x0))
  have e65 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = x0 := fun x0 x1 => (((e62 (d1 x0 x1)) : (d2 (d1 x0 x1)) = (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (op (d1 x0 x1) (d1 x0 x1)))).trans ((e61 x1 x0) : (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (op (d1 x0 x1) (d1 x0 x1))) = x0))
  have e72 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e64 x0 x1).symm) : (op x0 x1) = (op (d1 (d2 x0) x1) x1)).trans ((e10 (d2 x0) x1) : (op (d1 (d2 x0) x1) x1) = (d2 x0)))
  have e81 : ∀ (x0 : M), (d1 x0 x0) = (d2 (d2 x0)) := fun x0 => (((e65 (d1 x0 x0) (op x0 x0)).symm : (d1 x0 x0) = (d2 (d1 (d1 x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d2 h)) (e63 x0)) : (d2 (d1 (d1 x0 x0) (op x0 x0))) = (d2 (d2 x0))))
  have e82 : ∀ (x0 : M), (d2 (d2 (d2 x0))) = x0 := fun x0 => (((e81 (d2 x0)).symm : (d2 (d2 (d2 x0))) = (d1 (d2 x0) (d2 x0))).trans ((e64 x0 (d2 x0)) : (d1 (d2 x0) (d2 x0)) = x0))
  have e85 : ∀ (x0 x1 : M), (d2 (d2 x0)) = x1 := fun x0 x1 => (((((((((((e72 (d2 x0) (d2 x0)).symm : (d2 (d2 x0)) = (op (d2 x0) (d2 x0))).trans ((congrArg (fun (h : M) => (op (d2 x0) h)) (e72 x0 (d2 x1)).symm) : (op (d2 x0) (d2 x0)) = (op (d2 x0) (op x0 (d2 x1))))).trans ((congrArg (fun (h : M) => (op (d2 x0) (op x0 h))) (e72 x1 x0).symm) : (op (d2 x0) (op x0 (d2 x1))) = (op (d2 x0) (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op h (op x0 (op x1 x0)))) (e72 x0 x1).symm) : (op (d2 x0) (op x0 (op x1 x0))) = (op (op x0 x1) (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op x0 (op x1 x0)))) (e82 x1).symm) : (op (op x0 x1) (op x0 (op x1 x0))) = (op (op x0 (d2 (d2 (d2 x1)))) (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op x0 (op x1 x0)))) (e72 (d2 (d2 x1)) (d2 x0)).symm) : (op (op x0 (d2 (d2 (d2 x1)))) (op x0 (op x1 x0))) = (op (op x0 (op (d2 (d2 x1)) (d2 x0))) (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op (d2 (d2 x1)) h)) (op x0 (op x1 x0)))) (e72 x0 x0).symm) : (op (op x0 (op (d2 (d2 x1)) (d2 x0))) (op x0 (op x1 x0))) = (op (op x0 (op (d2 (d2 x1)) (op x0 x0))) (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op h (op x0 x0))) (op x0 (op x1 x0)))) (e72 (d2 x1) x0).symm) : (op (op x0 (op (d2 (d2 x1)) (op x0 x0))) (op x0 (op x1 x0))) = (op (op x0 (op (op (d2 x1) x0) (op x0 x0))) (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op h x0) (op x0 x0))) (op x0 (op x1 x0)))) (e72 x1 x0).symm) : (op (op x0 (op (op (d2 x1) x0) (op x0 x0))) (op x0 (op x1 x0))) = (op (op x0 (op (op (op x1 x0) x0) (op x0 x0))) (op x0 (op x1 x0))))).trans ((e12 x0 x1 x0 x0) : (op (op x0 (op (op (op x1 x0) x0) (op x0 x0))) (op x0 (op x1 x0))) = x1))
  intro ua ub
  exact (e85 ua ua).symm.trans (e85 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x2) (op x1 x3))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
