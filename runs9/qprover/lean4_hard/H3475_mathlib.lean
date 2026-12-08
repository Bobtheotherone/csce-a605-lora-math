import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 (op (op x1 (op x0 x2)) x3))) x0) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 (op (op x1 (op x0 x2)) x3))) x0) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x0 (op (op x0 (op x1 x2)) x3))) x1) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op x0 (op (op x0 (op x1 x2)) x3))) x1) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x0 (op (op x0 (op (op x4 x0) x2)) x3))) (op x4 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 (op (op x0 (op h x2)) x3))) h), (e2 x0 h x2 x3)⟩) (op (op x0 (op x0 (op (op x0 (op (op x4 x0) x2)) x3))) (op x4 x0)) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x1 (op (op x1 (op x0 x0)) x0))) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 (op (op x1 (op x0 x0)) x0))) x0), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op x0 (op x0 (op (op x0 (op x1 x1)) x1))) x1) = (d1 x1 x0) := fun x0 x1 => ((e4 x1 x0).symm : (op (op x0 (op x0 (op (op x0 (op x1 x1)) x1))) x1) = (d1 x1 x0))
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op x1 (op (op x1 (op x0 x0)) x0))) x0) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op x1 (op x1 (op (op x1 (op x0 x0)) x0))) x0) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op x1 (op (op x1 (op (op x0 x1) (op x0 x1))) (op x0 x1)))) (op x0 x1))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op x1 (op (op x1 (op (op x0 x1) (op x0 x1))) (op x0 x1)))) (op x0 x1)) = x0))
  have e15 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 (d1 x1 x0))) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) x0) x0)) (e5 x0 x1).symm) : (op (op (op x0 (op x0 (d1 x1 x0))) x0) x0) = (op (op (op x0 (op x0 (op (op x0 (op x0 (op (op x0 (op x1 x1)) x1))) x1))) x0) x0)).trans ((e2 x0 x0 (op (op x0 (op x1 x1)) x1) x1) : (op (op (op x0 (op x0 (op (op x0 (op x0 (op (op x0 (op x1 x1)) x1))) x1))) x0) x0) = x0))
  have e20 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 x1)) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) x0) x0)) (e7 x1 x0).symm) : (op (op (op x0 (op x0 x1)) x0) x0) = (op (op (op x0 (op x0 (d1 (op x1 x0) x0))) x0) x0)).trans ((e15 x0 (op x1 x0)) : (op (op (op x0 (op x0 (d1 (op x1 x0) x0))) x0) x0) = x0))
  have e25 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = (d1 x0 x0) := fun x0 x1 => (((e7 (op (op x0 (op x0 x1)) x0) x0).symm : (op (op x0 (op x0 x1)) x0) = (d1 (op (op (op x0 (op x0 x1)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e20 x0 x1)) : (d1 (op (op (op x0 (op x0 x1)) x0) x0) x0) = (d1 x0 x0)))
  have e29 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d1 (d1 x0 x0) x0) := fun x0 x1 => (((e7 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e25 x0 x1)) : (d1 (op (op x0 (op x0 x1)) x0) x0) = (d1 (d1 x0 x0) x0)))
  have e31 : ∀ (x0 x1 : M), (op (op (d1 (d1 x0 x0) x0) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x0)) (e29 x0 (op (op x0 (op x1 x0)) x0)).symm) : (op (op (d1 (d1 x0 x0) x0) x1) x0) = (op (op (op x0 (op x0 (op (op x0 (op x1 x0)) x0))) x1) x0)).trans ((e2 x0 x1 x0 x0) : (op (op (op x0 (op x0 (op (op x0 (op x1 x0)) x0))) x1) x0) = x1))
  have e36 : ∀ (x0 x2 : M), (op (d1 (d1 x0 x0) x0) (op x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (d1 (d1 x0 x0) x0) h), (e31 x0 h)⟩) (op (d1 (d1 x0 x0) x0) (op x2 x0)) x2 (e31 x0 (op x2 x0))
  have e37 : ∀ (x0 x1 : M), (op (d1 (d1 x0 x0) x0) (op x1 x0)) = x1 := fun x0 x1 => ((e36 x0 x1) : (op (d1 (d1 x0 x0) x0) (op x1 x0)) = x1)
  have e47 : ∀ (x0 : M), (d1 x0 (d1 (d1 x0 x0) x0)) = x0 := fun x0 => ((((((e5 (d1 (d1 x0 x0) x0) x0).symm : (d1 x0 (d1 (d1 x0 x0) x0)) = (op (op (d1 (d1 x0 x0) x0) (op (d1 (d1 x0 x0) x0) (op (op (d1 (d1 x0 x0) x0) (op x0 x0)) x0))) x0)).trans ((congrArg (fun (h : M) => (op (op (d1 (d1 x0 x0) x0) h) x0)) (e37 x0 (op (d1 (d1 x0 x0) x0) (op x0 x0)))) : (op (op (d1 (d1 x0 x0) x0) (op (d1 (d1 x0 x0) x0) (op (op (d1 (d1 x0 x0) x0) (op x0 x0)) x0))) x0) = (op (op (d1 (d1 x0 x0) x0) (op (d1 (d1 x0 x0) x0) (op x0 x0))) x0))).trans ((congrArg (fun (h : M) => (op (op (d1 (d1 x0 x0) x0) h) x0)) (e37 x0 x0)) : (op (op (d1 (d1 x0 x0) x0) (op (d1 (d1 x0 x0) x0) (op x0 x0))) x0) = (op (op (d1 (d1 x0 x0) x0) x0) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e6 (d1 x0 x0) x0)) : (op (op (d1 (d1 x0 x0) x0) x0) x0) = (op (d1 x0 x0) x0))).trans ((e6 x0 x0) : (op (d1 x0 x0) x0) = x0))
  have e56 : ∀ (x0 x1 : M), (d1 x0 (op x0 (op x0 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e29 x0 x1)) : (d1 x0 (op x0 (op x0 x1))) = (d1 x0 (d1 (d1 x0 x0) x0))).trans ((e47 x0) : (d1 x0 (d1 (d1 x0 x0) x0)) = x0))
  have e69 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 (op x0 x1)))) (e56 x0 x1).symm) : (op x0 (op x0 (op x0 x1))) = (op (d1 x0 (op x0 (op x0 x1))) (op x0 (op x0 x1)))).trans ((e6 x0 (op x0 (op x0 x1))) : (op (d1 x0 (op x0 (op x0 x1))) (op x0 (op x0 x1))) = x0))
  have e71 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op h x1) x0)) (e69 x0 (op x1 x0)).symm) : (op (op x0 x1) x0) = (op (op (op x0 (op x0 (op x0 (op x1 x0)))) x1) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) x1) x0)) (e69 (op x0 (op x1 x0)) x0).symm) : (op (op (op x0 (op x0 (op x0 (op x1 x0)))) x1) x0) = (op (op (op x0 (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x1 x0)) (op (op x0 (op x1 x0)) x0))))) x1) x0))).trans ((e2 x0 x1 x0 (op (op x0 (op x1 x0)) (op (op x0 (op x1 x0)) x0))) : (op (op (op x0 (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x1 x0)) (op (op x0 (op x1 x0)) x0))))) x1) x0) = x1))
  have e75 : ∀ (x0 x2 : M), (op x0 (op x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 h), (e71 x0 h)⟩) (op x0 (op x2 x0)) x2 (e71 x0 (op x2 x0))
  have e76 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = x1 := fun x0 x1 => ((e75 x0 x1) : (op x0 (op x1 x0)) = x1)
  have e91 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((e71 x0 (op x0 x1)).symm : (op x0 x1) = (op (op x0 (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e69 x0 x1).symm) : (op (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) (op x0 (op x0 (op x0 x1)))))).trans ((e76 (op x0 (op x0 x1)) x0) : (op (op x0 (op x0 x1)) (op x0 (op x0 (op x0 x1)))) = x0))
  have e93 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e91 x0 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e91 x0 x1).symm) : (op x0 x0) = (op (op x0 x1) x0))).trans ((e71 x0 x1) : (op (op x0 x1) x0) = x1))
  intro ua ub
  exact (e93 ua ua).symm.trans (e93 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 (op (op x1 (op x0 x2)) x3))) x0) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
