import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) (op x1 x1)) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) (op x1 x1)) x0) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) (op x0 x0)) x1) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) (op x0 x0)) x1) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 (op x3 x0)) x2) (op x0 x0)) (op x3 x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op (op x0 h) x2) (op x0 x0)) h) x0), (e2 x0 h x2)⟩) (op (op (op (op (op x0 (op x3 x0)) x2) (op x0 x0)) (op x3 x0)) x0) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op (op x1 x0) x0) (op x1 x1)) x0) x1) := ⟨fun x0 x1 => (op (op (op (op (op x1 x0) x0) (op x1 x1)) x0) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op (op x1 x0) x0) (op x1 x1)) x0) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op (op x1 x0) x0) (op x1 x1)) x0) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op (op x1 (op x0 x1)) (op x0 x1)) (op x1 x1)) (op x0 x1)) x1)).trans ((e3 x1 (op x0 x1) x0) : (op (op (op (op (op x1 (op x0 x1)) (op x0 x1)) (op x1 x1)) (op x0 x1)) x1) = x0))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op (op x3 x0) x0)) x2) (op x0 x0)) (op (op x3 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) x2) (op x0 x0)) h), (e2 x0 h x2)⟩) (op (op (op (op x0 (op (op x3 x0) x0)) x2) (op x0 x0)) (op (op x3 x0) x0)) x3 (e2 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) x0) (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x1) (op x0 x0)) x1) = (d2 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op (op (op (op x0 x1) x1) (op x0 x0)) x1) = (d2 x1 x0))
  have e12 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e10 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op (op x1 x0) x0) (op x1 x1)) x0) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op (op x1 x0) x0) (op x1 x1)) x0) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e10 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) (op x1 x1)) (op (op x0 x1) x1))).trans ((e9 x1 (op (op x0 x1) x1) x0) : (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) (op x1 x1)) (op (op x0 x1) x1)) = x0))
  have e24 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e26 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) (op x0 x0)) x1) = (d2 x1 x0) := fun x0 x1 x2 => (((e13 (op (op (op (op x0 x1) x2) (op x0 x0)) x1) x0).symm : (op (op (op (op x0 x1) x2) (op x0 x0)) x1) = (d2 (op (op (op (op (op (op x0 x1) x2) (op x0 x0)) x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e2 x0 x1 x2)) : (d2 (op (op (op (op (op (op x0 x1) x2) (op x0 x0)) x1) x0) x0) x0) = (d2 x1 x0)))
  have e35 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) (op x0 x0)) = (d1 (d2 x1 x0) x1) := fun x0 x1 => (((e7 (op (op (op x0 x1) x1) (op x0 x0)) x1).symm : (op (op (op x0 x1) x1) (op x0 x0)) = (d1 (op (op (op (op x0 x1) x1) (op x0 x0)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e11 x0 x1)) : (d1 (op (op (op (op x0 x1) x1) (op x0 x0)) x1) x1) = (d1 (d2 x1 x0) x1)))
  have e54 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x0) = (op (op (op x1 x0) x2) (op x1 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e26 x1 x0 x2).symm) : (d1 (d2 x0 x1) x0) = (d1 (op (op (op (op x1 x0) x2) (op x1 x1)) x0) x0)).trans ((e7 (op (op (op x1 x0) x2) (op x1 x1)) x0) : (d1 (op (op (op (op x1 x0) x2) (op x1 x1)) x0) x0) = (op (op (op x1 x0) x2) (op x1 x1))))
  have e60 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x1) x0) (op x1 x1)) = (op (op x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e35 x1 x0).symm) : (d1 (d1 (d2 x0 x1) x0) (op x1 x1)) = (d1 (op (op (op x1 x0) x0) (op x1 x1)) (op x1 x1))).trans ((e7 (op (op x1 x0) x0) (op x1 x1)) : (d1 (op (op (op x1 x0) x0) (op x1 x1)) (op x1 x1)) = (op (op x1 x0) x0)))
  have e87 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x0 x1) x2) := fun x0 x1 x2 => ((((e60 x1 x0).symm : (op (op x0 x1) x1) = (d1 (d1 (d2 x1 x0) x1) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e54 x1 x0 x2)) : (d1 (d1 (d2 x1 x0) x1) (op x0 x0)) = (d1 (op (op (op x0 x1) x2) (op x0 x0)) (op x0 x0)))).trans ((e7 (op (op x0 x1) x2) (op x0 x0)) : (d1 (op (op (op x0 x1) x2) (op x0 x0)) (op x0 x0)) = (op (op x0 x1) x2)))
  have e88 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x1)) (e6 x0 x1).symm) : (op x0 x1) = (op (op (d1 x0 x1) x1) x1)).trans ((e87 (d1 x0 x1) x1 x2) : (op (op (d1 x0 x1) x1) x1) = (op (op (d1 x0 x1) x1) x2))).trans ((congrArg (fun (h : M) => (op h x2)) (e6 x0 x1)) : (op (op (d1 x0 x1) x1) x2) = (op x0 x2)))
  have e91 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op h x2)) (e24 x0 x1).symm) : (op (d1 x0 x1) x2) = (op (op (d2 x0 x1) x1) x2)).trans ((e87 (d2 x0 x1) x1 x2).symm : (op (op (d2 x0 x1) x1) x2) = (op (op (d2 x0 x1) x1) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e24 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (d1 x0 x1) x1))).trans ((e6 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e121 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = (d1 x0 x1) := fun x0 x1 x2 => (((e88 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) x1)).trans ((e24 x0 x1) : (op (d2 x0 x1) x1) = (d1 x0 x1)))
  have e136 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x1) = (op (op x0 x2) x3) := fun x0 x1 x2 x3 => (((e87 x0 x1 x3) : (op (op x0 x1) x1) = (op (op x0 x1) x3)).trans ((congrArg (fun (h : M) => (op h x3)) (e88 x0 x1 x2)) : (op (op x0 x1) x3) = (op (op x0 x2) x3)))
  have e224 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x2 x1) := fun x0 x1 x2 => (((((e91 (d2 x0 x1) x0 x2).symm : (d2 x0 x1) = (op (d1 (d2 x0 x1) x0) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e35 x1 x0).symm) : (op (d1 (d2 x0 x1) x0) x2) = (op (op (op (op x1 x0) x0) (op x1 x1)) x2))).trans ((congrArg (fun (h : M) => (op (op h (op x1 x1)) x2)) (e136 x1 x0 x2 x0)) : (op (op (op (op x1 x0) x0) (op x1 x1)) x2) = (op (op (op (op x1 x2) x0) (op x1 x1)) x2))).trans ((e26 x1 x2 x0) : (op (op (op (op x1 x2) x0) (op x1 x1)) x2) = (d2 x2 x1)))
  have e246 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e121 x0 x1 x0).symm : (d1 x0 x1) = (op (d2 x0 x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e224 x2 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x2 x1) x0))).trans ((e121 x2 x1 x0) : (op (d2 x2 x1) x0) = (d1 x2 x1)))
  have e251 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e91 x0 x0 x0).symm : x0 = (op (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e246 x1 x0 x0).symm) : (op (d1 x0 x0) x0) = (op (d1 x1 x0) x0))).trans ((e91 x1 x0 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e251 ua ua).symm.trans (e251 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) (op x1 x1)) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
