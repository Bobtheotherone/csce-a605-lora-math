import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x2) x1) (op (op x1 x0) (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x2) x1) (op (op x1 x0) (op x0 x0))) x1) := e0
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x1) x0) (op (op x0 x2) (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) x1) x0) (op (op x0 x2) (op x2 x2))) x0) = x2)
  obtain ⟨d1, e21⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op x0 x0)) := ⟨fun x0 x1 => (op (op x1 x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d1 x1 x0) := fun x0 x1 => ((e21 x1 x0).symm : (op (op x0 x1) (op x1 x1)) = (d1 x1 x0))
  have e77 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x1) x0) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x0) x1) x0) h) x0)) (e22 x0 x2).symm) : (op (op (op (op (op x0 x0) x1) x0) (d1 x2 x0)) x0) = (op (op (op (op (op x0 x0) x1) x0) (op (op x0 x2) (op x2 x2))) x0)).trans ((e8 x0 x1 x2) : (op (op (op (op (op x0 x0) x1) x0) (op (op x0 x2) (op x2 x2))) x0) = x2))
  have e78 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x0) x1) x0) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x0) x1) x0) (d1 h x0)), (e77 x0 x1 h)⟩) (op (op (op (op x0 x0) x1) x0) (d1 (op x3 x0) x0)) x3 (e77 x0 x1 (op x3 x0))
  obtain ⟨d2, e79⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x1) x0) x1) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op (op (op x1 x1) x0) x1) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e81 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e79 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (op (op x1 x1) x0) x1) (d1 x0 x1)) x1)).trans ((e77 x1 x0 x0) : (op (op (op (op (op x1 x1) x0) x1) (d1 x0 x1)) x1) = x0))
  have e82 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e79 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op (op x1 x1) (op x0 x1)) x1) (d1 (op x0 x1) x1))).trans ((e78 x1 (op x0 x1) x0) : (op (op (op (op x1 x1) (op x0 x1)) x1) (d1 (op x0 x1) x1)) = x0))
  have e83 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) x0) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e78 x0 x1 x2) : (op (op (op (op x0 x0) x1) x0) (d1 (op x2 x0) x0)) = x2)
  have e106 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x1 (d2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e81 x0 x1).symm) : (op x0 (op x1 x1)) = (op (op (d2 x0 x1) x1) (op x1 x1))).trans ((e22 (d2 x0 x1) x1) : (op (op (d2 x0 x1) x1) (op x1 x1)) = (d1 x1 (d2 x0 x1))))
  have e147 : ∀ (x0 x1 : M), (op (op (d1 x0 x0) x0) (d1 (op x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x0) (d1 (op x1 x0) x0))) (e22 x0 x0).symm) : (op (op (d1 x0 x0) x0) (d1 (op x1 x0) x0)) = (op (op (op (op x0 x0) (op x0 x0)) x0) (d1 (op x1 x0) x0))).trans ((e83 x0 (op x0 x0) x1) : (op (op (op (op x0 x0) (op x0 x0)) x0) (d1 (op x1 x0) x0)) = x1))
  have e242 : ∀ (x0 x1 : M), (op (d1 x0 x0) x0) = (d2 x1 (d1 (op x1 x0) x0)) := fun x0 x1 => (((e82 (op (d1 x0 x0) x0) (d1 (op x1 x0) x0)).symm : (op (d1 x0 x0) x0) = (d2 (op (op (d1 x0 x0) x0) (d1 (op x1 x0) x0)) (d1 (op x1 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x1 x0) x0))) (e147 x0 x1)) : (d2 (op (op (d1 x0 x0) x0) (d1 (op x1 x0) x0)) (d1 (op x1 x0) x0)) = (d2 x1 (d1 (op x1 x0) x0))))
  have e278 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = (op (d1 x0 x0) x0) := fun x0 x1 => ((((e82 (op (op (op x0 x0) x1) x0) (d1 x0 x0)).symm : (op (op (op x0 x0) x1) x0) = (d2 (op (op (op (op x0 x0) x1) x0) (d1 x0 x0)) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d2 (op (op (op (op x0 x0) x1) x0) (d1 x0 x0)) (d1 h x0))) (e77 x0 x1 x0).symm) : (d2 (op (op (op (op x0 x0) x1) x0) (d1 x0 x0)) (d1 x0 x0)) = (d2 (op (op (op (op x0 x0) x1) x0) (d1 x0 x0)) (d1 (op (op (op (op (op x0 x0) x1) x0) (d1 x0 x0)) x0) x0)))).trans ((e242 x0 (op (op (op (op x0 x0) x1) x0) (d1 x0 x0))).symm : (d2 (op (op (op (op x0 x0) x1) x0) (d1 x0 x0)) (d1 (op (op (op (op (op x0 x0) x1) x0) (d1 x0 x0)) x0) x0)) = (op (d1 x0 x0) x0)))
  have e319 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x0 x0) := fun x0 x1 => ((((e82 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d2 (op (op (op x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e278 x0 x1)) : (d2 (op (op (op x0 x0) x1) x0) x0) = (d2 (op (d1 x0 x0) x0) x0))).trans ((e82 (d1 x0 x0) x0) : (d2 (op (d1 x0 x0) x0) x0) = (d1 x0 x0)))
  have e327 : ∀ (x0 x1 : M), (d2 (d1 x0 x0) x1) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e319 x0 x1).symm) : (d2 (d1 x0 x0) x1) = (d2 (op (op x0 x0) x1) x1)).trans ((e82 (op x0 x0) x1) : (d2 (op (op x0 x0) x1) x1) = (op x0 x0)))
  have e337 : ∀ (x0 x1 : M), (op x0 x0) = (op (d1 x1 x1) x1) := fun x0 x1 => (((e327 x0 (d1 (op (d1 x0 x0) x1) x1)).symm : (op x0 x0) = (d2 (d1 x0 x0) (d1 (op (d1 x0 x0) x1) x1))).trans ((e242 x1 (d1 x0 x0)).symm : (d2 (d1 x0 x0) (d1 (op (d1 x0 x0) x1) x1)) = (op (d1 x1 x1) x1)))
  have e339 : ∀ (x0 x1 : M), (d2 (op (d1 x0 x0) x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e337 x1 x0).symm) : (d2 (op (d1 x0 x0) x0) x1) = (d2 (op x1 x1) x1)).trans ((e82 x1 x1) : (d2 (op x1 x1) x1) = x1))
  have e355 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((e82 (d1 x0 x0) x0).symm : (d1 x0 x0) = (d2 (op (d1 x0 x0) x0) x0)).trans ((e339 x0 x0) : (d2 (op (d1 x0 x0) x0) x0) = x0))
  have e364 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e337 x0 x0)) : (d2 (op x0 x0) x1) = (d2 (op (d1 x0 x0) x0) x1)).trans ((e339 x0 x1) : (d2 (op (d1 x0 x0) x0) x1) = x1))
  have e370 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (d2 h x1)) (e355 x0).symm) : (d2 x0 x1) = (d2 (d1 x0 x0) x1)).trans ((congrArg (fun (h : M) => (d2 (d1 x0 h) x1)) (e82 x0 x0).symm) : (d2 (d1 x0 x0) x1) = (d2 (d1 x0 (d2 (op x0 x0) x0)) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e106 (op x0 x0) x0).symm) : (d2 (d1 x0 (d2 (op x0 x0) x0)) x1) = (d2 (op (op x0 x0) (op x0 x0)) x1))).trans ((e364 (op x0 x0) x1) : (d2 (op (op x0 x0) (op x0 x0)) x1) = x1))
  have e375 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e370 x1 x0).symm) : (op x0 x0) = (op (d2 x1 x0) x0)).trans ((e81 x1 x0) : (op (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e375 ua ua).symm.trans (e375 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x2) x1) (op (op x1 x0) (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
