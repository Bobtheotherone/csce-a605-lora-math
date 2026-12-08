import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x2 x3) (op x2 x3))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x2 x3) (op x2 x3))) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x0) (op (op x1 (op (op x2 x3) (op x2 x3))) x1)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 x0) (op (op x1 (op (op x2 x3) (op x2 x3))) x1)) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op (op x1 x2) (op x1 x2))) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op (op x1 x2) (op x1 x2))) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) (op x1 x2))) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 (op (op x1 x2) (op x1 x2))) x0) = (d1 x0 x1 x2))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x0) (d1 x1 x2 x3)) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e9 x1 x2 x3).symm) : (op (op (op x0 x0) (d1 x1 x2 x3)) x0) = (op (op (op x0 x0) (op (op x1 (op (op x2 x3) (op x2 x3))) x1)) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 x0) (op (op x1 (op (op x2 x3) (op x2 x3))) x1)) x0) = x1))
  have e16 : ∀ (x0 x2 x3 x4 : M), (op (op x0 x0) (d1 (op x4 x0) x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (d1 h x2 x3)), (e15 x0 h x2 x3)⟩) (op (op x0 x0) (d1 (op x4 x0) x2 x3)) x4 (e15 x0 (op x4 x0) x2 x3)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x1) (d1 x0 x0 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (d1 x0 x0 x0)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 x1) (d1 x0 x0 x0)) x1)).trans ((e15 x1 x0 x0 x0) : (op (op (op x1 x1) (d1 x0 x0 x0)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 x1) (d1 (op x0 x1) (op x0 x1) (op x0 x1)))).trans ((e16 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 x1) (d1 (op x0 x1) (op x0 x1) (op x0 x1))) = x0))
  have e22 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op (op x0 x0) x4) x0) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(d1 h x2 x3), (e15 x0 h x2 x3)⟩) (d1 (op (op (op x0 x0) x4) x0) x2 x3) x4 (e15 x0 (op (op (op x0 x0) x4) x0) x2 x3)
  have e23 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x0) x1) x0) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e22 x0 x2 x3 x1) : (d1 (op (op (op x0 x0) x1) x0) x2 x3) = x1)
  have e28 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 x2) x2) = (op (op x0 (op x1 x1)) x0) := fun x0 x1 x2 => ((((e9 x0 (d2 x1 x2) x2).symm : (d1 x0 (d2 x1 x2) x2) = (op (op x0 (op (op (d2 x1 x2) x2) (op (d2 x1 x2) x2))) x0)).trans ((congrArg (fun (h : M) => (op (op x0 (op h (op (d2 x1 x2) x2))) x0)) (e19 x1 x2)) : (op (op x0 (op (op (d2 x1 x2) x2) (op (d2 x1 x2) x2))) x0) = (op (op x0 (op x1 (op (d2 x1 x2) x2))) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op x1 h)) x0)) (e19 x1 x2)) : (op (op x0 (op x1 (op (d2 x1 x2) x2))) x0) = (op (op x0 (op x1 x1)) x0)))
  have e31 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (d1 x1 x2 x3)) = (d2 x1 x0) := fun x0 x1 x2 x3 => (((e20 (op (op x0 x0) (d1 x1 x2 x3)) x0).symm : (op (op x0 x0) (d1 x1 x2 x3)) = (d2 (op (op (op x0 x0) (d1 x1 x2 x3)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e15 x0 x1 x2 x3)) : (d2 (op (op (op x0 x0) (d1 x1 x2 x3)) x0) x0) = (d2 x1 x0)))
  have e42 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2) = (d1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e15 x0 x0 x3 x4).symm) : (d1 x0 x1 x2) = (d1 (op (op (op x0 x0) (d1 x0 x3 x4)) x0) x1 x2)).trans ((e23 x0 (d1 x0 x3 x4) x1 x2) : (d1 (op (op (op x0 x0) (d1 x0 x3 x4)) x0) x1 x2) = (d1 x0 x3 x4)))
  have e194 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (op (op x0 (op x3 x3)) x0) := fun x0 x1 x2 x3 => (((e42 x0 (d2 x3 x0) x0 x1 x2).symm : (d1 x0 x1 x2) = (d1 x0 (d2 x3 x0) x0)).trans ((e28 x0 x3 x0) : (d1 x0 (d2 x3 x0) x0) = (op (op x0 (op x3 x3)) x0)))
  have e232 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x1)) = (d2 (d1 x0 x2 x3) x0) := fun x0 x1 x2 x3 => (((e20 (op x0 (op x1 x1)) x0).symm : (op x0 (op x1 x1)) = (d2 (op (op x0 (op x1 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e194 x0 x2 x3 x1).symm) : (d2 (op (op x0 (op x1 x1)) x0) x0) = (d2 (d1 x0 x2 x3) x0)))
  have e384 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (op x0 (op x2 x2)) := fun x0 x1 x2 => ((((e20 (op x0 (op x1 x1)) x0).symm : (op x0 (op x1 x1)) = (d2 (op (op x0 (op x1 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e28 x0 x1 x0).symm) : (d2 (op (op x0 (op x1 x1)) x0) x0) = (d2 (d1 x0 (d2 x1 x0) x0) x0))).trans ((e232 x0 x2 (d2 x1 x0) x0).symm : (d2 (d1 x0 (d2 x1 x0) x0) x0) = (op x0 (op x2 x2))))
  have e399 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e23 x0 (op x0 x0) x0 x0).symm : (op x0 x0) = (d1 (op (op (op x0 x0) (op x0 x0)) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op h x0) x0 x0)) (e384 (op x0 x0) x1 x0).symm) : (d1 (op (op (op x0 x0) (op x0 x0)) x0) x0 x0) = (d1 (op (op (op x0 x0) (op x1 x1)) x0) x0 x0))).trans ((e23 x0 (op x1 x1) x0 x0) : (d1 (op (op (op x0 x0) (op x1 x1)) x0) x0 x0) = (op x1 x1)))
  have e434 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e399 x1 x0).symm) : (d2 (op x0 x0) x1) = (d2 (op x1 x1) x1)).trans ((e20 x1 x1) : (d2 (op x1 x1) x1) = x1))
  have e439 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e31 x1 x0 x0 x0).symm : (d2 x0 x1) = (op (op x1 x1) (d1 x0 x0 x0))).trans ((congrArg (fun (h : M) => (op h (d1 x0 x0 x0))) (e399 x2 x1).symm) : (op (op x1 x1) (d1 x0 x0 x0)) = (op (op x2 x2) (d1 x0 x0 x0)))).trans ((e31 x2 x0 x0 x0) : (op (op x2 x2) (d1 x0 x0 x0)) = (d2 x0 x2)))
  have e479 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e434 x0 x0).symm : x0 = (d2 (op x0 x0) x0)).trans ((e439 (op x0 x0) x0 x1) : (d2 (op x0 x0) x0) = (d2 (op x0 x0) x1))).trans ((e434 x0 x1) : (d2 (op x0 x0) x1) = x1))
  intro ua ub
  exact (e479 ua ua).symm.trans (e479 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x2 x3) (op x2 x3))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
