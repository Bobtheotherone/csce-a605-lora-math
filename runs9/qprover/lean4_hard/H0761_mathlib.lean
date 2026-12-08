import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x3) (op (op x0 (op x1 x1)) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x3) (op (op x0 (op x1 x1)) x0)) (op x1 x1)) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) (op (op x3 (op x0 x0)) x3)) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x1) x2) (op (op x3 (op x0 x0)) x3)) (op x0 x0)) = x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 (op x1 x1)) x0) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) (d1 x3 x0)) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x2) h) (op x0 x0))) (e9 x3 x0).symm) : (op (op (op (op x0 x1) x2) (d1 x3 x0)) (op x0 x0)) = (op (op (op (op x0 x1) x2) (op (op x3 (op x0 x0)) x3)) (op x0 x0))).trans ((e4 x0 x1 x2 x3) : (op (op (op (op x0 x1) x2) (op (op x3 (op x0 x0)) x3)) (op x0 x0)) = x3))
  have e16 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 x1) x2) (d1 (op x4 (op x0 x0)) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 x1) x2) (d1 h x0)), (e15 x0 x1 x2 h)⟩) (op (op (op x0 x1) x2) (d1 (op x4 (op x0 x0)) x0)) x4 (e15 x0 x1 x2 (op x4 (op x0 x0)))
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) x0) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e17 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (op x1 x0) x0) (d1 x0 x1)) (op x1 x1))).trans ((e15 x1 x0 x0 x0) : (op (op (op (op x1 x0) x0) (d1 x0 x1)) (op x1 x1)) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e17 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op x0 (op x1 x1))) (op x0 (op x1 x1))) (d1 (op x0 (op x1 x1)) x1))).trans ((e16 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (op x1 (op x0 (op x1 x1))) (op x0 (op x1 x1))) (d1 (op x0 (op x1 x1)) x1)) = x0))
  have e22 : ∀ (x0 x1 x2 x4 : M), (d1 (op (op (op (op x0 x1) x2) x4) (op x0 x0)) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) x2) h) (op x0 x0))) (fun (h : M) => ⟨(d1 h x0), (e15 x0 x1 x2 h)⟩) (d1 (op (op (op (op x0 x1) x2) x4) (op x0 x0)) x0) x4 (e15 x0 x1 x2 (op (op (op (op x0 x1) x2) x4) (op x0 x0)))
  have e23 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op (op x0 x1) x2) x3) (op x0 x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e22 x0 x1 x2 x3) : (d1 (op (op (op (op x0 x1) x2) x3) (op x0 x0)) x0) = x3)
  have e25 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1) (d1 x2 x0)) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d1 x2 x0)) (op x0 x0))) (e9 x0 x1).symm) : (op (op (d1 x0 x1) (d1 x2 x0)) (op x0 x0)) = (op (op (op (op x0 (op x1 x1)) x0) (d1 x2 x0)) (op x0 x0))).trans ((e15 x0 (op x1 x1) x0 x2) : (op (op (op (op x0 (op x1 x1)) x0) (d1 x2 x0)) (op x0 x0)) = x2))
  have e31 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = (d1 (d2 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x0 x1))) (e19 x0 x1).symm) : (op x0 (d2 x0 x1)) = (op (op (d2 x0 x1) (op x1 x1)) (d2 x0 x1))).trans ((e9 (d2 x0 x1) x1) : (op (op (d2 x0 x1) (op x1 x1)) (d2 x0 x1)) = (d1 (d2 x0 x1) x1)))
  have e61 : ∀ (x0 x1 x2 : M), (d1 (op (op (d1 x0 x1) x2) (op x0 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op (op h x2) (op x0 x0)) x0)) (e9 x0 x1).symm) : (d1 (op (op (d1 x0 x1) x2) (op x0 x0)) x0) = (d1 (op (op (op (op x0 (op x1 x1)) x0) x2) (op x0 x0)) x0)).trans ((e23 x0 (op x1 x1) x0 x2) : (d1 (op (op (op (op x0 (op x1 x1)) x0) x2) (op x0 x0)) x0) = x2))
  have e92 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (d1 x2 x0)) = (d2 x2 x0) := fun x0 x1 x2 => (((e20 (op (d1 x0 x1) (d1 x2 x0)) x0).symm : (op (d1 x0 x1) (d1 x2 x0)) = (d2 (op (op (d1 x0 x1) (d1 x2 x0)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e25 x0 x1 x2)) : (d2 (op (op (d1 x0 x1) (d1 x2 x0)) (op x0 x0)) x0) = (d2 x2 x0)))
  have e109 : ∀ (x0 x1 : M), (d2 (op x0 (d2 x1 x1)) (d1 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) (d1 x1 x1))) (e92 x1 x1 x1).symm) : (d2 (op x0 (d2 x1 x1)) (d1 x1 x1)) = (d2 (op x0 (op (d1 x1 x1) (d1 x1 x1))) (d1 x1 x1))).trans ((e20 x0 (d1 x1 x1)) : (d2 (op x0 (op (d1 x1 x1) (d1 x1 x1))) (d1 x1 x1)) = x0))
  have e144 : ∀ (x0 : M), (d2 (d1 (d2 x0 x0) x0) (d1 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x0))) (e31 x0 x0).symm) : (d2 (d1 (d2 x0 x0) x0) (d1 x0 x0)) = (d2 (op x0 (d2 x0 x0)) (d1 x0 x0))).trans ((e109 x0 x0) : (d2 (op x0 (d2 x0 x0)) (d1 x0 x0)) = x0))
  have e173 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1) x2) = (op (d1 x0 x3) x2) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e61 x0 x3 x2).symm) : (op (d1 x0 x1) x2) = (op (d1 x0 x1) (d1 (op (op (d1 x0 x3) x2) (op x0 x0)) x0))).trans ((e92 x0 x1 (op (op (d1 x0 x3) x2) (op x0 x0))) : (op (d1 x0 x1) (d1 (op (op (d1 x0 x3) x2) (op x0 x0)) x0)) = (d2 (op (op (d1 x0 x3) x2) (op x0 x0)) x0))).trans ((e20 (op (d1 x0 x3) x2) x0) : (d2 (op (op (d1 x0 x3) x2) (op x0 x0)) x0) = (op (d1 x0 x3) x2)))
  have e202 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => ((((e20 (d1 x0 x1) x0).symm : (d1 x0 x1) = (d2 (op (d1 x0 x1) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e173 x0 x2 (op x0 x0) x1).symm) : (d2 (op (d1 x0 x1) (op x0 x0)) x0) = (d2 (op (d1 x0 x2) (op x0 x0)) x0))).trans ((e20 (d1 x0 x2) x0) : (d2 (op (d1 x0 x2) (op x0 x0)) x0) = (d1 x0 x2)))
  have e215 : ∀ (x0 x1 x2 : M), (op x0 (d2 x0 x1)) = (d1 (d2 x0 x1) x2) := fun x0 x1 x2 => (((e31 x0 x1) : (op x0 (d2 x0 x1)) = (d1 (d2 x0 x1) x1)).trans ((e202 (d2 x0 x1) x1 x2) : (d1 (d2 x0 x1) x1) = (d1 (d2 x0 x1) x2)))
  have e218 : ∀ (x0 x1 x2 : M), (d2 (op x0 (d2 x1 x1)) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 (d2 x1 x1)) h)) (e202 x1 x1 x2).symm) : (d2 (op x0 (d2 x1 x1)) (d1 x1 x2)) = (d2 (op x0 (d2 x1 x1)) (d1 x1 x1))).trans ((e109 x0 x1) : (d2 (op x0 (d2 x1 x1)) (d1 x1 x1)) = x0))
  have e219 : ∀ (x0 x1 : M), (d2 (d1 (d2 x0 x0) x1) (d1 x0 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x0))) (e202 (d2 x0 x0) x0 x1).symm) : (d2 (d1 (d2 x0 x0) x1) (d1 x0 x0)) = (d2 (d1 (d2 x0 x0) x0) (d1 x0 x0))).trans ((e144 x0) : (d2 (d1 (d2 x0 x0) x0) (d1 x0 x0)) = x0))
  have e271 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (op (op x0 (d2 x2 x2)) x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 h x1)) (e109 x0 x2).symm) : (d1 x0 x1) = (d1 (d2 (op x0 (d2 x2 x2)) (d1 x2 x2)) x1)).trans ((e215 (op x0 (d2 x2 x2)) (d1 x2 x2) x1).symm : (d1 (d2 (op x0 (d2 x2 x2)) (d1 x2 x2)) x1) = (op (op x0 (d2 x2 x2)) (d2 (op x0 (d2 x2 x2)) (d1 x2 x2))))).trans ((congrArg (fun (h : M) => (op (op x0 (d2 x2 x2)) h)) (e109 x0 x2)) : (op (op x0 (d2 x2 x2)) (d2 (op x0 (d2 x2 x2)) (d1 x2 x2))) = (op (op x0 (d2 x2 x2)) x0)))
  have e516 : ∀ (x0 x1 : M), (op (d2 x0 x0) (d2 x1 x1)) = x0 := fun x0 x1 => ((((e218 (op (d2 x0 x0) (d2 x1 x1)) x0 x0).symm : (op (d2 x0 x0) (d2 x1 x1)) = (d2 (op (op (d2 x0 x0) (d2 x1 x1)) (d2 x0 x0)) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 x0 x0))) (e271 (d2 x0 x0) x0 x1).symm) : (d2 (op (op (d2 x0 x0) (d2 x1 x1)) (d2 x0 x0)) (d1 x0 x0)) = (d2 (d1 (d2 x0 x0) x0) (d1 x0 x0)))).trans ((e219 x0 x0) : (d2 (d1 (d2 x0 x0) x0) (d1 x0 x0)) = x0))
  have e532 : ∀ (x1 x2 : M), (d2 (op x2 (d2 x1 x1)) (op x2 (d2 x1 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (d2 x1 x1))) (fun (h : M) => ⟨(d2 h h), (e516 h x1)⟩) (d2 (op x2 (d2 x1 x1)) (op x2 (d2 x1 x1))) x2 (e516 (op x2 (d2 x1 x1)) x1)
  have e533 : ∀ (x0 x1 : M), (d2 (op x0 (d2 x1 x1)) (op x0 (d2 x1 x1))) = x0 := fun x0 x1 => ((e532 x1 x0) : (d2 (op x0 (d2 x1 x1)) (op x0 (d2 x1 x1))) = x0)
  have e577 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x0) h)) (e533 x1 x0).symm) : (op (d2 x0 x0) x1) = (op (d2 x0 x0) (d2 (op x1 (d2 x0 x0)) (op x1 (d2 x0 x0))))).trans ((e516 x0 (op x1 (d2 x0 x0))) : (op (d2 x0 x0) (d2 (op x1 (d2 x0 x0)) (op x1 (d2 x0 x0)))) = x0))
  have e580 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => (((e20 (d2 x0 x0) x1).symm : (d2 x0 x0) = (d2 (op (d2 x0 x0) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e577 x0 (op x1 x1))) : (d2 (op (d2 x0 x0) (op x1 x1)) x1) = (d2 x0 x1)))
  have e608 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e580 x0 x1).symm) : (op (d2 x0 x1) x2) = (op (d2 x0 x0) x2)).trans ((e577 x0 x2) : (op (d2 x0 x0) x2) = x0))
  have e609 : ∀ (x1 x2 x3 : M), (d2 (op x3 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(d2 h x1), (e608 h x1 x2)⟩) (d2 (op x3 x2) x1) x3 (e608 (op x3 x2) x1 x2)
  have e610 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => ((e609 x2 x1 x0) : (d2 (op x0 x1) x2) = x0)
  have e643 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e610 x0 x2 x0).symm) : (op x0 x1) = (op (d2 (op x0 x2) x0) x1)).trans ((e608 (op x0 x2) x0 x1) : (op (d2 (op x0 x2) x0) x1) = (op x0 x2)))
  have e657 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e23 x0 x0 x0 x0).symm : x0 = (d1 (op (op (op (op x0 x0) x0) x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 (op h (op x0 x0)) x0)) (e643 (op (op x0 x0) x0) x1 x0).symm) : (d1 (op (op (op (op x0 x0) x0) x0) (op x0 x0)) x0) = (d1 (op (op (op (op x0 x0) x0) x1) (op x0 x0)) x0))).trans ((e23 x0 x0 x0 x1) : (d1 (op (op (op (op x0 x0) x0) x1) (op x0 x0)) x0) = x1))
  intro ua ub
  exact (e657 ua ua).symm.trans (e657 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x3) (op (op x0 (op x1 x1)) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
