import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x3) (op x0 x1)) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x3) (op x0 x1)) x0) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) (op x3 x0)) x3) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op (op x0 x1) x2) (op x3 x0)) x3) x0) x0) = x3)
  have e7 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op (op x0 x1) x2) (op (op x4 x0) x0)) (op x4 x0)) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op (op x0 x1) x2) (op h x0)) h) x0), (e4 x0 x1 x2 h)⟩) (op (op (op (op (op x0 x1) x2) (op (op x4 x0) x0)) (op x4 x0)) x0) x4 (e4 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op (op x1 x0) x0) (op x0 x1)) x0) x1) := ⟨fun x0 x1 => (op (op (op (op (op x1 x0) x0) (op x0 x1)) x0) x1), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op (op x1 x0) x0) (op x0 x1)) x0) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op (op (op (op x1 x0) x0) (op x0 x1)) x0) x1) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op (op x1 (op x0 x1)) (op x0 x1)) (op (op x0 x1) x1)) (op x0 x1)) x1)).trans ((e7 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op (op x1 (op x0 x1)) (op x0 x1)) (op (op x0 x1) x1)) (op x0 x1)) x1) = x0))
  have e13 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 x1) x2) (op (op (op x4 x0) x0) x0)) (op (op x4 x0) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x2) (op h x0)) h), (e4 x0 x1 x2 h)⟩) (op (op (op (op x0 x1) x2) (op (op (op x4 x0) x0) x0)) (op (op x4 x0) x0)) x4 (e4 x0 x1 x2 (op (op x4 x0) x0))
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) x0) (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x1) (op x1 x0)) x1) = (d2 x1 x0) := fun x0 x1 => ((e14 x1 x0).symm : (op (op (op (op x0 x1) x1) (op x1 x0)) x1) = (d2 x1 x0))
  have e16 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e14 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op (op x1 x0) x0) (op x0 x1)) x0) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op (op (op (op x1 x0) x0) (op x0 x1)) x0) x1) x1) = x0))
  have e17 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e14 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) (op (op (op x0 x1) x1) x1)) (op (op x0 x1) x1))).trans ((e13 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op (op (op x1 (op (op x0 x1) x1)) (op (op x0 x1) x1)) (op (op (op x0 x1) x1) x1)) (op (op x0 x1) x1)) = x0))
  have e31 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e11 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e16 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e33 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) (op x3 x0)) x3) = (d2 x3 x0) := fun x0 x1 x2 x3 => (((e17 (op (op (op (op x0 x1) x2) (op x3 x0)) x3) x0).symm : (op (op (op (op x0 x1) x2) (op x3 x0)) x3) = (d2 (op (op (op (op (op (op x0 x1) x2) (op x3 x0)) x3) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e4 x0 x1 x2 x3)) : (d2 (op (op (op (op (op (op x0 x1) x2) (op x3 x0)) x3) x0) x0) x0) = (d2 x3 x0)))
  have e47 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) (op x1 x0)) = (d1 (d2 x1 x0) x1) := fun x0 x1 => (((e11 (op (op (op x0 x1) x1) (op x1 x0)) x1).symm : (op (op (op x0 x1) x1) (op x1 x0)) = (d1 (op (op (op (op x0 x1) x1) (op x1 x0)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e15 x0 x1)) : (d1 (op (op (op (op x0 x1) x1) (op x1 x0)) x1) x1) = (d1 (d2 x1 x0) x1)))
  have e58 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e31 x0 x1).symm) : (d1 (d1 x0 x1) x1) = (d1 (op (d2 x0 x1) x1) x1)).trans ((e11 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) x1) x1) = (d2 x0 x1)))
  have e75 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 x0 x1) x0) = (op (op (op x1 x2) x3) (op x0 x1)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0)) (e33 x1 x2 x3 x0).symm) : (d1 (d2 x0 x1) x0) = (d1 (op (op (op (op x1 x2) x3) (op x0 x1)) x0) x0)).trans ((e11 (op (op (op x1 x2) x3) (op x0 x1)) x0) : (d1 (op (op (op (op x1 x2) x3) (op x0 x1)) x0) x0) = (op (op (op x1 x2) x3) (op x0 x1))))
  have e79 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 (op x1 x2)) x1) x0) = (d2 x0 (op x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x0)) (e33 x1 x2 x0 (op x0 (op x1 x2))).symm) : (op (d2 (op x0 (op x1 x2)) x1) x0) = (op (op (op (op (op x1 x2) x0) (op (op x0 (op x1 x2)) x1)) (op x0 (op x1 x2))) x0)).trans ((e33 (op x1 x2) x0 (op (op x0 (op x1 x2)) x1) x0) : (op (op (op (op (op x1 x2) x0) (op (op x0 (op x1 x2)) x1)) (op x0 (op x1 x2))) x0) = (d2 x0 (op x1 x2))))
  have e85 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x1) x0) (op x0 x1)) = (op (op x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e47 x1 x0).symm) : (d1 (d1 (d2 x0 x1) x0) (op x0 x1)) = (d1 (op (op (op x1 x0) x0) (op x0 x1)) (op x0 x1))).trans ((e11 (op (op x1 x0) x0) (op x0 x1)) : (d1 (op (op (op x1 x0) x0) (op x0 x1)) (op x0 x1)) = (op (op x1 x0) x0)))
  have e130 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) (d1 x1 x2)) x0) = (d2 x0 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (d2 (op x0 h) (d1 x1 x2)) x0)) (e10 x1 x2).symm) : (op (d2 (op x0 x1) (d1 x1 x2)) x0) = (op (d2 (op x0 (op (d1 x1 x2) x2)) (d1 x1 x2)) x0)).trans ((e79 x0 (d1 x1 x2) x2) : (op (d2 (op x0 (op (d1 x1 x2) x2)) (d1 x1 x2)) x0) = (d2 x0 (op (d1 x1 x2) x2)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e10 x1 x2)) : (d2 x0 (op (d1 x1 x2) x2)) = (d2 x0 x1)))
  have e152 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x0) = (d2 (op x0 x1) (d1 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e130 x0 x1 x2).symm) : (d1 (d2 x0 x1) x0) = (d1 (op (d2 (op x0 x1) (d1 x1 x2)) x0) x0)).trans ((e11 (d2 (op x0 x1) (d1 x1 x2)) x0) : (d1 (op (d2 (op x0 x1) (d1 x1 x2)) x0) x0) = (d2 (op x0 x1) (d1 x1 x2))))
  have e227 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x1) = (op (op x0 x2) x3) := fun x0 x1 x2 x3 => ((((e85 x1 x0).symm : (op (op x0 x1) x1) = (d1 (d1 (d2 x1 x0) x1) (op x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e75 x1 x0 x2 x3)) : (d1 (d1 (d2 x1 x0) x1) (op x1 x0)) = (d1 (op (op (op x0 x2) x3) (op x1 x0)) (op x1 x0)))).trans ((e11 (op (op x0 x2) x3) (op x1 x0)) : (d1 (op (op (op x0 x2) x3) (op x1 x0)) (op x1 x0)) = (op (op x0 x2) x3)))
  have e239 : ∀ (x0 x1 x2 x3 : M), (op (op (d2 x0 x1) x2) x3) = x0 := fun x0 x1 x2 x3 => ((((e227 (d2 x0 x1) x1 x2 x3).symm : (op (op (d2 x0 x1) x2) x3) = (op (op (d2 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e31 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (d1 x0 x1) x1))).trans ((e10 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e298 : ∀ (x1 x2 x3 x4 : M), (op (d2 (op x4 x3) x1) x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x3)) (fun (h : M) => ⟨(op (d2 h x1) x2), (e239 h x1 x2 x3)⟩) (op (d2 (op x4 x3) x1) x2) x4 (e239 (op x4 x3) x1 x2 x3)
  have e299 : ∀ (x0 x1 x2 x3 : M), (op (d2 (op x0 x1) x2) x3) = x0 := fun x0 x1 x2 x3 => ((e298 x2 x3 x1 x0) : (op (d2 (op x0 x1) x2) x3) = x0)
  have e302 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e31 x0 x1).symm) : (op (d1 x0 x1) x2) = (op (op (d2 x0 x1) x1) x2)).trans ((e239 x0 x1 x1 x2) : (op (op (d2 x0 x1) x1) x2) = x0))
  have e329 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((e31 (op x0 x1) x2).symm : (d1 (op x0 x1) x2) = (op (d2 (op x0 x1) x2) x2)).trans ((e299 x0 x1 x2 x2) : (op (d2 (op x0 x1) x2) x2) = x0))
  have e367 : ∀ (x0 x1 : M), (d2 x0 x1) = x0 := fun x0 x1 => ((((e302 (d2 x0 x1) x0 x0).symm : (d2 x0 x1) = (op (d1 (d2 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e152 x0 x1 x0)) : (op (d1 (d2 x0 x1) x0) x0) = (op (d2 (op x0 x1) (d1 x1 x0)) x0))).trans ((e299 x0 x1 (d1 x1 x0) x0) : (op (d2 (op x0 x1) (d1 x1 x0)) x0) = x0))
  have e382 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => ((((e367 (op x0 x1) x2).symm : (op x0 x1) = (d2 (op x0 x1) x2)).trans ((e58 (op x0 x1) x2).symm : (d2 (op x0 x1) x2) = (d1 (d1 (op x0 x1) x2) x2))).trans ((congrArg (fun (h : M) => (d1 h x2)) (e329 x0 x1 x2)) : (d1 (d1 (op x0 x1) x2) x2) = (d1 x0 x2)))
  have e386 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = x3 := fun x0 x1 x2 x3 => (((((e329 (op (op x0 x1) x2) (op x3 x0) x0).symm : (op (op x0 x1) x2) = (d1 (op (op (op x0 x1) x2) (op x3 x0)) x0)).trans ((e382 (op (op (op x0 x1) x2) (op x3 x0)) x3 x0).symm : (d1 (op (op (op x0 x1) x2) (op x3 x0)) x0) = (op (op (op (op x0 x1) x2) (op x3 x0)) x3))).trans ((e33 x0 x1 x2 x3) : (op (op (op (op x0 x1) x2) (op x3 x0)) x3) = (d2 x3 x0))).trans ((e367 x3 x0) : (d2 x3 x0) = x3))
  intro ua ub
  exact (e386 ua ua ua ua).symm.trans (e386 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x3) (op x0 x1)) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
