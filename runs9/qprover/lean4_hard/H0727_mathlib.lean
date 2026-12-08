import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x0 x2) (op x3 x1))) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x0 x2) (op x3 x1))) x0) x1) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x1 x2) (op x3 x0))) x1) x0) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 (op (op x1 x2) (op x3 x0))) x1) x0) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op x0 (op (op (op x4 x0) x2) (op x3 x0))) (op x4 x0)) x0) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op (op h x2) (op x3 x0))) h) x0) x0), (e2 x0 h x2 x3)⟩) (op (op (op (op x0 (op (op (op x4 x0) x2) (op x3 x0))) (op x4 x0)) x0) x0) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op (op x0 x0) (op x0 x1))) x0) x1) x1) := ⟨fun x0 x1 => (op (op (op (op x1 (op (op x0 x0) (op x0 x1))) x0) x1) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 (op (op x0 x0) (op x0 x1))) x0) x1) x1) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op (op (op x1 (op (op x0 x0) (op x0 x1))) x0) x1) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x1))) (op x0 x1)) x1) x1)).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x1))) (op x0 x1)) x1) x1) = x0))
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op (op (op x4 x0) x0) x0) x2) (op x3 x0))) (op (op (op x4 x0) x0) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op h x0) x0) x0)) (fun (h : M) => ⟨(op (op x0 (op (op h x2) (op x3 x0))) h), (e2 x0 h x2 x3)⟩) (op (op x0 (op (op (op (op (op x4 x0) x0) x0) x2) (op x3 x0))) (op (op (op x4 x0) x0) x0)) x4 (e2 x0 (op (op (op x4 x0) x0) x0) x2 x3)
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op (op x0 x0) (op x0 x1))) x0) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) (op x0 x1))) x0), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x1) x1) x1) = x0 := fun x0 x1 => (((e16 (op (op (op x0 x1) x1) x1) x1) : (d3 (op (op (op x0 x1) x1) x1) x1) = (op (op x1 (op (op (op (op (op x0 x1) x1) x1) (op (op (op x0 x1) x1) x1)) (op (op (op (op x0 x1) x1) x1) x1))) (op (op (op x0 x1) x1) x1))).trans ((e15 x1 (op (op (op x0 x1) x1) x1) (op (op (op x0 x1) x1) x1) x0) : (op (op x1 (op (op (op (op (op x0 x1) x1) x1) (op (op (op x0 x1) x1) x1)) (op (op (op (op x0 x1) x1) x1) x1))) (op (op (op x0 x1) x1) x1)) = x0))
  obtain ⟨d4, e48⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e50 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e48 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op (op x0 x1) x1) x1) x1)).trans ((e19 x0 x1) : (d3 (op (op (op x0 x1) x1) x1) x1) = x0))
  have e52 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) (op x3 x0))) x1) = (d3 x1 x0) := fun x0 x1 x2 x3 => (((e19 (op (op x0 (op (op x1 x2) (op x3 x0))) x1) x0).symm : (op (op x0 (op (op x1 x2) (op x3 x0))) x1) = (d3 (op (op (op (op (op x0 (op (op x1 x2) (op x3 x0))) x1) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e2 x0 x1 x2 x3)) : (d3 (op (op (op (op (op x0 (op (op x1 x2) (op x3 x0))) x1) x0) x0) x0) x0) = (d3 x1 x0)))
  have e119 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) x3)) x1) = (d3 x1 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op (op x1 x2) h)) x1)) (e6 x3 x0).symm) : (op (op x0 (op (op x1 x2) x3)) x1) = (op (op x0 (op (op x1 x2) (op (d1 x3 x0) x0))) x1)).trans ((e52 x0 x1 x2 (d1 x3 x0)) : (op (op x0 (op (op x1 x2) (op (d1 x3 x0) x0))) x1) = (d3 x1 x0)))
  have e152 : ∀ (x0 x1 x2 : M), (op (op x0 (d3 x1 x2)) x2) = (d3 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e119 x2 x1 x0 x0).symm) : (op (op x0 (d3 x1 x2)) x2) = (op (op x0 (op (op x2 (op (op x1 x0) x0)) x1)) x2)).trans ((e119 x0 x2 (op (op x1 x0) x0) x1) : (op (op x0 (op (op x2 (op (op x1 x0) x0)) x1)) x2) = (d3 x2 x0)))
  have e156 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e50 x1 x2).symm) : (op (op x0 x1) x2) = (op (op x0 (d3 (d4 x1 x2) x2)) x2)).trans ((e152 x0 (d4 x1 x2) x2) : (op (op x0 (d3 (d4 x1 x2) x2)) x2) = (d3 x2 x0)))
  have e169 : ∀ (x0 x1 x2 : M), (d3 x0 (d1 x1 x2)) = (op x1 x0) := fun x0 x1 x2 => (((e156 (d1 x1 x2) x2 x0).symm : (d3 x0 (d1 x1 x2)) = (op (op (d1 x1 x2) x2) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e6 x1 x2)) : (op (op (d1 x1 x2) x2) x0) = (op x1 x0)))
  have e170 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d3 x2 x0) x2) := fun x0 x1 x2 => (((e7 (op x0 x1) x2).symm : (op x0 x1) = (d1 (op (op x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e156 x0 x1 x2)) : (d1 (op (op x0 x1) x2) x2) = (d1 (d3 x2 x0) x2)))
  have e196 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e170 (d1 x0 x1) x2 x0) : (op (d1 x0 x1) x2) = (d1 (d3 x0 (d1 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e169 x0 x0 x1)) : (d1 (d3 x0 (d1 x0 x1)) x0) = (d1 (op x0 x0) x0))).trans ((e7 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e207 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x2 x1) := fun x0 x1 x2 => ((((e156 x1 x0 x0).symm : (d3 x0 x1) = (op (op x1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e170 x1 x0 x2)) : (op (op x1 x0) x0) = (op (d1 (d3 x2 x1) x2) x0))).trans ((e196 (d3 x2 x1) x2 x0) : (op (d1 (d3 x2 x1) x2) x0) = (d3 x2 x1)))
  have e218 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((e207 (d4 x2 x1) x1 x0).symm : (d3 x0 x1) = (d3 (d4 x2 x1) x1)).trans ((e50 x2 x1) : (d3 (d4 x2 x1) x1) = x2))
  intro ua ub
  exact (e218 ua ua ua).symm.trans (e218 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x0 x2) (op x3 x1))) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
