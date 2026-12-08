import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x2 x0) x3)) x1) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x2 x0) x3)) x1) x0) (op x1 x3)) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op (op x1 x2) x3)) x0) x2) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op (op x1 x2) x3)) x0) x2) (op x0 x3)) x0) = x2)
  have e3 : ∀ (x0 x1 x3 x4 : M), (op (op (op (op x0 (op (op x1 (op x4 x0)) x3)) x0) (op x4 x0)) (op x0 x3)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op (op x1 h) x3)) x0) h) (op x0 x3)), (e2 x0 x1 h x3)⟩) (op (op (op (op x0 (op (op x1 (op x4 x0)) x3)) x0) (op x4 x0)) (op x0 x3)) x4 (e2 x0 x1 (op x4 x0) x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op (op x0 x0) x0)) x1) x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op (op x1 (op (op x0 x0) x0)) x1) x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 (op (op x0 x0) x0)) x1) x0) (op x1 x0)) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op (op (op x1 (op (op x0 x0) x0)) x1) x0) (op x1 x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1) (op x0 x1)) (op x1 (op x0 x1)))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1) (op x0 x1)) (op x1 (op x0 x1))) = x0))
  have e9 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 (op (op x1 (op (op x4 (op x0 x3)) x0)) x3)) x0) (op (op x4 (op x0 x3)) x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x0 x3)) x0)) (fun (h : M) => ⟨(op (op (op x0 (op (op x1 h) x3)) x0) h), (e2 x0 x1 h x3)⟩) (op (op (op x0 (op (op x1 (op (op x4 (op x0 x3)) x0)) x3)) x0) (op (op x4 (op x0 x3)) x0)) x4 (e2 x0 x1 (op (op x4 (op x0 x3)) x0) x3)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op (op x1 (op (op x0 x0) x2)) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 (op (op x0 x0) x2)) x1) x0), fun x0 x1 x2 => rfl⟩
  have e13 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 (op x1 x2)) x1) x1 x2) = x0 := fun x0 x1 x2 => (((e10 (op (op x0 (op x1 x2)) x1) x1 x2) : (d2 (op (op x0 (op x1 x2)) x1) x1 x2) = (op (op (op x1 (op (op (op (op x0 (op x1 x2)) x1) (op (op x0 (op x1 x2)) x1)) x2)) x1) (op (op x0 (op x1 x2)) x1))).trans ((e9 x1 (op (op x0 (op x1 x2)) x1) x2 x0) : (op (op (op x1 (op (op (op (op x0 (op x1 x2)) x1) (op (op x0 (op x1 x2)) x1)) x2)) x1) (op (op x0 (op x1 x2)) x1)) = x0))
  obtain ⟨d3, e31⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op x0 (op x1 x2)) x1) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 x2)) x1), fun x0 x1 x2 => rfl⟩
  have e32 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e31 x0 x1 x2).symm : (op (op x0 (op x1 x2)) x1) = (d3 x0 x1 x2))
  have e33 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e31 x0 x1 x2)) : (d2 (d3 x0 x1 x2) x1 x2) = (d2 (op (op x0 (op x1 x2)) x1) x1 x2)).trans ((e13 x0 x1 x2) : (d2 (op (op x0 (op x1 x2)) x1) x1 x2) = x0))
  have e35 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x3)) x0) x2) = (d2 x2 x0 x3) := fun x0 x1 x2 x3 => (((e13 (op (op (op x0 (op (op x1 x2) x3)) x0) x2) x0 x3).symm : (op (op (op x0 (op (op x1 x2) x3)) x0) x2) = (d2 (op (op (op (op (op x0 (op (op x1 x2) x3)) x0) x2) (op x0 x3)) x0) x0 x3)).trans ((congrArg (fun (h : M) => (d2 h x0 x3)) (e2 x0 x1 x2 x3)) : (d2 (op (op (op (op (op x0 (op (op x1 x2) x3)) x0) x2) (op x0 x3)) x0) x0 x3) = (d2 x2 x0 x3)))
  have e38 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x1 x2) = (d1 x0 (op x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op h x1) x1 x2)) (e6 x0 (op x1 x2)).symm) : (d2 (op x0 x1) x1 x2) = (d2 (op (op (d1 x0 (op x1 x2)) (op x1 x2)) x1) x1 x2)).trans ((e13 (d1 x0 (op x1 x2)) x1 x2) : (d2 (op (op (d1 x0 (op x1 x2)) (op x1 x2)) x1) x1 x2) = (d1 x0 (op x1 x2))))
  have e407 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) x0) x3) = (d2 x3 x0 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x3)) (e6 x1 x3).symm) : (op (op (op x0 (op x1 x2)) x0) x3) = (op (op (op x0 (op (op (d1 x1 x3) x3) x2)) x0) x3)).trans ((e35 x0 (d1 x1 x3) x3 x2) : (op (op (op x0 (op (op (d1 x1 x3) x3) x2)) x0) x3) = (d2 x3 x0 x2)))
  have e450 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 x2) = (op (op (op x1 x3) x1) x0) := fun x0 x1 x2 x3 => (((e407 x1 (d1 x3 x2) x2 x0).symm : (d2 x0 x1 x2) = (op (op (op x1 (op (d1 x3 x2) x2)) x1) x0)).trans ((congrArg (fun (h : M) => (op (op (op x1 h) x1) x0)) (e6 x3 x2)) : (op (op (op x1 (op (d1 x3 x2) x2)) x1) x0) = (op (op (op x1 x3) x1) x0)))
  have e453 : ∀ (x0 x1 x2 : M), (op (d3 x0 x0 x1) x2) = (d2 x2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e32 x0 x0 x1).symm) : (op (d3 x0 x0 x1) x2) = (op (op (op x0 (op x0 x1)) x0) x2)).trans ((e407 x0 x0 x1 x2) : (op (op (op x0 (op x0 x1)) x0) x2) = (d2 x2 x0 x1)))
  have e490 : ∀ (x0 x1 x2 : M), (d3 x0 x0 x1) = (d1 (d2 x2 x0 x1) x2) := fun x0 x1 x2 => (((e7 (d3 x0 x0 x1) x2).symm : (d3 x0 x0 x1) = (d1 (op (d3 x0 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e453 x0 x1 x2)) : (d1 (op (d3 x0 x0 x1) x2) x2) = (d1 (d2 x2 x0 x1) x2)))
  have e512 : ∀ (x0 x1 x2 : M), (d3 x0 x0 x1) = (d1 x2 (d3 x2 x0 x1)) := fun x0 x1 x2 => (((e490 x0 x1 (d3 x2 x0 x1)) : (d3 x0 x0 x1) = (d1 (d2 (d3 x2 x0 x1) x0 x1) (d3 x2 x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (d3 x2 x0 x1))) (e33 x2 x0 x1)) : (d1 (d2 (d3 x2 x0 x1) x0 x1) (d3 x2 x0 x1)) = (d1 x2 (d3 x2 x0 x1))))
  have e513 : ∀ (x0 x1 x2 : M), (d2 (d1 (d2 x0 x1 x2) x0) x1 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e490 x1 x2 x0).symm) : (d2 (d1 (d2 x0 x1 x2) x0) x1 x2) = (d2 (d3 x1 x1 x2) x1 x2)).trans ((e33 x1 x1 x2) : (d2 (d3 x1 x1 x2) x1 x2) = x1))
  have e634 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) (op x0 x2)) = x0 := fun x0 x1 x2 => (((((e38 (op x0 x1) x0 x2).symm : (d1 (op x0 x1) (op x0 x2)) = (d2 (op (op x0 x1) x0) x0 x2)).trans ((congrArg (fun (h : M) => (d2 h x0 x2)) (e7 (op (op x0 x1) x0) x0).symm) : (d2 (op (op x0 x1) x0) x0 x2) = (d2 (d1 (op (op (op x0 x1) x0) x0) x0) x0 x2))).trans ((congrArg (fun (h : M) => (d2 (d1 h x0) x0 x2)) (e450 x0 x0 x2 x1).symm) : (d2 (d1 (op (op (op x0 x1) x0) x0) x0) x0 x2) = (d2 (d1 (d2 x0 x0 x2) x0) x0 x2))).trans ((e513 x0 x0 x2) : (d2 (d1 (d2 x0 x0 x2) x0) x0 x2) = x0))
  have e654 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 (op x0 x2)) := fun x0 x1 x2 => (((e6 (op x0 x1) (op x0 x2)).symm : (op x0 x1) = (op (d1 (op x0 x1) (op x0 x2)) (op x0 x2))).trans ((congrArg (fun (h : M) => (op h (op x0 x2))) (e634 x0 x1 x2)) : (op (d1 (op x0 x1) (op x0 x2)) (op x0 x2)) = (op x0 (op x0 x2))))
  have e713 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e654 x0 x2 x1).symm) : (d1 (op x0 (op x0 x1)) x2) = (d1 (op x0 x2) x2)).trans ((e7 x0 x2) : (d1 (op x0 x2) x2) = x0))
  have e788 : ∀ (x0 x1 x2 : M), (d3 x0 x0 x1) = x2 := fun x0 x1 x2 => (((e512 x0 x1 (op x2 (op x2 x0))) : (d3 x0 x0 x1) = (d1 (op x2 (op x2 x0)) (d3 (op x2 (op x2 x0)) x0 x1))).trans ((e713 x2 x0 (d3 (op x2 (op x2 x0)) x0 x1)) : (d1 (op x2 (op x2 x0)) (d3 (op x2 (op x2 x0)) x0 x1)) = x2))
  intro ua ub
  exact (e788 ua ua ua).symm.trans (e788 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op (op x2 x0) x3)) x1) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
