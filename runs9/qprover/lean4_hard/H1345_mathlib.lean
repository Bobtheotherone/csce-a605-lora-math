import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op (op x1 x2) x1) x3) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op (op x1 x2) x1) x3) x0) x1) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op (op x0 x1) x0) x2) x3) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op (op (op x0 x1) x0) x2) x3) x0) x0) x0) = x3)
  have e3 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op (op (op x0 x1) x0) x2) (op x4 x0)) x0) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op (op (op x0 x1) x0) x2) h) x0) x0), (e2 x0 x1 x2 h)⟩) (op (op (op (op (op (op x0 x1) x0) x2) (op x4 x0)) x0) x0) x4 (e2 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op (op (op x1 x0) x1) x0) x0) x1) x1) := ⟨fun x0 x1 => (op (op (op (op (op (op x1 x0) x1) x0) x0) x1) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op (op (op x1 x0) x1) x0) x0) x1) x1) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op (op (op (op (op x1 x0) x1) x0) x0) x1) x1) x1) = x0))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x0) x2) (op x3 x0)) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e3 x0 x1 x2 x3) : (op (op (op (op (op (op x0 x1) x0) x2) (op x3 x0)) x0) x0) = x3)
  obtain ⟨d4, e45⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e46 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x1) = (d4 x0 x1) := fun x0 x1 => ((e45 x0 x1).symm : (op (op (op x0 x1) x1) x1) = (d4 x0 x1))
  have e63 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d4 (d1 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e6 x0 x1).symm) : (op (op x0 x1) x1) = (op (op (op (d1 x0 x1) x1) x1) x1)).trans ((e46 (d1 x0 x1) x1) : (op (op (op (d1 x0 x1) x1) x1) x1) = (d4 (d1 x0 x1) x1)))
  have e71 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = (d4 (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e46 x0 x1).symm) : (op (d4 x0 x1) x1) = (op (op (op (op x0 x1) x1) x1) x1)).trans ((e46 (op x0 x1) x1) : (op (op (op (op x0 x1) x1) x1) x1) = (d4 (op x0 x1) x1)))
  have e153 : ∀ (x0 x1 x2 x3 : M), (d4 (d1 (op (op (op (op x0 x1) x0) x2) (op x3 x0)) x0) x0) = x3 := fun x0 x1 x2 x3 => (((e63 (op (op (op (op x0 x1) x0) x2) (op x3 x0)) x0).symm : (d4 (d1 (op (op (op (op x0 x1) x0) x2) (op x3 x0)) x0) x0) = (op (op (op (op (op (op x0 x1) x0) x2) (op x3 x0)) x0) x0)).trans ((e8 x0 x1 x2 x3) : (op (op (op (op (op (op x0 x1) x0) x2) (op x3 x0)) x0) x0) = x3))
  have e160 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 x1) x0) x2) (op (d4 (d1 x4 x0) x0) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (d4 (d1 h x0) x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x0) x2) (op h x0)), (e153 x0 x1 x2 h)⟩) (op (op (op (op x0 x1) x0) x2) (op (d4 (d1 x4 x0) x0) x0)) x4 (e153 x0 x1 x2 (d4 (d1 x4 x0) x0))
  have e165 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) x2) (d4 x3 x0)) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) x2) (d4 h x0))) (e6 x3 x0).symm) : (op (op (op (op x0 x1) x0) x2) (d4 x3 x0)) = (op (op (op (op x0 x1) x0) x2) (d4 (op (d1 x3 x0) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) x2) h)) (e71 (d1 x3 x0) x0).symm) : (op (op (op (op x0 x1) x0) x2) (d4 (op (d1 x3 x0) x0) x0)) = (op (op (op (op x0 x1) x0) x2) (op (d4 (d1 x3 x0) x0) x0)))).trans ((e160 x0 x1 x2 x3) : (op (op (op (op x0 x1) x0) x2) (op (d4 (d1 x3 x0) x0) x0)) = x3))
  have e272 : ∀ (x0 x1 x2 x3 : M), (op x0 (d4 x1 (op x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d4 x1 (op x2 x3)))) (e165 x2 x3 (op x2 x3) x0).symm) : (op x0 (d4 x1 (op x2 x3))) = (op (op (op (op (op x2 x3) x2) (op x2 x3)) (d4 x0 x2)) (d4 x1 (op x2 x3)))).trans ((e165 (op x2 x3) x2 (d4 x0 x2) x1) : (op (op (op (op (op x2 x3) x2) (op x2 x3)) (d4 x0 x2)) (d4 x1 (op x2 x3))) = x1))
  have e303 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e6 x0 (d4 x1 (op x0 x0))).symm : x0 = (op (d1 x0 (d4 x1 (op x0 x0))) (d4 x1 (op x0 x0)))).trans ((e272 (d1 x0 (d4 x1 (op x0 x0))) x1 x0 x0) : (op (d1 x0 (d4 x1 (op x0 x0))) (d4 x1 (op x0 x0))) = x1))
  intro ua ub
  exact (e303 ua ua).symm.trans (e303 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op (op x1 x2) x1) x3) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
