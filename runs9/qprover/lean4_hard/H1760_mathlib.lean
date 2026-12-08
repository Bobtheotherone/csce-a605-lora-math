import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op (op x1 x2) x0) (op x0 x0)) x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op (op x1 x2) x0) (op x0 x0)) x3)) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op (op (op x0 x1) x2) (op x2 x2)) x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 (op (op (op (op x0 x1) x2) (op x2 x2)) x3)) x0) x0) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x0) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x2 x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op x0 x1) x2) (op x2 x2)) = (d1 x2 x0 x1))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (d1 x1 x0 x2) x3)) x0) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x3)) x0) x0)) (e9 x0 x2 x1).symm) : (op (op (op x0 (op (d1 x1 x0 x2) x3)) x0) x0) = (op (op (op x0 (op (op (op (op x0 x2) x1) (op x1 x1)) x3)) x0) x0)).trans ((e4 x0 x2 x1 x3) : (op (op (op x0 (op (op (op (op x0 x2) x1) (op x1 x1)) x3)) x0) x0) = x1))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (d1 (op x4 x0) x0 x2) x3)) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (d1 h x0 x2) x3)) x0), (e17 x0 h x2 x3)⟩) (op (op x0 (op (d1 (op x4 x0) x0 x2) x3)) x0) x4 (e17 x0 (op x4 x0) x2 x3)
  have e23 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (d1 (op x1 x0) x0 x2) x3)) x0) = x1 := fun x0 x1 x2 x3 => ((e18 x0 x2 x3 x1) : (op (op x0 (op (d1 (op x1 x0) x0 x2) x3)) x0) = x1)
  obtain ⟨d5, e69⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op (op x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d5 x1 x0) := fun x0 x1 => ((e69 x1 x0).symm : (op (op (op x0 x1) x0) x0) = (d5 x1 x0))
  have e137 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op (d1 x4 x0 x2) x3)) x0) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op x0 (op (d1 h x0 x2) x3)) x0)) (fun (h : M) => ⟨(op h x0), (e23 x0 h x2 x3)⟩) (op (op (op x0 (op (d1 x4 x0 x2) x3)) x0) x0) x4 (e23 x0 (op (op x0 (op (d1 x4 x0 x2) x3)) x0) x2 x3)
  have e138 : ∀ (x0 x1 x2 x3 : M), (d5 (op (d1 x0 x1 x2) x3) x1) = x0 := fun x0 x1 x2 x3 => (((e70 x1 (op (d1 x0 x1 x2) x3)).symm : (d5 (op (d1 x0 x1 x2) x3) x1) = (op (op (op x1 (op (d1 x0 x1 x2) x3)) x1) x1)).trans ((e137 x1 x2 x3 x0) : (op (op (op x1 (op (d1 x0 x1 x2) x3)) x1) x1) = x0))
  have e152 : ∀ (x1 x2 x3 x4 : M), (op (d1 (d5 x4 x1) x1 x2) x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d5 h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x3), (e138 h x1 x2 x3)⟩) (op (d1 (d5 x4 x1) x1 x2) x3) x4 (e138 (d5 x4 x1) x1 x2 x3)
  have e157 : ∀ (x0 x1 x2 x3 : M), (op (d1 (d5 x0 x1) x1 x2) x3) = x0 := fun x0 x1 x2 x3 => ((e152 x1 x2 x3 x0) : (op (d1 (d5 x0 x1) x1 x2) x3) = x0)
  have e172 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 (d5 x0 x1) x1 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d1 (d5 x0 x1) x1 x2))) (e157 x0 x1 x2 (op (d1 (op x3 (d1 (d5 x0 x1) x1 x2)) (d1 (d5 x0 x1) x1 x2) x0) x0)).symm) : (op x0 (d1 (d5 x0 x1) x1 x2)) = (op (op (d1 (d5 x0 x1) x1 x2) (op (d1 (op x3 (d1 (d5 x0 x1) x1 x2)) (d1 (d5 x0 x1) x1 x2) x0) x0)) (d1 (d5 x0 x1) x1 x2))).trans ((e23 (d1 (d5 x0 x1) x1 x2) x3 x0 x0) : (op (op (d1 (d5 x0 x1) x1 x2) (op (d1 (op x3 (d1 (d5 x0 x1) x1 x2)) (d1 (d5 x0 x1) x1 x2) x0) x0)) (d1 (d5 x0 x1) x1 x2)) = x3))
  intro ua ub
  exact (e172 ua ua ua ua).symm.trans (e172 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op (op x1 x2) x0) (op x0 x0)) x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
