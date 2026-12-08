import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x1) x3)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x1) x3)) x0)) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op x2 x0) x3)) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op x2 x0) x3)) x1)) x0) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op (op x0 (op (op x1 x2) x3)) x0) := ⟨fun x0 x1 x2 x3 => (op (op x0 (op (op x1 x2) x3)) x0), fun x0 x1 x2 x3 => rfl⟩
  have e9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) x3)) x0) = (d1 x0 x1 x2 x3) := fun x0 x1 x2 x3 => ((e8 x0 x1 x2 x3).symm : (op (op x0 (op (op x1 x2) x3)) x0) = (d1 x0 x1 x2 x3))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (d1 x1 x2 x0 x3)) x0) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e9 x1 x2 x0 x3).symm) : (op (op (op x0 (d1 x1 x2 x0 x3)) x0) x0) = (op (op (op x0 (op (op x1 (op (op x2 x0) x3)) x1)) x0) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 (op (op x2 x0) x3)) x1)) x0) x0) = x1))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (d1 (op x4 x0) x2 x0 x3)) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x2 x0 x3)) x0), (e17 x0 h x2 x3)⟩) (op (op x0 (d1 (op x4 x0) x2 x0 x3)) x0) x4 (e17 x0 (op x4 x0) x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x0 x1 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x0 x1 x0)) x1), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x0 x1 x0)) x1) x1)).trans ((e17 x1 x0 x0 x0) : (op (op (op x1 (d1 x0 x0 x1 x0)) x1) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) (op x0 x1) x1 (op x0 x1))) x1)).trans ((e18 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) (op x0 x1) x1 (op x0 x1))) x1) = x0))
  have e24 : ∀ (x0 x2 x3 x4 : M), (op x0 (d1 (op (op x4 x0) x0) x2 x0 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x2 x0 x3)), (e17 x0 h x2 x3)⟩) (op x0 (d1 (op (op x4 x0) x0) x2 x0 x3)) x4 (e17 x0 (op (op x4 x0) x0) x2 x3)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e25 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op x1 (d1 x0 x0 x1 x0)) x1) x1)).trans ((e17 x1 x0 x0 x0) : (op (op (op x1 (d1 x0 x0 x1 x0)) x1) x1) = x0))
  have e28 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e25 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op x1 (d1 (op (op x0 x1) x1) (op (op x0 x1) x1) x1 (op (op x0 x1) x1)))).trans ((e24 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op x1 (d1 (op (op x0 x1) x1) (op (op x0 x1) x1) x1 (op (op x0 x1) x1))) = x0))
  have e30 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op (op x0 x4) x0) x0) x2 x0 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d1 h x2 x0 x3), (e17 x0 h x2 x3)⟩) (d1 (op (op (op x0 x4) x0) x0) x2 x0 x3) x4 (e17 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  have e31 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x1) x0) x0) x2 x0 x3) = x1 := fun x0 x1 x2 x3 => ((e30 x0 x2 x3 x1) : (d1 (op (op (op x0 x1) x0) x0) x2 x0 x3) = x1)
  have e45 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d1 x0 (d3 x1 x2) x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e27 x1 x2).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op (d3 x1 x2) x2) x2)) x0)).trans ((e9 x0 (d3 x1 x2) x2 x2) : (op (op x0 (op (op (d3 x1 x2) x2) x2)) x0) = (d1 x0 (d3 x1 x2) x2 x2)))
  have e47 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e22 (op (d3 x0 x1) x1) x1).symm : (op (d3 x0 x1) x1) = (d2 (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e27 x0 x1)) : (d2 (op (op (d3 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e51 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 x2 x0 x3)) = (d3 x1 x0) := fun x0 x1 x2 x3 => (((e28 (op x0 (d1 x1 x2 x0 x3)) x0).symm : (op x0 (d1 x1 x2 x0 x3)) = (d3 (op (op (op x0 (d1 x1 x2 x0 x3)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e17 x0 x1 x2 x3)) : (d3 (op (op (op x0 (d1 x1 x2 x0 x3)) x0) x0) x0) = (d3 x1 x0)))
  have e147 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x1)) = (d3 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e45 x1 x2 x0)) : (op x0 (op (op x1 x2) x1)) = (op x0 (d1 x1 (d3 x2 x0) x0 x0))).trans ((e51 x0 x1 (d3 x2 x0) x0) : (op x0 (d1 x1 (d3 x2 x0) x0 x0)) = (d3 x1 x0)))
  have e169 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = (d3 x2 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 h)) (e47 x1 x2).symm) : (op x0 (d2 x1 x2)) = (op x0 (op (d3 x1 x2) x2))).trans ((congrArg (fun (h : M) => (op x0 (op h x2))) (e51 x2 x1 x0 x0).symm) : (op x0 (op (d3 x1 x2) x2)) = (op x0 (op (op x2 (d1 x1 x0 x2 x0)) x2)))).trans ((e147 x0 x2 (d1 x1 x0 x2 x0)) : (op x0 (op (op x2 (d1 x1 x0 x2 x0)) x2)) = (d3 x2 x0)))
  have e186 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e22 x1 x2).symm) : (op x0 x1) = (op x0 (d2 (op x1 x2) x2))).trans ((e169 x0 (op x1 x2) x2) : (op x0 (d2 (op x1 x2) x2)) = (d3 x2 x0)))
  have e204 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2 x3) = x4 := fun x0 x1 x2 x3 x4 => (((((congrArg (fun (h : M) => (d1 h x1 x2 x3)) (e21 x0 x2).symm) : (d1 x0 x1 x2 x3) = (d1 (op (d2 x0 x2) x2) x1 x2 x3)).trans ((congrArg (fun (h : M) => (d1 (op h x2) x1 x2 x3)) (e47 x0 x2).symm) : (d1 (op (d2 x0 x2) x2) x1 x2 x3) = (d1 (op (op (d3 x0 x2) x2) x2) x1 x2 x3))).trans ((congrArg (fun (h : M) => (d1 (op (op h x2) x2) x1 x2 x3)) (e186 x2 x4 x0).symm) : (d1 (op (op (d3 x0 x2) x2) x2) x1 x2 x3) = (d1 (op (op (op x2 x4) x2) x2) x1 x2 x3))).trans ((e31 x2 x4 x1 x3) : (d1 (op (op (op x2 x4) x2) x2) x1 x2 x3) = x4))
  intro ua ub
  exact (e204 ua ua ua ua ua).symm.trans (e204 ua ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x1) x3)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
