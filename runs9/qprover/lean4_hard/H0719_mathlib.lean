import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x0) (op x3 x1))) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x0) (op x3 x1))) x0)) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op x2 x1) (op x3 x0))) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op x2 x1) (op x3 x0))) x1)) x0) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op (op x0 (op (op x1 x0) (op x2 x3))) x0) := ⟨fun x0 x1 x2 x3 => (op (op x0 (op (op x1 x0) (op x2 x3))) x0), fun x0 x1 x2 x3 => rfl⟩
  have e9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x0) (op x2 x3))) x0) = (d1 x0 x1 x2 x3) := fun x0 x1 x2 x3 => ((e8 x0 x1 x2 x3).symm : (op (op x0 (op (op x1 x0) (op x2 x3))) x0) = (d1 x0 x1 x2 x3))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (d1 x1 x2 x3 x0)) x0) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e9 x1 x2 x3 x0).symm) : (op (op (op x0 (d1 x1 x2 x3 x0)) x0) x0) = (op (op (op x0 (op (op x1 (op (op x2 x1) (op x3 x0))) x1)) x0) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 (op (op x2 x1) (op x3 x0))) x1)) x0) x0) = x1))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (d1 (op x4 x0) x2 x3 x0)) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x2 x3 x0)) x0), (e17 x0 h x2 x3)⟩) (op (op x0 (d1 (op x4 x0) x2 x3 x0)) x0) x4 (e17 x0 (op x4 x0) x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x0 x0 x1)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x0 x0 x1)) x1), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x0 x0 x1)) x1) x1)).trans ((e17 x1 x0 x0 x0) : (op (op (op x1 (d1 x0 x0 x0 x1)) x1) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) (op x0 x1) (op x0 x1) x1)) x1)).trans ((e18 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) (op x0 x1) (op x0 x1) x1)) x1) = x0))
  have e24 : ∀ (x0 x2 x3 x4 : M), (op x0 (d1 (op (op x4 x0) x0) x2 x3 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x2 x3 x0)), (e17 x0 h x2 x3)⟩) (op x0 (d1 (op (op x4 x0) x0) x2 x3 x0)) x4 (e17 x0 (op (op x4 x0) x0) x2 x3)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x0 x0 x1)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e25 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op x1 (d1 x0 x0 x0 x1)) x1) x1)).trans ((e17 x1 x0 x0 x0) : (op (op (op x1 (d1 x0 x0 x0 x1)) x1) x1) = x0))
  have e28 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e25 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op x1 (d1 (op (op x0 x1) x1) (op (op x0 x1) x1) (op (op x0 x1) x1) x1))).trans ((e24 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op x1 (d1 (op (op x0 x1) x1) (op (op x0 x1) x1) (op (op x0 x1) x1) x1)) = x0))
  have e29 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 (op (op x1 x0) x0) x2 x3 x0)) = x1 := fun x0 x1 x2 x3 => ((e24 x0 x2 x3 x1) : (op x0 (d1 (op (op x1 x0) x0) x2 x3 x0)) = x1)
  have e37 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 (op x2 x3))) x0) = (d1 x0 (d2 x1 x0) x2 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op h (op x2 x3))) x0)) (e21 x1 x0).symm) : (op (op x0 (op x1 (op x2 x3))) x0) = (op (op x0 (op (op (d2 x1 x0) x0) (op x2 x3))) x0)).trans ((e9 x0 (d2 x1 x0) x2 x3) : (op (op x0 (op (op (d2 x1 x0) x0) (op x2 x3))) x0) = (d1 x0 (d2 x1 x0) x2 x3)))
  have e48 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e22 (op (d3 x0 x1) x1) x1).symm : (op (d3 x0 x1) x1) = (d2 (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e27 x0 x1)) : (d2 (op (op (d3 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e51 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 x2 x3 x0)) = (d3 x1 x0) := fun x0 x1 x2 x3 => (((e28 (op x0 (d1 x1 x2 x3 x0)) x0).symm : (op x0 (d1 x1 x2 x3 x0)) = (d3 (op (op (op x0 (d1 x1 x2 x3 x0)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e17 x0 x1 x2 x3)) : (d3 (op (op (op x0 (d1 x1 x2 x3 x0)) x0) x0) x0) = (d3 x1 x0)))
  have e79 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d1 (op (op x0 x1) x1) x2 x3 x1)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (d1 (op (op x0 x1) x1) x2 x3 x1))) (e29 x1 x0 x2 x3).symm) : (d2 x0 (d1 (op (op x0 x1) x1) x2 x3 x1)) = (d2 (op x1 (d1 (op (op x0 x1) x1) x2 x3 x1)) (d1 (op (op x0 x1) x1) x2 x3 x1))).trans ((e22 x1 (d1 (op (op x0 x1) x1) x2 x3 x1)) : (d2 (op x1 (d1 (op (op x0 x1) x1) x2 x3 x1)) (d1 (op (op x0 x1) x1) x2 x3 x1)) = x1))
  have e110 : ∀ (x0 x1 x2 x3 : M), (d2 (d3 x0 x1) (d1 x0 x2 x3 x1)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x2 x3 x1))) (e51 x1 x0 x2 x3).symm) : (d2 (d3 x0 x1) (d1 x0 x2 x3 x1)) = (d2 (op x1 (d1 x0 x2 x3 x1)) (d1 x0 x2 x3 x1))).trans ((e22 x1 (d1 x0 x2 x3 x1)) : (d2 (op x1 (d1 x0 x2 x3 x1)) (d1 x0 x2 x3 x1)) = x1))
  have e134 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op x0 (d2 x0 x4)) (d2 x0 x4)) x2 x3 (d2 x0 x4)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op (op x0 h) h) x2 x3 h), (e79 x0 h x2 x3)⟩) (d1 (op (op x0 (d2 x0 x4)) (d2 x0 x4)) x2 x3 (d2 x0 x4)) x4 (e79 x0 (d2 x0 x4) x2 x3)
  obtain ⟨d4, e135⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op (op x1 x0) x0) x0 x0 x0) := ⟨fun x0 x1 => (d1 (op (op x1 x0) x0) x0 x0 x0), fun x0 x1 => rfl⟩
  have e138 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e135 (d2 x0 x1) x0) : (d4 (d2 x0 x1) x0) = (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1) (d2 x0 x1))).trans ((e134 x0 (d2 x0 x1) (d2 x0 x1) x1) : (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e149 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (d4 x3 (d3 x0 x3)) := fun x0 x1 x2 x3 => (((e138 (d3 x0 x3) (d1 x0 x1 x2 x3)).symm : (d1 x0 x1 x2 x3) = (d4 (d2 (d3 x0 x3) (d1 x0 x1 x2 x3)) (d3 x0 x3))).trans ((congrArg (fun (h : M) => (d4 h (d3 x0 x3))) (e110 x0 x3 x1 x2)) : (d4 (d2 (d3 x0 x3) (d1 x0 x1 x2 x3)) (d3 x0 x3)) = (d4 x3 (d3 x0 x3))))
  have e305 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d4 x2 (d3 x0 x2)) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 h) x0)) (e21 x1 (op x0 x2)).symm) : (op (op x0 x1) x0) = (op (op x0 (op (d2 x1 (op x0 x2)) (op x0 x2))) x0)).trans ((e37 x0 (d2 x1 (op x0 x2)) x0 x2) : (op (op x0 (op (d2 x1 (op x0 x2)) (op x0 x2))) x0) = (d1 x0 (d2 (d2 x1 (op x0 x2)) x0) x0 x2))).trans ((e149 x0 (d2 (d2 x1 (op x0 x2)) x0) x0 x2) : (d1 x0 (d2 (d2 x1 (op x0 x2)) x0) x0 x2) = (d4 x2 (d3 x0 x2))))
  have e333 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d4 x2 (d3 x1 x2)) := fun x0 x1 x2 => ((((e48 x0 x1).symm : (d2 x0 x1) = (op (d3 x0 x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e51 x1 x0 x0 x0).symm) : (op (d3 x0 x1) x1) = (op (op x1 (d1 x0 x0 x0 x1)) x1))).trans ((e305 x1 (d1 x0 x0 x0 x1) x2) : (op (op x1 (d1 x0 x0 x0 x1)) x1) = (d4 x2 (d3 x1 x2))))
  have e369 : ∀ (x0 x1 x2 : M), (op (d4 x0 (d3 x1 x0)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e333 x2 x1 x0).symm) : (op (d4 x0 (d3 x1 x0)) x1) = (op (d2 x2 x1) x1)).trans ((e21 x2 x1) : (op (d2 x2 x1) x1) = x2))
  intro ua ub
  exact (e369 ua ua ua).symm.trans (e369 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x0) (op x3 x1))) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
