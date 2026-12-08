import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x2 x3) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x2 x3) x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op x1 x0) (op (op x2 x3) x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op (op x1 x0) (op (op x2 x3) x1)) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op (op x0 x1) (op (op x2 x3) x0)) := ⟨fun x0 x1 x2 x3 => (op (op x0 x1) (op (op x2 x3) x0)), fun x0 x1 x2 x3 => rfl⟩
  have e9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x2 x3) x0)) = (d1 x0 x1 x2 x3) := fun x0 x1 x2 x3 => ((e8 x0 x1 x2 x3).symm : (op (op x0 x1) (op (op x2 x3) x0)) = (d1 x0 x1 x2 x3))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (d1 x1 x0 x2 x3) x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e9 x1 x0 x2 x3).symm) : (op x0 (op x0 (op (d1 x1 x0 x2 x3) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (op x2 x3) x1)) x0)))).trans ((e4 x0 x1 x2 x3) : (op x0 (op x0 (op (op (op x1 x0) (op (op x2 x3) x1)) x0))) = x1))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (d1 (op x0 x4) x0 x2 x3) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x0 x2 x3) x0)), (e17 x0 h x2 x3)⟩) (op x0 (op (d1 (op x0 x4) x0 x2 x3) x0)) x4 (e17 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x1 x0 x0) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x1 x0 x0) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x0 x1 x1) x0)))).trans ((e17 x0 x1 x1 x1) : (op x0 (op x0 (op (d1 x1 x0 x1 x1) x0))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) x0 (op x0 x1) (op x0 x1)) x0))).trans ((e18 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) x0 (op x0 x1) (op x0 x1)) x0)) = x1))
  have e24 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op x0 (op x0 x4)) x0 x2 x3) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x0 x2 x3) x0), (e17 x0 h x2 x3)⟩) (op (d1 (op x0 (op x0 x4)) x0 x2 x3) x0) x4 (e17 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0 x0) x1), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e25 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x0 x1 x1) x0)))).trans ((e17 x0 x1 x1 x1) : (op x0 (op x0 (op (d1 x1 x0 x1 x1) x0))) = x1))
  have e28 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e25 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) x0 (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0)).trans ((e24 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (d1 (op x0 (op x0 x1)) x0 (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0) = x1))
  have e30 : ∀ (x0 x2 x3 x4 : M), (d1 (op x0 (op x0 (op x4 x0))) x0 x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d1 h x0 x2 x3), (e17 x0 h x2 x3)⟩) (d1 (op x0 (op x0 (op x4 x0))) x0 x2 x3) x4 (e17 x0 (op x0 (op x0 (op x4 x0))) x2 x3)
  have e31 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x0 (op x1 x0))) x0 x2 x3) = x1 := fun x0 x1 x2 x3 => ((e30 x0 x2 x3 x1) : (d1 (op x0 (op x0 (op x1 x0))) x0 x2 x3) = x1)
  have e37 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) x3)) = (d1 x3 (d2 x0 x3) x1 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op (op x1 x2) x3))) (e21 x3 x0).symm) : (op x0 (op (op x1 x2) x3)) = (op (op x3 (d2 x0 x3)) (op (op x1 x2) x3))).trans ((e9 x3 (d2 x0 x3) x1 x2) : (op (op x3 (d2 x0 x3)) (op (op x1 x2) x3)) = (d1 x3 (d2 x0 x3) x1 x2)))
  have e49 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e22 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e27 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e51 : ∀ (x0 x1 : M), (d3 (d1 x0 x1 x0 x1) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e9 x0 x1 x0 x1).symm) : (d3 (d1 x0 x1 x0 x1) (op x0 x1)) = (d3 (op (op x0 x1) (op (op x0 x1) x0)) (op x0 x1))).trans ((e28 (op x0 x1) x0) : (d3 (op (op x0 x1) (op (op x0 x1) x0)) (op x0 x1)) = x0))
  have e53 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1 x2 x3) x1) = (d3 x0 x1) := fun x0 x1 x2 x3 => (((e28 x1 (op (d1 x0 x1 x2 x3) x1)).symm : (op (d1 x0 x1 x2 x3) x1) = (d3 (op x1 (op x1 (op (d1 x0 x1 x2 x3) x1))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e17 x1 x0 x2 x3)) : (d3 (op x1 (op x1 (op (d1 x0 x1 x2 x3) x1))) x1) = (d3 x0 x1)))
  have e91 : ∀ (x0 x1 x2 x3 x4 x5 : M), (d1 x0 x1 x2 x3) = (d1 x0 x1 x4 x5) := fun x0 x1 x2 x3 x4 x5 => (((congrArg (fun (h : M) => (d1 h x1 x2 x3)) (e17 x1 x0 x4 x5).symm) : (d1 x0 x1 x2 x3) = (d1 (op x1 (op x1 (op (d1 x0 x1 x4 x5) x1))) x1 x2 x3)).trans ((e31 x1 (d1 x0 x1 x4 x5) x2 x3) : (d1 (op x1 (op x1 (op (d1 x0 x1 x4 x5) x1))) x1 x2 x3) = (d1 x0 x1 x4 x5)))
  have e123 : ∀ (x0 x1 x2 x3 : M), (d2 (d3 x0 x1) (d1 x0 x1 x2 x3)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1 x2 x3))) (e53 x0 x1 x2 x3).symm) : (d2 (d3 x0 x1) (d1 x0 x1 x2 x3)) = (d2 (op (d1 x0 x1 x2 x3) x1) (d1 x0 x1 x2 x3))).trans ((e22 (d1 x0 x1 x2 x3) x1) : (d2 (op (d1 x0 x1 x2 x3) x1) (d1 x0 x1 x2 x3)) = x1))
  have e130 : ∀ (x0 x1 x2 x3 : M), (d3 (d1 x0 x1 x2 x3) (op x0 x1)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e91 x0 x1 x0 x1 x2 x3).symm) : (d3 (d1 x0 x1 x2 x3) (op x0 x1)) = (d3 (d1 x0 x1 x0 x1) (op x0 x1))).trans ((e51 x0 x1) : (d3 (d1 x0 x1 x0 x1) (op x0 x1)) = x0))
  have e147 : ∀ (x0 x1 x2 x3 : M), (d3 (d1 x0 (d2 x1 x0) x2 x3) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d3 (d1 x0 (d2 x1 x0) x2 x3) h)) (e21 x0 x1).symm) : (d3 (d1 x0 (d2 x1 x0) x2 x3) x1) = (d3 (d1 x0 (d2 x1 x0) x2 x3) (op x0 (d2 x1 x0)))).trans ((e130 x0 (d2 x1 x0) x2 x3) : (d3 (d1 x0 (d2 x1 x0) x2 x3) (op x0 (d2 x1 x0))) = x0))
  have e153 : ∀ (x1 x2 x3 x4 : M), (d1 (d3 x4 x1) (d2 x1 (d3 x4 x1)) x2 x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(d1 h (d2 x1 h) x2 x3), (e147 h x1 x2 x3)⟩) (d1 (d3 x4 x1) (d2 x1 (d3 x4 x1)) x2 x3) x4 (e147 (d3 x4 x1) x1 x2 x3)
  obtain ⟨d4, e154⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (d2 x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 x0 (d2 x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e156 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e154 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (d1 x0 (d2 x1 x0) x0 x0) x1)).trans ((e147 x0 x1 x0 x0) : (d3 (d1 x0 (d2 x1 x0) x0 x0) x1) = x0))
  have e157 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e154 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (d1 (d3 x0 x1) (d2 x1 (d3 x0 x1)) (d3 x0 x1) (d3 x0 x1))).trans ((e153 x1 (d3 x0 x1) (d3 x0 x1) x0) : (d1 (d3 x0 x1) (d2 x1 (d3 x0 x1)) (d3 x0 x1) (d3 x0 x1)) = x0))
  have e164 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e49 x1 (d4 x0 x1)).symm : (d2 (d4 x0 x1) x1) = (op x1 (d3 (d4 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e156 x0 x1)) : (op x1 (d3 (d4 x0 x1) x1)) = (op x1 x0)))
  have e166 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d1 (d4 x0 x1) x1 x2 x3)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (d1 (d4 x0 x1) x1 x2 x3))) (e156 x0 x1).symm) : (d2 x0 (d1 (d4 x0 x1) x1 x2 x3)) = (d2 (d3 (d4 x0 x1) x1) (d1 (d4 x0 x1) x1 x2 x3))).trans ((e123 (d4 x0 x1) x1 x2 x3) : (d2 (d3 (d4 x0 x1) x1) (d1 (d4 x0 x1) x1 x2 x3)) = x1))
  have e171 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (d2 x1 x0) x2 x3) = (d4 x0 x1) := fun x0 x1 x2 x3 => (((e157 (d1 x0 (d2 x1 x0) x2 x3) x1).symm : (d1 x0 (d2 x1 x0) x2 x3) = (d4 (d3 (d1 x0 (d2 x1 x0) x2 x3) x1) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e147 x0 x1 x2 x3)) : (d4 (d3 (d1 x0 (d2 x1 x0) x2 x3) x1) x1) = (d4 x0 x1)))
  obtain ⟨d5, e196⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (d4 x1 x0) x0 x0 x0) := ⟨fun x0 x1 => (d1 (d4 x1 x0) x0 x0 x0), fun x0 x1 => rfl⟩
  have e198 : ∀ (x0 x1 : M), (d2 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e196 x1 x0)) : (d2 x0 (d5 x1 x0)) = (d2 x0 (d1 (d4 x0 x1) x1 x1 x1))).trans ((e166 x0 x1 x1 x1) : (d2 x0 (d1 (d4 x0 x1) x1 x1 x1)) = x1))
  have e206 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e198 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d2 x1 (d5 x0 x1)))).trans ((e21 (d5 x0 x1) x1) : (op (d5 x0 x1) (d2 x1 (d5 x0 x1))) = x1))
  have e768 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) x3)) = (d4 x3 x0) := fun x0 x1 x2 x3 => (((e37 x0 x1 x2 x3) : (op x0 (op (op x1 x2) x3)) = (d1 x3 (d2 x0 x3) x1 x2)).trans ((e171 x3 x0 x1 x2) : (d1 x3 (d2 x0 x3) x1 x2) = (d4 x3 x0)))
  have e770 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d4 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e21 x0 x1).symm) : (op x0 (op x1 x2)) = (op x0 (op (op x0 (d2 x1 x0)) x2))).trans ((e768 x0 x0 (d2 x1 x0) x2) : (op x0 (op (op x0 (d2 x1 x0)) x2)) = (d4 x2 x0)))
  have e811 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e164 x1 x0).symm : (op x0 x1) = (d2 (d4 x1 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e770 x0 x2 x1).symm) : (d2 (d4 x1 x0) x0) = (d2 (op x0 (op x2 x1)) x0))).trans ((e22 x0 (op x2 x1)) : (d2 (op x0 (op x2 x1)) x0) = (op x2 x1)))
  have e848 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e811 (d5 x1 x2) x1 x0).symm : (op x0 x1) = (op (d5 x1 x2) x1)).trans ((e206 x1 x2) : (op (d5 x1 x2) x1) = x2))
  intro ua ub
  exact (e848 ua ua ua).symm.trans (e848 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x2 x3) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
