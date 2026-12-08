import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x1 (op x2 x1)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x1 (op x2 x1)))) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x0 (op x1 x0)))) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x0 (op x1 x0)))) x2)) x0) = x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x1 (op x1 (op x2 x1)))) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 (op x1 (op x2 x1)))) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x0 (op x1 x0)))) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op x0 (op x0 (op x0 (op x1 x0)))) x2) = (d1 x2 x0 x1))
  have e19 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e11 x0 x2 x1).symm) : (op (op x0 (d1 x1 x0 x2)) x0) = (op (op x0 (op (op x0 (op x0 (op x0 (op x2 x0)))) x1)) x0)).trans ((e4 x0 x2 x1) : (op (op x0 (op (op x0 (op x0 (op x0 (op x2 x0)))) x1)) x0) = x1))
  have e20 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e19 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x0 x2)) x3 (e19 x0 (op x3 x0) x2)
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e21 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d2 x1 x0))
  have e23 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e21 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (d1 x0 x1 x0)) x1)).trans ((e19 x1 x0 x0) : (op (op x1 (d1 x0 x1 x0)) x1) = x0))
  have e24 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e21 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e20 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e20 x0 x2 x1) : (op x0 (d1 (op x1 x0) x0 x2)) = x1)
  have e26 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e19 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x0 x2) x3 (e19 x0 (op (op x0 x3) x0) x2)
  have e27 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e26 x0 x2 x1) : (d1 (op (op x0 x1) x0) x0 x2) = x1)
  have e44 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x1 x2))) (e25 x1 x0 x2).symm) : (d2 x0 (d1 (op x0 x1) x1 x2)) = (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2))).trans ((e24 x1 (d1 (op x0 x1) x1 x2)) : (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2)) = x1))
  have e47 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 x0))) = (d1 (d1 x0 x0 x1) x0 x2) := fun x0 x1 x2 => (((e27 x0 (op x0 (op x0 (op x1 x0))) x2).symm : (op x0 (op x0 (op x1 x0))) = (d1 (op (op x0 (op x0 (op x0 (op x1 x0)))) x0) x0 x2)).trans ((congrArg (fun (h : M) => (d1 h x0 x2)) (e11 x0 x1 x0)) : (d1 (op (op x0 (op x0 (op x0 (op x1 x0)))) x0) x0 x2) = (d1 (d1 x0 x0 x1) x0 x2)))
  have e52 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e27 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op (op x1 (d1 x0 x1 x0)) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x1 x2)) (e22 x1 x0)) : (d1 (op (op x1 (d1 x0 x1 x0)) x1) x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e23 x0 x1)) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  obtain ⟨d3, e76⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e78 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e76 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 x1) x1 x1))).trans ((e44 x0 x1 x1) : (d2 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e84 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e78 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e23 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e151 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d1 (d1 x0 x0 x0) x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x0 h))) (e23 x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (d2 x1 x0) x0)))).trans ((e47 x0 (d2 x1 x0) x2) : (op x0 (op x0 (op (d2 x1 x0) x0))) = (d1 (d1 x0 x0 (d2 x1 x0)) x0 x2))).trans ((congrArg (fun (h : M) => (d1 h x0 x2)) (e52 x0 x0 (d2 x1 x0)).symm) : (d1 (d1 x0 x0 (d2 x1 x0)) x0 x2) = (d1 (d1 x0 x0 x0) x0 x2)))
  have e190 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d1 x0 x0 x0) x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e84 x0 x1).symm) : (op x0 x1) = (op x0 (op x0 (d3 x0 x1)))).trans ((e151 x0 (d3 x0 x1) x2) : (op x0 (op x0 (d3 x0 x1))) = (d1 (d1 x0 x0 x0) x0 x2)))
  have e211 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x0) x0 x1) = x2 := fun x0 x1 x2 => (((e190 x0 (d3 x0 x2) x1).symm : (d1 (d1 x0 x0 x0) x0 x1) = (op x0 (d3 x0 x2))).trans ((e84 x0 x2) : (op x0 (d3 x0 x2)) = x2))
  intro ua ub
  exact (e211 ua ua ua).symm.trans (e211 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x1 (op x2 x1)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
