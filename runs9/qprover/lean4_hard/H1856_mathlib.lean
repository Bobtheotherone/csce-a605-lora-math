import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x0) (op x1 (op x0 x2))) (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x0) (op x1 (op x0 x2))) (op x0 x0))) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x0 x1) (op x0 (op x1 x2))) (op x1 x1))) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op x0 x1) (op x0 (op x1 x2))) (op x1 x1))) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x0) (op x1 (op x0 x2))) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x0) (op x1 (op x0 x2))) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (op x1 x2))) (op x1 x1)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op x0 x1) (op x0 (op x1 x2))) (op x1 x1)) = (d1 x1 x0 x2))
  have e16 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e9 x0 x1 x2).symm) : (op (op x0 (d1 x1 x0 x2)) x0) = (op (op x0 (op (op (op x0 x1) (op x0 (op x1 x2))) (op x1 x1))) x0)).trans ((e4 x0 x1 x2) : (op (op x0 (op (op (op x0 x1) (op x0 (op x1 x2))) (op x1 x1))) x0) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e16 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x0 x2)) x3 (e16 x0 (op x3 x0) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (d1 x0 x1 x0)) x1)).trans ((e16 x1 x0 x0) : (op (op x1 (d1 x0 x1 x0)) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e17 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op x0 (d1 (op x1 x0) x0 x2)) = x1)
  have e23 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e16 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x0 x2) x3 (e16 x0 (op (op x0 x3) x0) x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (d1 (op (op x0 x1) x0) x0 x2) = x1)
  have e44 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x1 x2))) (e22 x1 x0 x2).symm) : (d2 x0 (d1 (op x0 x1) x1 x2)) = (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2))).trans ((e21 x1 (d1 (op x0 x1) x1 x2)) : (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2)) = x1))
  have e47 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) (op x0 x0) x2) = (op x0 (op x0 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x0) x2)) (e9 x0 x0 x1).symm) : (d1 (d1 x0 x0 x1) (op x0 x0) x2) = (d1 (op (op (op x0 x0) (op x0 (op x0 x1))) (op x0 x0)) (op x0 x0) x2)).trans ((e24 (op x0 x0) (op x0 (op x0 x1)) x2) : (d1 (op (op (op x0 x0) (op x0 (op x0 x1))) (op x0 x0)) (op x0 x0) x2) = (op x0 (op x0 x1))))
  have e49 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2)).trans ((e24 x1 (d1 x0 x1 x3) x2) : (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e77 : ∀ (x0 x2 x3 : M), (d1 (op x0 (d2 x0 x3)) (d2 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op x0 h) h x2), (e44 x0 h x2)⟩) (d1 (op x0 (d2 x0 x3)) (d2 x0 x3) x2) x3 (e44 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e78⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e80 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e78 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 x1) x1 x1))).trans ((e44 x0 x1 x1) : (d2 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e81 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e78 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e77 x0 (d2 x0 x1) x1) : (d1 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e86 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e80 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e20 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e89 : ∀ (x0 x1 : M), (d3 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e21 x0 x1).symm) : (d3 x0 (op x0 x1)) = (d3 (d2 (op x0 x1) x1) (op x0 x1))).trans ((e81 (op x0 x1) x1) : (d3 (d2 (op x0 x1) x1) (op x0 x1)) = x1))
  have e150 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e47 x0 x1 x0).symm : (op x0 (op x0 x1)) = (d1 (d1 x0 x0 x1) (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0) x0)) (e49 x0 x0 x2 x1).symm) : (d1 (d1 x0 x0 x1) (op x0 x0) x0) = (d1 (d1 x0 x0 x2) (op x0 x0) x0))).trans ((e47 x0 x2 x0) : (d1 (d1 x0 x0 x2) (op x0 x0) x0) = (op x0 (op x0 x2))))
  have e162 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e89 x0 (op x0 x1)).symm : (op x0 x1) = (d3 x0 (op x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e150 x0 x2 x1).symm) : (d3 x0 (op x0 (op x0 x1))) = (d3 x0 (op x0 (op x0 x2))))).trans ((e89 x0 (op x0 x2)) : (d3 x0 (op x0 (op x0 x2))) = (op x0 x2)))
  have e177 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e162 x0 (d3 x0 x2) x1).symm : (op x0 x1) = (op x0 (d3 x0 x2))).trans ((e86 x0 x2) : (op x0 (d3 x0 x2)) = x2))
  intro ua ub
  exact (e177 ua ua ua).symm.trans (e177 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x0) (op x1 (op x0 x2))) (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
