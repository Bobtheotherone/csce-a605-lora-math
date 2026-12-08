import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x3) x2) (op x0 (op x2 (op (op x2 x0) x2))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x3) x2) (op x0 (op x2 (op (op x2 x0) x2)))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) x1) (op x3 (op x1 (op (op x1 x3) x1)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x1) x2) x1) (op x3 (op x1 (op (op x1 x3) x1)))) = x3)
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (op x1 (op (op x1 x2) x1)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op x2 (op x1 (op (op x1 x2) x1))))) (e2 x0 x1 x0 x0).symm) : (op (op x0 x1) (op x2 (op x1 (op (op x1 x2) x1)))) = (op (op (op (op (op (op x0 x1) x0) x1) (op x0 (op x1 (op (op x1 x0) x1)))) x1) (op x2 (op x1 (op (op x1 x2) x1))))).trans ((e2 (op (op x0 x1) x0) x1 (op x0 (op x1 (op (op x1 x0) x1))) x2) : (op (op (op (op (op (op x0 x1) x0) x1) (op x0 (op x1 (op (op x1 x0) x1)))) x1) (op x2 (op x1 (op (op x1 x2) x1)))) = x2))
  have e7 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x3) (op x1 (op (op x1 (op (op x0 x1) x3)) x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 x1) h)) (fun (h : M) => ⟨(op h (op x1 (op (op x1 h) x1))), (e6 x0 x1 h)⟩) (op (op (op x0 x1) x3) (op x1 (op (op x1 (op (op x0 x1) x3)) x1))) x3 (e6 x0 x1 (op (op x0 x1) x3))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op x1 x0) x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op x1 x0) x1))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op x1 (op (op x1 x0) x1))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op x1 (op (op x1 x0) x1))) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e8 x2 x1)) : (op (op x0 x1) (d1 x2 x1)) = (op (op x0 x1) (op x2 (op x1 (op (op x1 x2) x1))))).trans ((e6 x0 x1 x2) : (op (op x0 x1) (op x2 (op x1 (op (op x1 x2) x1)))) = x2))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x2) x1) = x2 := fun x0 x1 x2 => (((e8 (op (op x0 x1) x2) x1) : (d1 (op (op x0 x1) x2) x1) = (op (op (op x0 x1) x2) (op x1 (op (op x1 (op (op x0 x1) x2)) x1)))).trans ((e7 x0 x1 x2) : (op (op (op x0 x1) x2) (op x1 (op (op x1 (op (op x0 x1) x2)) x1))) = x2))
  have e23 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) (d1 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x1) (d1 x0 x2))) (e10 x0 x2 x0).symm) : (d1 (op x0 x1) (d1 x0 x2)) = (d1 (op (op (op x0 x2) (d1 x0 x2)) x1) (d1 x0 x2))).trans ((e11 (op x0 x2) (d1 x0 x2) x1) : (d1 (op (op (op x0 x2) (d1 x0 x2)) x1) (d1 x0 x2)) = x1))
  have e25 : ∀ (x0 x1 : M), (op x0 (op (d1 x1 x0) x1)) = (d1 x0 (d1 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) h))) (e10 (d1 x1 x0) x0 x1).symm) : (op x0 (op (d1 x1 x0) x1)) = (op x0 (op (d1 x1 x0) (op (op (d1 x1 x0) x0) (d1 x1 x0))))).trans ((e9 x0 (d1 x1 x0)) : (op x0 (op (d1 x1 x0) (op (op (d1 x1 x0) x0) (d1 x1 x0)))) = (d1 x0 (d1 x1 x0))))
  have e27 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (d1 x2 (op x1 (op (op x1 x0) x1)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x2 (op x1 (op (op x1 x0) x1))))) (e9 x0 x1).symm) : (op (d1 x0 x1) (d1 x2 (op x1 (op (op x1 x0) x1)))) = (op (op x0 (op x1 (op (op x1 x0) x1))) (d1 x2 (op x1 (op (op x1 x0) x1))))).trans ((e10 x0 (op x1 (op (op x1 x0) x1)) x2) : (op (op x0 (op x1 (op (op x1 x0) x1))) (d1 x2 (op x1 (op (op x1 x0) x1)))) = x2))
  have e121 : ∀ (x0 x1 x3 : M), (d1 (op (d1 x0 x1) x3) (op x1 (op (op x1 x0) x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (d1 x0 x1) h)) (fun (h : M) => ⟨(d1 h (op x1 (op (op x1 x0) x1))), (e27 x0 x1 h)⟩) (d1 (op (d1 x0 x1) x3) (op x1 (op (op x1 x0) x1))) x3 (e27 x0 x1 (op (d1 x0 x1) x3))
  obtain ⟨d2, e122⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (d1 x0 (op x2 (op (op x2 x1) x2))) := ⟨fun x0 x1 x2 => (d1 x0 (op x2 (op (op x2 x1) x2))), fun x0 x1 x2 => rfl⟩
  have e124 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (d2 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e122 x2 x0 x1)) : (op (d1 x0 x1) (d2 x2 x0 x1)) = (op (d1 x0 x1) (d1 x2 (op x1 (op (op x1 x0) x1))))).trans ((e27 x0 x1 x2) : (op (d1 x0 x1) (d1 x2 (op x1 (op (op x1 x0) x1)))) = x2))
  have e125 : ∀ (x0 x1 x2 : M), (d2 (op (d1 x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => (((e122 (op (d1 x0 x1) x2) x0 x1) : (d2 (op (d1 x0 x1) x2) x0 x1) = (d1 (op (d1 x0 x1) x2) (op x1 (op (op x1 x0) x1)))).trans ((e121 x0 x1 x2) : (d1 (op (d1 x0 x1) x2) (op x1 (op (op x1 x0) x1))) = x2))
  have e156 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 (d2 x0 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d1 x1 (d2 x0 x2 x3)))) (e124 x2 x3 x0).symm) : (op x0 (d1 x1 (d2 x0 x2 x3))) = (op (op (d1 x2 x3) (d2 x0 x2 x3)) (d1 x1 (d2 x0 x2 x3)))).trans ((e10 (d1 x2 x3) (d2 x0 x2 x3) x1) : (op (op (d1 x2 x3) (d2 x0 x2 x3)) (d1 x1 (d2 x0 x2 x3))) = x1))
  have e212 : ∀ (x0 x2 x3 x4 : M), (d1 (op x0 x4) (d2 x0 x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h (d2 x0 x2 x3)), (e156 x0 h x2 x3)⟩) (d1 (op x0 x4) (d2 x0 x2 x3)) x4 (e156 x0 (op x0 x4) x2 x3)
  obtain ⟨d3, e213⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 x0 (d2 x1 x0 x0)) := ⟨fun x0 x1 => (d1 x0 (d2 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e215 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e213 x1 x0)) : (op x0 (d3 x1 x0)) = (op x0 (d1 x1 (d2 x0 x1 x1)))).trans ((e156 x0 x1 x1 x1) : (op x0 (d1 x1 (d2 x0 x1 x1))) = x1))
  have e216 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e213 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (d1 (op x0 x1) (d2 x0 (op x0 x1) (op x0 x1)))).trans ((e212 x0 (op x0 x1) (op x0 x1) x1) : (d1 (op x0 x1) (d2 x0 (op x0 x1) (op x0 x1))) = x1))
  have e229 : ∀ (x0 x1 x2 : M), (d3 x0 (op x1 x2)) = (d1 x0 x2) := fun x0 x1 x2 => (((e11 x1 x2 (d3 x0 (op x1 x2))).symm : (d3 x0 (op x1 x2)) = (d1 (op (op x1 x2) (d3 x0 (op x1 x2))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e215 (op x1 x2) x0)) : (d1 (op (op x1 x2) (d3 x0 (op x1 x2))) x2) = (d1 x0 x2)))
  have e231 : ∀ (x0 x1 x2 : M), (d1 x0 (d1 x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d1 x1 x2))) (e215 x1 x0).symm) : (d1 x0 (d1 x1 x2)) = (d1 (op x1 (d3 x0 x1)) (d1 x1 x2))).trans ((e23 x1 (d3 x0 x1) x2) : (d1 (op x1 (d3 x0 x1)) (d1 x1 x2)) = (d3 x0 x1)))
  have e246 : ∀ (x0 x1 x2 : M), (d3 x0 (d1 x1 x2)) = (d2 x0 x1 x2) := fun x0 x1 x2 => (((e125 x1 x2 (d3 x0 (d1 x1 x2))).symm : (d3 x0 (d1 x1 x2)) = (d2 (op (d1 x1 x2) (d3 x0 (d1 x1 x2))) x1 x2)).trans ((congrArg (fun (h : M) => (d2 h x1 x2)) (e215 (d1 x1 x2) x0)) : (d2 (op (d1 x1 x2) (d3 x0 (d1 x1 x2))) x1 x2) = (d2 x0 x1 x2)))
  have e317 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (op (op x1 x2) x3) x2) = (d3 x0 x3) := fun x0 x1 x2 x3 => (((e246 x0 (op (op x1 x2) x3) x2).symm : (d2 x0 (op (op x1 x2) x3) x2) = (d3 x0 (d1 (op (op x1 x2) x3) x2))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e11 x1 x2 x3)) : (d3 x0 (d1 (op (op x1 x2) x3) x2)) = (d3 x0 x3)))
  have e543 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d3 (op x1 x2) x3) x2) = (d1 x0 x3) := fun x0 x1 x2 x3 => (((((congrArg (fun (h : M) => (d2 x0 h x2)) (e231 (op x1 x2) x3 (op x1 x2)).symm) : (d2 x0 (d3 (op x1 x2) x3) x2) = (d2 x0 (d1 (op x1 x2) (d1 x3 (op x1 x2))) x2)).trans ((congrArg (fun (h : M) => (d2 x0 h x2)) (e25 (op x1 x2) x3).symm) : (d2 x0 (d1 (op x1 x2) (d1 x3 (op x1 x2))) x2) = (d2 x0 (op (op x1 x2) (op (d1 x3 (op x1 x2)) x3)) x2))).trans ((e317 x0 x1 x2 (op (d1 x3 (op x1 x2)) x3)) : (d2 x0 (op (op x1 x2) (op (d1 x3 (op x1 x2)) x3)) x2) = (d3 x0 (op (d1 x3 (op x1 x2)) x3)))).trans ((e229 x0 (d1 x3 (op x1 x2)) x3) : (d3 x0 (op (d1 x3 (op x1 x2)) x3)) = (d1 x0 x3)))
  have e559 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d2 x0 x2 x2) := fun x0 x1 x2 => (((e543 x0 x1 x2 x1).symm : (d1 x0 x1) = (d2 x0 (d3 (op x1 x2) x1) x2)).trans ((congrArg (fun (h : M) => (d2 x0 h x2)) (e216 x1 x2)) : (d2 x0 (d3 (op x1 x2) x1) x2) = (d2 x0 x2 x2)))
  have e573 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d2 x0 x2 x2) := fun x0 x1 x2 => (((e231 x0 x1 x0).symm : (d3 x0 x1) = (d1 x0 (d1 x1 x0))).trans ((e559 x0 (d1 x1 x0) x2) : (d1 x0 (d1 x1 x0)) = (d2 x0 x2 x2)))
  have e585 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => (((e559 x0 x1 x0) : (d1 x0 x1) = (d2 x0 x0 x0)).trans ((e573 x0 x2 x0).symm : (d2 x0 x0 x0) = (d3 x0 x2)))
  have e592 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e585 x1 x2 x0)) : (op x0 (d1 x1 x2)) = (op x0 (d3 x1 x0))).trans ((e215 x0 x1) : (op x0 (d3 x1 x0)) = x1))
  have e601 : ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op x0 x1) := fun x0 x1 x2 => (((((e246 x0 x1 x2).symm : (d2 x0 x1 x2) = (d3 x0 (d1 x1 x2))).trans ((e231 x0 (d1 x1 x2) x0).symm : (d3 x0 (d1 x1 x2)) = (d1 x0 (d1 (d1 x1 x2) x0)))).trans ((e25 x0 (d1 x1 x2)).symm : (d1 x0 (d1 (d1 x1 x2) x0)) = (op x0 (op (d1 (d1 x1 x2) x0) (d1 x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e592 (d1 (d1 x1 x2) x0) x1 x2)) : (op x0 (op (d1 (d1 x1 x2) x0) (d1 x1 x2))) = (op x0 x1)))
  have e651 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((e601 x0 x1 x1).symm : (op x0 x1) = (d2 x0 x1 x1)).trans ((e559 x0 x2 x1).symm : (d2 x0 x1 x1) = (d1 x0 x2)))
  have e669 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = x2 := fun x0 x1 x2 => (((e651 x0 (d1 x2 x0) x1).symm : (d1 x0 x1) = (op x0 (d1 x2 x0))).trans ((e592 x0 x2 x0) : (op x0 (d1 x2 x0)) = x2))
  intro ua ub
  exact (e669 ua ua ua).symm.trans (e669 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x3) x2) (op x0 (op x2 (op (op x2 x0) x2))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
