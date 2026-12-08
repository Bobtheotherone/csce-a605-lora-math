import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) x0) (op x1 (op x1 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) x0) (op x1 (op x1 x2))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) x1) (op x0 (op x0 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) x1) (op x0 (op x0 x2))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 x0) x0) (op x3 (op x0 (op x0 x2)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 (op x0 x2)))) (fun (h : M) => ⟨(op (op (op x0 x0) x0) h), (e2 x0 h x2)⟩) (op (op (op x0 x0) x0) (op x3 (op x0 (op x0 x2)))) x3 (e2 x0 (op x3 (op x0 (op x0 x2))) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x1) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 x1) x1) x0), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op (op x0 x0) x0) x1) = (d1 x1 x0) := fun x0 x1 => ((e4 x1 x0).symm : (op (op (op x0 x0) x0) x1) = (d1 x1 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x1 (op x1 x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 x2)))) (e4 x0 x1)) : (op (d1 x0 x1) (op x1 (op x1 x2))) = (op (op (op (op x1 x1) x1) x0) (op x1 (op x1 x2)))).trans ((e2 x1 x0 x2) : (op (op (op (op x1 x1) x1) x0) (op x1 (op x1 x2))) = x0))
  have e7 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op x1 x2))) x1) = x0 := fun x0 x1 x2 => (((e4 (op x0 (op x1 (op x1 x2))) x1) : (d1 (op x0 (op x1 (op x1 x2))) x1) = (op (op (op x1 x1) x1) (op x0 (op x1 (op x1 x2))))).trans ((e3 x1 x2 x0) : (op (op (op x1 x1) x1) (op x0 (op x1 (op x1 x2)))) = x0))
  have e14 : ∀ (x1 x2 x3 : M), (op (d1 x3 x1) (op x1 (op x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h (op x1 (op x1 x2))), (e7 h x1 x2)⟩) (op (d1 x3 x1) (op x1 (op x1 x2))) x3 (e7 (d1 x3 x1) x1 x2)
  obtain ⟨d2, e15⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d2 x0 x1) := fun x0 x1 => ((e15 x0 x1).symm : (op x0 (op x1 (op x1 x0))) = (d2 x0 x1))
  have e17 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e15 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (op x1 (op x1 x0))) x1)).trans ((e7 x0 x1 x0) : (d1 (op x0 (op x1 (op x1 x0))) x1) = x0))
  have e18 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e15 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (d1 x0 x1) (op x1 (op x1 (d1 x0 x1))))).trans ((e14 x1 (d1 x0 x1) x0) : (op (d1 x0 x1) (op x1 (op x1 (d1 x0 x1)))) = x0))
  have e20 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 (op (d1 x1 x2) h)) (d1 x1 x2))) (e6 x1 x2 x0).symm) : (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2)) = (d1 (op x0 (op (d1 x1 x2) (op (d1 x1 x2) (op x2 (op x2 x0))))) (d1 x1 x2))).trans ((e7 x0 (d1 x1 x2) (op x2 (op x2 x0))) : (d1 (op x0 (op (d1 x1 x2) (op (d1 x1 x2) (op x2 (op x2 x0))))) (d1 x1 x2)) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x1 x2))) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 x2)))) (e17 x0 x1).symm) : (op x0 (op x1 (op x1 x2))) = (op (d1 (d2 x0 x1) x1) (op x1 (op x1 x2)))).trans ((e6 (d2 x0 x1) x1 x2) : (op (d1 (d2 x0 x1) x1) (op x1 (op x1 x2))) = (d2 x0 x1)))
  have e30 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d2 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e16 x1 x1).symm) : (op (d1 x0 x1) (d2 x1 x1)) = (op (d1 x0 x1) (op x1 (op x1 (op x1 x1))))).trans ((e6 x0 x1 (op x1 x1)) : (op (d1 x0 x1) (op x1 (op x1 (op x1 x1)))) = x0))
  have e32 : ∀ (x0 x1 : M), (d1 (op x0 (d2 x1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) x1)) (e16 x1 x1).symm) : (d1 (op x0 (d2 x1 x1)) x1) = (d1 (op x0 (op x1 (op x1 (op x1 x1)))) x1)).trans ((e7 x0 x1 (op x1 x1)) : (d1 (op x0 (op x1 (op x1 (op x1 x1)))) x1) = x0))
  have e40 : ∀ (x0 x1 : M), (op x0 (d2 x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1 x1))) (e17 x0 x1).symm) : (op x0 (d2 x1 x1)) = (op (d1 (d2 x0 x1) x1) (d2 x1 x1))).trans ((e30 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (d2 x1 x1)) = (d2 x0 x1)))
  have e43 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (d1 (d1 (d2 x1 x1) x0) x1) := fun x0 x1 => (((e32 (op (op x0 x0) x0) x1).symm : (op (op x0 x0) x0) = (d1 (op (op (op x0 x0) x0) (d2 x1 x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e5 x0 (d2 x1 x1))) : (d1 (op (op (op x0 x0) x0) (d2 x1 x1)) x1) = (d1 (d1 (d2 x1 x1) x0) x1)))
  obtain ⟨d3, e68⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op x0 (op (d1 x1 x2) x1)) := ⟨fun x0 x1 x2 => (op x0 (op (d1 x1 x2) x1)), fun x0 x1 x2 => rfl⟩
  have e70 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1 x2) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d1 x1 x2))) (e68 x0 x1 x2)) : (d1 (d3 x0 x1 x2) (d1 x1 x2)) = (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2))).trans ((e20 x0 x1 x2) : (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2)) = x0))
  have e79 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (d3 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x1 x2))) (e70 x0 x1 x2).symm) : (d2 x0 (d1 x1 x2)) = (d2 (d1 (d3 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2))).trans ((e18 (d3 x0 x1 x2) (d1 x1 x2)) : (d2 (d1 (d3 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2)) = (d3 x0 x1 x2)))
  have e123 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0 x0) := fun x0 => (((e43 x0 x0) : (op (op x0 x0) x0) = (d1 (d1 (d2 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e17 x0 x0)) : (d1 (d1 (d2 x0 x0) x0) x0) = (d1 x0 x0)))
  have e144 : ∀ (x0 x1 : M), (op (d1 x0 x0) x1) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e123 x0).symm) : (op (d1 x0 x0) x1) = (op (op (op x0 x0) x0) x1)).trans ((e5 x0 x1) : (op (op (op x0 x0) x0) x1) = (d1 x1 x0)))
  have e145 : ∀ (x0 x1 : M), (d1 (d2 x0 x0) x1) = (d2 (d1 x1 x1) x0) := fun x0 x1 => (((e144 x1 (d2 x0 x0)).symm : (d1 (d2 x0 x0) x1) = (op (d1 x1 x1) (d2 x0 x0))).trans ((e40 (d1 x1 x1) x0) : (op (d1 x1 x1) (d2 x0 x0)) = (d2 (d1 x1 x1) x0)))
  have e147 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d1 x1 x2) x2)) = (d3 x0 x2 x2) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 (d1 h x2))) (e144 x2 x1).symm) : (op x0 (d1 (d1 x1 x2) x2)) = (op x0 (d1 (op (d1 x2 x2) x1) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e144 x2 (op (d1 x2 x2) x1)).symm) : (op x0 (d1 (op (d1 x2 x2) x1) x2)) = (op x0 (op (d1 x2 x2) (op (d1 x2 x2) x1))))).trans ((e23 x0 (d1 x2 x2) x1) : (op x0 (op (d1 x2 x2) (op (d1 x2 x2) x1))) = (d2 x0 (d1 x2 x2)))).trans ((e79 x0 x2 x2) : (d2 x0 (d1 x2 x2)) = (d3 x0 x2 x2)))
  have e160 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 (d2 (d1 x1 x1) x0) x1) := fun x0 x1 => (((e18 (d2 x0 x0) x1).symm : (d2 x0 x0) = (d2 (d1 (d2 x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e145 x0 x1)) : (d2 (d1 (d2 x0 x0) x1) x1) = (d2 (d2 (d1 x1 x1) x0) x1)))
  have e180 : ∀ (x0 x1 : M), (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e160 x1 x0).symm) : (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1) = (d1 (d2 x1 x1) x1)).trans ((e17 x1 x1) : (d1 (d2 x1 x1) x1) = x1))
  have e201 : ∀ (x0 x1 x2 : M), (d3 x0 x1 x1) = (op x0 (d1 x2 x1)) := fun x0 x1 x2 => (((e147 x0 (d2 x2 x1) x1).symm : (d3 x0 x1 x1) = (op x0 (d1 (d1 (d2 x2 x1) x1) x1))).trans ((congrArg (fun (h : M) => (op x0 (d1 h x1))) (e17 x2 x1)) : (op x0 (d1 (d1 (d2 x2 x1) x1) x1)) = (op x0 (d1 x2 x1))))
  have e208 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x0 x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e17 x1 x2).symm) : (op x0 x1) = (op x0 (d1 (d2 x1 x2) x2))).trans ((e201 x0 x2 (d2 x1 x2)).symm : (op x0 (d1 (d2 x1 x2) x2)) = (d3 x0 x2 x2)))
  have e218 : ∀ (x0 x1 : M), (d3 x0 x1 x1) = (op x0 x1) := fun x0 x1 => (((e201 x0 x1 (d2 (d2 (d1 x0 x0) x1) x0)) : (d3 x0 x1 x1) = (op x0 (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e180 x0 x1)) : (op x0 (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1)) = (op x0 x1)))
  have e231 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((e208 x0 x1 x2) : (op x0 x1) = (d3 x0 x2 x2)).trans ((e218 x0 x2) : (d3 x0 x2 x2) = (op x0 x2)))
  have e232 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((e231 x0 (d2 x2 x2) x1).symm : (op x0 x1) = (op x0 (d2 x2 x2))).trans ((e40 x0 x2) : (op x0 (d2 x2 x2)) = (d2 x0 x2)))
  have e254 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => (((((e160 x0 x0) : (d2 x0 x0) = (d2 (d2 (d1 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e232 (d1 x0 x0) x1 x0).symm) : (d2 (d2 (d1 x0 x0) x0) x0) = (d2 (op (d1 x0 x0) x1) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e144 x0 x1)) : (d2 (op (d1 x0 x0) x1) x0) = (d2 (d1 x1 x0) x0))).trans ((e18 x1 x0) : (d2 (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e254 ua ua).symm.trans (e254 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) x0) (op x1 (op x1 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
