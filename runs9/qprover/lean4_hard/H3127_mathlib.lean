import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x3) x3) x0)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x3) x3) x0)) (op x1 x1))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 x3) x3) x1)) (op x0 x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 x3) x3) x1)) (op x0 x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op (op x1 x2) x2) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x1 x2) x2) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x2) x2) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op (op x1 x2) x2) x0)) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d1 x1 x2 x3) (op x0 x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (e9 x1 x2 x3).symm) : (op x0 (op (d1 x1 x2 x3) (op x0 x0))) = (op x0 (op (op x1 (op (op (op x2 x3) x3) x1)) (op x0 x0)))).trans ((e4 x0 x1 x2 x3) : (op x0 (op (op x1 (op (op (op x2 x3) x3) x1)) (op x0 x0))) = x1))
  have e17 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op x0 x4) x2 x3) (op x0 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2 x3) (op x0 x0)), (e16 x0 h x2 x3)⟩) (op (d1 (op x0 x4) x2 x3) (op x0 x0)) x4 (e16 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x0) (op x1 x1)) := ⟨fun x0 x1 => (op (d1 x0 x0 x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1 x1) (op x0 x0)))).trans ((e16 x0 x1 x1 x1) : (op x0 (op (d1 x1 x1 x1) (op x0 x0))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1) (op x0 x1)) (op x0 x0))).trans ((e17 x0 (op x0 x1) (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1) (op x0 x1)) (op x0 x0)) = x1))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 x1) x2 x3) (op x0 x0)) = x1 := fun x0 x1 x2 x3 => ((e17 x0 x2 x3 x1) : (op (d1 (op x0 x1) x2 x3) (op x0 x0)) = x1)
  have e23 : ∀ (x0 x2 x3 x4 : M), (d1 (op x0 (op x4 (op x0 x0))) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op h (op x0 x0)))) (fun (h : M) => ⟨(d1 h x2 x3), (e16 x0 h x2 x3)⟩) (d1 (op x0 (op x4 (op x0 x0))) x2 x3) x4 (e16 x0 (op x0 (op x4 (op x0 x0))) x2 x3)
  have e24 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x1 (op x0 x0))) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e23 x0 x2 x3 x1) : (d1 (op x0 (op x1 (op x0 x0))) x2 x3) = x1)
  have e32 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) x0) = (op (op (op x1 x2) x2) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (op x0 (op (op (op x1 x2) x2) x0)) x0)).trans ((e21 x0 (op (op (op x1 x2) x2) x0)) : (d2 (op x0 (op (op (op x1 x2) x2) x0)) x0) = (op (op (op x1 x2) x2) x0)))
  have e40 : ∀ (x0 x1 x2 x3 : M), (op x0 x0) = (d2 x1 (d1 (op x0 x1) x2 x3)) := fun x0 x1 x2 x3 => (((e21 (d1 (op x0 x1) x2 x3) (op x0 x0)).symm : (op x0 x0) = (d2 (op (d1 (op x0 x1) x2 x3) (op x0 x0)) (d1 (op x0 x1) x2 x3))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x2 x3))) (e22 x0 x1 x2 x3)) : (d2 (op (d1 (op x0 x1) x2 x3) (op x0 x0)) (d1 (op x0 x1) x2 x3)) = (d2 x1 (d1 (op x0 x1) x2 x3))))
  have e44 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2) = (d1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x0 x3 x4).symm) : (d1 x0 x1 x2) = (d1 (op x0 (op (d1 x0 x3 x4) (op x0 x0))) x1 x2)).trans ((e24 x0 (d1 x0 x3 x4) x1 x2) : (d1 (op x0 (op (d1 x0 x3 x4) (op x0 x0))) x1 x2) = (d1 x0 x3 x4)))
  have e181 : ∀ (x0 x1 x2 : M), (d2 (d2 (d1 x0 x1 x2) x0) (op (op x1 x2) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op (op x1 x2) x2))) (e32 x0 x1 x2)) : (d2 (d2 (d1 x0 x1 x2) x0) (op (op x1 x2) x2)) = (d2 (op (op (op x1 x2) x2) x0) (op (op x1 x2) x2))).trans ((e21 (op (op x1 x2) x2) x0) : (d2 (op (op (op x1 x2) x2) x0) (op (op x1 x2) x2)) = x0))
  have e209 : ∀ (x0 x1 x2 x3 x4 : M), (d2 (d2 (d1 x0 x1 x2) x0) (op (op x3 x4) x4)) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d2 (d2 h x0) (op (op x3 x4) x4))) (e44 x0 x3 x4 x1 x2).symm) : (d2 (d2 (d1 x0 x1 x2) x0) (op (op x3 x4) x4)) = (d2 (d2 (d1 x0 x3 x4) x0) (op (op x3 x4) x4))).trans ((e181 x0 x3 x4) : (d2 (d2 (d1 x0 x3 x4) x0) (op (op x3 x4) x4)) = x0))
  obtain ⟨d3, e307⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d1 x0 x0 x0) x0) := ⟨fun x0 => (d2 (d1 x0 x0 x0) x0), fun x0 => rfl⟩
  have e309 : ∀ (x0 x1 x2 : M), (d2 (d3 x0) (op (op x1 x2) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op (op x1 x2) x2))) (e307 x0)) : (d2 (d3 x0) (op (op x1 x2) x2)) = (d2 (d2 (d1 x0 x0 x0) x0) (op (op x1 x2) x2))).trans ((e209 x0 x0 x0 x1 x2) : (d2 (d2 (d1 x0 x0 x0) x0) (op (op x1 x2) x2)) = x0))
  have e330 : ∀ (x0 x1 x2 : M), (d2 (d3 x0) (op x1 (d2 x1 x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d3 x0) (op h (d2 x1 x2)))) (e20 x2 x1).symm) : (d2 (d3 x0) (op x1 (d2 x1 x2))) = (d2 (d3 x0) (op (op x2 (d2 x1 x2)) (d2 x1 x2)))).trans ((e309 x0 x2 (d2 x1 x2)) : (d2 (d3 x0) (op (op x2 (d2 x1 x2)) (d2 x1 x2))) = x0))
  have e437 : ∀ (x0 x1 : M), (d2 (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d3 x0) h)) (e20 x1 x1).symm) : (d2 (d3 x0) x1) = (d2 (d3 x0) (op x1 (d2 x1 x1)))).trans ((e330 x0 x1 x1) : (d2 (d3 x0) (op x1 (d2 x1 x1))) = x0))
  have e451 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e40 x0 (d3 x1) x0 x0) : (op x0 x0) = (d2 (d3 x1) (d1 (op x0 (d3 x1)) x0 x0))).trans ((e437 x1 (d1 (op x0 (d3 x1)) x0 x0)) : (d2 (d3 x1) (d1 (op x0 (d3 x1)) x0 x0)) = x1))
  intro ua ub
  exact (e451 ua ua).symm.trans (e451 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x3) x3) x0)) (op x1 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
