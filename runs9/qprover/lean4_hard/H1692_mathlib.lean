import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x0) x3)) x0)) (op x1 x2)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x0) x3)) x0)) (op x1 x2)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) (op x0 x2)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) (op x0 x2)) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op (op x1 x0) x2)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op (op x1 x0) x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 (op (op x1 x0) x2)) x0) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (d1 x1 x2 x3)) (op x0 x2)) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op x0 x2)) x0)) (e9 x1 x2 x3).symm) : (op (op (op x0 (d1 x1 x2 x3)) (op x0 x2)) x0) = (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) (op x0 x2)) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) (op x0 x2)) x0) = x1))
  have e17 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (d1 (op x4 x0) x2 x3)) (op x0 x2)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x2 x3)) (op x0 x2)), (e16 x0 h x2 x3)⟩) (op (op x0 (d1 (op x4 x0) x2 x3)) (op x0 x2)) x4 (e16 x0 (op x4 x0) x2 x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x0 x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x0 x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x0 x0)) (op x1 x0)) x1)).trans ((e16 x1 x0 x0 x0) : (op (op (op x1 (d1 x0 x0 x0)) (op x1 x0)) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) (op x0 x1) (op x0 x1))) (op x1 (op x0 x1)))).trans ((e17 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) (op x0 x1) (op x0 x1))) (op x1 (op x0 x1))) = x0))
  have e23 : ∀ (x0 x2 x3 x4 : M), (op x0 (d1 (op (op x4 (op x0 x2)) x0) x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x0 x2)) x0)) (fun (h : M) => ⟨(op x0 (d1 h x2 x3)), (e16 x0 h x2 x3)⟩) (op x0 (d1 (op (op x4 (op x0 x2)) x0) x2 x3)) x4 (e16 x0 (op (op x4 (op x0 x2)) x0) x2 x3)
  have e24 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 (op (op x1 (op x0 x2)) x0) x2 x3)) = x1 := fun x0 x1 x2 x3 => ((e23 x0 x2 x3 x1) : (op x0 (d1 (op (op x1 (op x0 x2)) x0) x2 x3)) = x1)
  have e25 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op (op x0 x4) (op x0 x2)) x0) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) (op x0 x2)) x0)) (fun (h : M) => ⟨(d1 h x2 x3), (e16 x0 h x2 x3)⟩) (d1 (op (op (op x0 x4) (op x0 x2)) x0) x2 x3) x4 (e16 x0 (op (op (op x0 x4) (op x0 x2)) x0) x2 x3)
  have e26 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x1) (op x0 x2)) x0) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e25 x0 x2 x3 x1) : (d1 (op (op (op x0 x1) (op x0 x2)) x0) x2 x3) = x1)
  have e35 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = (d1 x0 (d2 x1 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (e20 x1 x0).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (op (d2 x1 x0) x0) x2)) x0)).trans ((e9 x0 (d2 x1 x0) x2) : (op (op x0 (op (op (d2 x1 x0) x0) x2)) x0) = (d1 x0 (d2 x1 x0) x2)))
  have e75 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d1 (op (op x0 (op x1 x2)) x1) x2 x3)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (d1 (op (op x0 (op x1 x2)) x1) x2 x3))) (e24 x1 x0 x2 x3).symm) : (d2 x0 (d1 (op (op x0 (op x1 x2)) x1) x2 x3)) = (d2 (op x1 (d1 (op (op x0 (op x1 x2)) x1) x2 x3)) (d1 (op (op x0 (op x1 x2)) x1) x2 x3))).trans ((e21 x1 (d1 (op (op x0 (op x1 x2)) x1) x2 x3)) : (d2 (op x1 (d1 (op (op x0 (op x1 x2)) x1) x2 x3)) (d1 (op (op x0 (op x1 x2)) x1) x2 x3)) = x1))
  have e85 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (op x0 (d1 x0 x1 x3)) (op x0 x1)) x0) x1 x2)).trans ((e26 x0 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (op x0 (d1 x0 x1 x3)) (op x0 x1)) x0) x1 x2) = (d1 x0 x1 x3)))
  have e452 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op x0 (op (d2 x0 x4) x2)) (d2 x0 x4)) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op (op x0 (op h x2)) h) x2 x3), (e75 x0 h x2 x3)⟩) (d1 (op (op x0 (op (d2 x0 x4) x2)) (d2 x0 x4)) x2 x3) x4 (e75 x0 (d2 x0 x4) x2 x3)
  obtain ⟨d3, e453⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op (op x1 (op x0 x0)) x0) x0 x0) := ⟨fun x0 x1 => (d1 (op (op x1 (op x0 x0)) x0) x0 x0), fun x0 x1 => rfl⟩
  have e455 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e453 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op (op x0 (op x1 x1)) x1) x1 x1))).trans ((e75 x0 x1 x1 x1) : (d2 x0 (d1 (op (op x0 (op x1 x1)) x1) x1 x1)) = x1))
  have e456 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e453 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (op x0 (op (d2 x0 x1) (d2 x0 x1))) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e452 x0 (d2 x0 x1) (d2 x0 x1) x1) : (d1 (op (op x0 (op (d2 x0 x1) (d2 x0 x1))) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  obtain ⟨d4, e458⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (op (op x1 (op x0 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x0 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e459 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (d4 x1 x0 x2) := fun x0 x1 x2 => ((e458 x1 x0 x2).symm : (op (op x0 (op x1 x2)) x1) = (d4 x1 x0 x2))
  have e484 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e455 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e20 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e487 : ∀ (x0 x1 : M), (d3 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e21 x0 x1).symm) : (d3 x0 (op x0 x1)) = (d3 (d2 (op x0 x1) x1) (op x0 x1))).trans ((e456 (op x0 x1) x1) : (d3 (d2 (op x0 x1) x1) (op x0 x1)) = x1))
  have e505 : ∀ (x0 x1 x2 : M), (d2 (d4 x0 x1 x2) x0) = (op x1 (op x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e459 x1 x0 x2).symm) : (d2 (d4 x0 x1 x2) x0) = (d2 (op (op x1 (op x0 x2)) x0) x0)).trans ((e21 (op x1 (op x0 x2)) x0) : (d2 (op (op x1 (op x0 x2)) x0) x0) = (op x1 (op x0 x2))))
  have e516 : ∀ (x0 x1 : M), (d1 x0 (d2 x0 x0) x1) = (d4 x0 x0 x1) := fun x0 x1 => (((e35 x0 x0 x1).symm : (d1 x0 (d2 x0 x0) x1) = (op (op x0 (op x0 x1)) x0)).trans ((e459 x0 x0 x1) : (op (op x0 (op x0 x1)) x0) = (d4 x0 x0 x1)))
  have e612 : ∀ (x0 x1 x2 : M), (d4 x0 x0 x1) = (d4 x0 x0 x2) := fun x0 x1 x2 => ((((e516 x0 x1).symm : (d4 x0 x0 x1) = (d1 x0 (d2 x0 x0) x1)).trans ((e85 x0 (d2 x0 x0) x2 x1).symm : (d1 x0 (d2 x0 x0) x1) = (d1 x0 (d2 x0 x0) x2))).trans ((e516 x0 x2) : (d1 x0 (d2 x0 x0) x2) = (d4 x0 x0 x2)))
  have e690 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e505 x0 x0 x1).symm : (op x0 (op x0 x1)) = (d2 (d4 x0 x0 x1) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e612 x0 x2 x1).symm) : (d2 (d4 x0 x0 x1) x0) = (d2 (d4 x0 x0 x2) x0))).trans ((e505 x0 x0 x2) : (d2 (d4 x0 x0 x2) x0) = (op x0 (op x0 x2))))
  have e712 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e487 x0 (op x0 x1)).symm : (op x0 x1) = (d3 x0 (op x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e690 x0 x2 x1).symm) : (d3 x0 (op x0 (op x0 x1))) = (d3 x0 (op x0 (op x0 x2))))).trans ((e487 x0 (op x0 x2)) : (d3 x0 (op x0 (op x0 x2))) = (op x0 x2)))
  have e741 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e712 x0 (d3 x0 x2) x1).symm : (op x0 x1) = (op x0 (d3 x0 x2))).trans ((e484 x0 x2) : (op x0 (d3 x0 x2)) = x2))
  intro ua ub
  exact (e741 ua ua ua).symm.trans (e741 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x0) x3)) x0)) (op x1 x2)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
