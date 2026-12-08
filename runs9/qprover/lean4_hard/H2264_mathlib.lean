import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x0) (op x1 (op x0 x2))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x0) (op x1 (op x0 x2))) x2) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (op x1 x2))) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x1) (op x0 (op x1 x2))) x2) = x1)
  have e16 : ∀ (x0 x2 x3 : M), (op (op x0 (op x3 x2)) (op x0 (op (op x3 x2) x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op x0 h) (op x0 (op h x2))), (e6 x0 h x2)⟩) (op (op x0 (op x3 x2)) (op x0 (op (op x3 x2) x2))) x3 (e6 x0 (op x3 x2) x2)
  obtain ⟨d1, e17⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x0 (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 x0) (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x0 x0) (op x0 (op x0 x1))) x1)).trans ((e6 x0 x0 x1) : (op (op (op x0 x0) (op x0 (op x0 x1))) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op (op x0 x1) x1)))).trans ((e16 (op x0 x1) x1 x0) : (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op (op x0 x1) x1))) = x0))
  have e31 : ∀ (x0 x1 x2 : M), (op (op x0 (op (d1 x0 x1) (op x1 x2))) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (d1 x0 x1) (op x1 x2))) x2)) (e19 x0 x1).symm) : (op (op x0 (op (d1 x0 x1) (op x1 x2))) x2) = (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) (op x1 x2))) x2)).trans ((e6 (d1 x0 x1) x1 x2) : (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) (op x1 x2))) x2) = x1))
  have e69 : ∀ (x0 x2 x3 : M), (op (d1 x0 (op (op x0 x3) x2)) (op (op (op x0 x3) x2) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x2)) (fun (h : M) => ⟨(op (d1 x0 h) (op h x2)), (e31 x0 h x2)⟩) (op (d1 x0 (op (op x0 x3) x2)) (op (op (op x0 x3) x2) x2)) x3 (e31 x0 (op (op x0 x3) x2) x2)
  obtain ⟨d2, e70⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (d1 x1 x0) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (d1 x1 x0) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e71 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x1 x2)) = (d2 x1 x0 x2) := fun x0 x1 x2 => ((e70 x1 x0 x2).symm : (op (d1 x0 x1) (op x1 x2)) = (d2 x1 x0 x2))
  have e72 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e70 x1 x0 x2)) : (op (op x0 (d2 x1 x0 x2)) x2) = (op (op x0 (op (d1 x0 x1) (op x1 x2))) x2)).trans ((e31 x0 x1 x2) : (op (op x0 (op (d1 x0 x1) (op x1 x2))) x2) = x1))
  have e73 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x2) x0 x2) = x1 := fun x0 x1 x2 => (((e70 (op (op x0 x1) x2) x0 x2) : (d2 (op (op x0 x1) x2) x0 x2) = (op (d1 x0 (op (op x0 x1) x2)) (op (op (op x0 x1) x2) x2))).trans ((e69 x0 x2 x1) : (op (d1 x0 (op (op x0 x1) x2)) (op (op (op x0 x1) x2) x2)) = x1))
  have e90 : ∀ (x0 x2 x3 : M), (op x0 (d2 (op x3 x2) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (d2 h x0 x2)), (e72 x0 h x2)⟩) (op x0 (d2 (op x3 x2) x0 x2)) x3 (e72 x0 (op x3 x2) x2)
  have e91 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x2) x0 x2)) = x1 := fun x0 x1 x2 => ((e90 x0 x2 x1) : (op x0 (d2 (op x1 x2) x0 x2)) = x1)
  have e107 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) (d1 x0 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op h x1) (d1 x0 x2) x1)) (e19 x0 x2).symm) : (d2 (op x0 x1) (d1 x0 x2) x1) = (d2 (op (op (d1 x0 x2) x2) x1) (d1 x0 x2) x1)).trans ((e73 (d1 x0 x2) x2 x1) : (d2 (op (op (d1 x0 x2) x2) x1) (d1 x0 x2) x1) = x2))
  have e133 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x2 x1))) (e91 x2 x0 x1).symm) : (d1 x0 (d2 (op x0 x1) x2 x1)) = (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1))).trans ((e20 x2 (d2 (op x0 x1) x2 x1)) : (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1)) = x2))
  obtain ⟨d3, e163⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e165 : ∀ (x0 x1 : M), (d1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e163 x1 x0)) : (d1 x0 (d3 x1 x0)) = (d1 x0 (d2 (op x0 x1) x1 x1))).trans ((e133 x0 x1 x1) : (d1 x0 (d2 (op x0 x1) x1 x1)) = x1))
  have e176 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e165 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d1 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e19 x1 (d3 x0 x1)) : (op (d1 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e180 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2 x1) = (d3 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 x1) h x1)) (e165 x0 x2).symm) : (d2 (op x0 x1) x2 x1) = (d2 (op x0 x1) (d1 x0 (d3 x2 x0)) x1)).trans ((e107 x0 x1 (d3 x2 x0)) : (d2 (op x0 x1) (d1 x0 (d3 x2 x0)) x1) = (d3 x2 x0)))
  have e197 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (d3 x0 x2)) = (op (d1 x1 x0) x2) := fun x0 x1 x2 => (((e71 x1 x0 (d3 x0 x2)).symm : (d2 x0 x1 (d3 x0 x2)) = (op (d1 x1 x0) (op x0 (d3 x0 x2)))).trans ((congrArg (fun (h : M) => (op (d1 x1 x0) h)) (e176 x0 x2)) : (op (d1 x1 x0) (op x0 (d3 x0 x2))) = (op (d1 x1 x0) x2)))
  have e224 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (d3 x2 x0)) = (d3 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 (d3 x2 x0))) (e176 x2 x0).symm) : (d2 x0 x1 (d3 x2 x0)) = (d2 (op x2 (d3 x2 x0)) x1 (d3 x2 x0))).trans ((e180 x2 (d3 x2 x0) x1) : (d2 (op x2 (d3 x2 x0)) x1 (d3 x2 x0)) = (d3 x1 x2)))
  have e385 : ∀ (x0 x1 : M), (d3 x0 x1) = x0 := fun x0 x1 => ((((e224 x1 x0 x1).symm : (d3 x0 x1) = (d2 x1 x0 (d3 x1 x1))).trans ((e197 x1 x0 x1) : (d2 x1 x0 (d3 x1 x1)) = (op (d1 x0 x1) x1))).trans ((e19 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e388 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e385 x1 x0).symm) : (d1 x0 x1) = (d1 x0 (d3 x1 x0))).trans ((e165 x0 x1) : (d1 x0 (d3 x1 x0)) = x1))
  have e389 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e388 x1 x0).symm) : (op x0 x0) = (op (d1 x1 x0) x0)).trans ((e19 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e389 ua ua).symm.trans (e389 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x0) (op x1 (op x0 x2))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
