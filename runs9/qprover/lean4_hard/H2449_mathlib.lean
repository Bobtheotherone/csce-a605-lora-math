import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 x0) (op x2 x1)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 x0) (op x2 x1)) x0)) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x1 x1) (op x2 x0)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op (op x1 x1) (op x2 x0)) x1)) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op (op x3 x0) (op x3 x0)) (op x2 x0)) (op x3 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op (op h h) (op x2 x0)) h)) x0), (e2 x0 h x2)⟩) (op (op x0 (op (op (op (op x3 x0) (op x3 x0)) (op x2 x0)) (op x3 x0))) x0) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op (op x0 x0) (op x0 x1)) x0)) x1) := ⟨fun x0 x1 => (op (op x1 (op (op (op x0 x0) (op x0 x1)) x0)) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op (op x0 x0) (op x0 x1)) x0)) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 (op (op (op x0 x0) (op x0 x1)) x0)) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x1)) (op x0 x1))) x1)).trans ((e3 x1 (op x0 x1) x0) : (op (op x1 (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x1)) (op x0 x1))) x1) = x0))
  have e15 : ∀ (x0 x2 x3 : M), (op (op (op (op (op (op x0 x3) x0) x0) (op (op (op x0 x3) x0) x0)) (op x2 x0)) (op (op (op x0 x3) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op (op h h) (op x2 x0)) h), (e2 x0 h x2)⟩) (op (op (op (op (op (op x0 x3) x0) x0) (op (op (op x0 x3) x0) x0)) (op x2 x0)) (op (op (op x0 x3) x0) x0)) x3 (e2 x0 (op (op (op x0 x3) x0) x0) x2)
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x0 x0) (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op (op x0 x0) (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1 x0)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e16 x1 x0)) : (op (op (op x0 (d3 x1 x0)) x0) x0) = (op (op (op x0 (op (op (op x1 x1) (op x1 x0)) x1)) x0) x0)).trans ((e2 x0 x1 x1) : (op (op (op x0 (op (op (op x1 x1) (op x1 x0)) x1)) x0) x0) = x1))
  have e19 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0) x0) = x1 := fun x0 x1 => (((e16 (op (op (op x0 x1) x0) x0) x0) : (d3 (op (op (op x0 x1) x0) x0) x0) = (op (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) x0)) (op (op (op x0 x1) x0) x0))).trans ((e15 x0 (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) x0)) (op (op (op x0 x1) x0) x0)) = x1))
  have e36 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h x0)), (e18 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0) x0)) x2 (e18 x0 (op (op x2 x0) x0))
  have e37 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0) x0)) = x1 := fun x0 x1 => ((e36 x0 x1) : (op x0 (d3 (op (op x1 x0) x0) x0)) = x1)
  have e47 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x1 x2)) x0) = (d3 x0 x2) := fun x0 x1 x2 => (((e19 x2 (op (op (op x0 x0) (op x1 x2)) x0)).symm : (op (op (op x0 x0) (op x1 x2)) x0) = (d3 (op (op (op x2 (op (op (op x0 x0) (op x1 x2)) x0)) x2) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e2 x2 x0 x1)) : (d3 (op (op (op x2 (op (op (op x0 x0) (op x1 x2)) x0)) x2) x2) x2) = (d3 x0 x2)))
  have e80 : ∀ (x0 x1 : M), (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op (op x0 x1) x1) x1))) (e37 x1 x0).symm) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1))).trans ((e7 x1 (d3 (op (op x0 x1) x1) x1)) : (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1)) = x1))
  obtain ⟨d5, e107⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e109 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e107 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op (op x0 x1) x1) x1))).trans ((e80 x0 x1) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1))
  have e115 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e109 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e6 x1 (d5 x0 x1)) : (op (d1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e200 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (op (op (op x0 x0) x2) x0) := fun x0 x1 x2 => (((e47 x0 (d1 x2 x1) x1).symm : (d3 x0 x1) = (op (op (op x0 x0) (op (d1 x2 x1) x1)) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e6 x2 x1)) : (op (op (op x0 x0) (op (d1 x2 x1) x1)) x0) = (op (op (op x0 x0) x2) x0)))
  have e226 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e115 (op x1 x1) x0).symm) : (op x0 x1) = (op (op (op x1 x1) (d5 (op x1 x1) x0)) x1)).trans ((e200 x1 x2 (d5 (op x1 x1) x0)).symm : (op (op (op x1 x1) (d5 (op x1 x1) x0)) x1) = (d3 x1 x2)))
  have e246 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((e226 (d1 x2 x0) x0 x1).symm : (d3 x0 x1) = (op (d1 x2 x0) x0)).trans ((e6 x2 x0) : (op (d1 x2 x0) x0) = x2))
  intro ua ub
  exact (e246 ua ua ua).symm.trans (e246 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 x0) (op x2 x1)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
