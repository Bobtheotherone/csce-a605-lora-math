import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x0 (op x1 x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x0 (op x1 x1)) x0)) x1) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op x2 (op x0 x0)) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op (op x2 (op x0 x0)) x2)) x0) = x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op (op x0 (op x1 x1)) x0) = (d1 x0 x1))
  have e19 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e13 x2 x0).symm) : (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = (op (op (op x0 (op x0 x1)) (op (op x2 (op x0 x0)) x2)) x0)).trans ((e6 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op (op x2 (op x0 x0)) x2)) x0) = x2))
  have e20 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h x0)), (e19 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) x3 (e19 x0 x1 (op x3 x0))
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e21 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (op x1 x0)) (d1 x0 x1)) x1)).trans ((e19 x1 x0 x0) : (op (op (op x1 (op x1 x0)) (d1 x0 x1)) x1) = x0))
  have e24 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e21 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1))).trans ((e20 x1 (op x0 x1) x0) : (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1)) = x0))
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e20 x0 x1 x2) : (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = x2)
  have e26 : ∀ (x0 x1 x3 : M), (d1 (op (op (op x0 (op x0 x1)) x3) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (fun (h : M) => ⟨(d1 h x0), (e19 x0 x1 h)⟩) (d1 (op (op (op x0 (op x0 x1)) x3) x0) x0) x3 (e19 x0 x1 (op (op (op x0 (op x0 x1)) x3) x0))
  have e27 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e26 x0 x1 x2) : (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0) = x2)
  have e52 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 x2 (d1 (op x2 x0) x0)) := fun x0 x1 x2 => (((e24 (op x0 (op x0 x1)) (d1 (op x2 x0) x0)).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x2 x0) x0))) (e25 x0 x1 x2)) : (d2 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0)) = (d2 x2 (d1 (op x2 x0) x0))))
  have e58 : ∀ (x0 : M), (d1 (op (d1 x0 x0) x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 (op h x0) x0)) (e13 x0 x0).symm) : (d1 (op (d1 x0 x0) x0) x0) = (d1 (op (op (op x0 (op x0 x0)) x0) x0) x0)).trans ((e27 x0 x0 x0) : (d1 (op (op (op x0 (op x0 x0)) x0) x0) x0) = x0))
  have e70 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = (d1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e58 x0).symm) : (op (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) (d1 (op (d1 x0 x0) x0) x0))).trans ((e25 x0 x1 (d1 x0 x0)) : (op (op x0 (op x0 x1)) (d1 (op (d1 x0 x0) x0) x0)) = (d1 x0 x0)))
  have e95 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d2 (d1 x0 x0) x0) := fun x0 x1 => (((e24 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e70 x0 x1)) : (d2 (op (op x0 (op x0 x1)) x0) x0) = (d2 (d1 x0 x0) x0)))
  have e109 : ∀ (x0 x1 : M), (d2 (d2 (d1 x0 x0) x0) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e95 x0 x1).symm) : (d2 (d2 (d1 x0 x0) x0) (op x0 x1)) = (d2 (op x0 (op x0 x1)) (op x0 x1))).trans ((e24 x0 (op x0 x1)) : (d2 (op x0 (op x0 x1)) (op x0 x1)) = x0))
  have e130 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x0 x1)) (op x0 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x0 x2))) (e95 x0 x1)) : (d2 (op x0 (op x0 x1)) (op x0 x2)) = (d2 (d2 (d1 x0 x0) x0) (op x0 x2))).trans ((e109 x0 x2) : (d2 (d2 (d1 x0 x0) x0) (op x0 x2)) = x0))
  have e144 : ∀ (x0 x1 x2 : M), (d2 (op (d2 x0 x1) x0) (op (d2 x0 x1) x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op (d2 x0 x1) h) (op (d2 x0 x1) x2))) (e23 x0 x1).symm) : (d2 (op (d2 x0 x1) x0) (op (d2 x0 x1) x2)) = (d2 (op (d2 x0 x1) (op (d2 x0 x1) x1)) (op (d2 x0 x1) x2))).trans ((e130 (d2 x0 x1) x1 x2) : (d2 (op (d2 x0 x1) (op (d2 x0 x1) x1)) (op (d2 x0 x1) x2)) = (d2 x0 x1)))
  have e579 : ∀ (x0 x1 : M), (d2 x0 (op (d2 x0 x0) x1)) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op (d2 x0 x0) x1))) (e23 x0 x0).symm) : (d2 x0 (op (d2 x0 x0) x1)) = (d2 (op (d2 x0 x0) x0) (op (d2 x0 x0) x1))).trans ((e144 x0 x0 x1) : (d2 (op (d2 x0 x0) x0) (op (d2 x0 x0) x1)) = (d2 x0 x0)))
  have e602 : ∀ (x0 x1 : M), (op (d2 x0 x0) (op (d2 x0 x0) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (d2 x0 x0) x1))) (e579 x0 x1).symm) : (op (d2 x0 x0) (op (d2 x0 x0) x1)) = (op (d2 x0 (op (d2 x0 x0) x1)) (op (d2 x0 x0) x1))).trans ((e23 x0 (op (d2 x0 x0) x1)) : (op (d2 x0 (op (d2 x0 x0) x1)) (op (d2 x0 x0) x1)) = x0))
  have e612 : ∀ (x0 x1 : M), (d2 x0 (d1 (op x0 (d2 x1 x1)) (d2 x1 x1))) = x1 := fun x0 x1 => (((e52 (d2 x1 x1) x0 x0).symm : (d2 x0 (d1 (op x0 (d2 x1 x1)) (d2 x1 x1))) = (op (d2 x1 x1) (op (d2 x1 x1) x0))).trans ((e602 x1 x0) : (op (d2 x1 x1) (op (d2 x1 x1) x0)) = x1))
  have e627 : ∀ (x0 x2 : M), (d1 (op x0 (d2 (d2 x0 x2) (d2 x0 x2))) (d2 (d2 x0 x2) (d2 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op x0 (d2 h h)) (d2 h h)), (e612 x0 h)⟩) (d1 (op x0 (d2 (d2 x0 x2) (d2 x0 x2))) (d2 (d2 x0 x2) (d2 x0 x2))) x2 (e612 x0 (d2 x0 x2))
  obtain ⟨d3, e628⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 (d2 x0 x0)) (d2 x0 x0)) := ⟨fun x0 x1 => (d1 (op x1 (d2 x0 x0)) (d2 x0 x0)), fun x0 x1 => rfl⟩
  have e630 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e628 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 (d2 x1 x1)) (d2 x1 x1)))).trans ((e612 x0 x1) : (d2 x0 (d1 (op x0 (d2 x1 x1)) (d2 x1 x1))) = x1))
  have e631 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e628 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op x0 (d2 (d2 x0 x1) (d2 x0 x1))) (d2 (d2 x0 x1) (d2 x0 x1)))).trans ((e627 x0 x1) : (d1 (op x0 (d2 (d2 x0 x1) (d2 x0 x1))) (d2 (d2 x0 x1) (d2 x0 x1))) = x1))
  have e642 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e630 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e23 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e667 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = x0 := fun x0 x1 => ((((e631 x0 (op (d2 x0 x0) x1)).symm : (op (d2 x0 x0) x1) = (d3 (d2 x0 (op (d2 x0 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e579 x0 x1)) : (d3 (d2 x0 (op (d2 x0 x0) x1)) x0) = (d3 (d2 x0 x0) x0))).trans ((e631 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e724 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e642 (d2 x1 x1) x0).symm : x0 = (op (d2 x1 x1) (d3 (d2 x1 x1) x0))).trans ((e667 x1 (d3 (d2 x1 x1) x0)) : (op (d2 x1 x1) (d3 (d2 x1 x1) x0)) = x1))
  intro ua ub
  exact (e724 ua ua).symm.trans (e724 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x0 (op x1 x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
