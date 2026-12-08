import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) (op (op x2 x0) (op (op x1 x1) x0))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) (op (op x2 x0) (op (op x1 x1) x0))) x1)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) (op (op x2 x1) (op (op x0 x0) x1))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x1) (op (op x2 x1) (op (op x0 x0) x1))) x0)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x0) (op (op x1 x0) (op (op x2 x2) x0))) := ⟨fun x0 x1 x2 => (op (op x0 x0) (op (op x1 x0) (op (op x2 x2) x0))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 x0) (op (op x2 x2) x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x0) (op (op x1 x0) (op (op x2 x2) x0))) = (d1 x0 x1 x2))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2 x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e9 x1 x2 x0).symm) : (op x0 (op (d1 x1 x2 x0) x0)) = (op x0 (op (op (op x1 x1) (op (op x2 x1) (op (op x0 x0) x1))) x0))).trans ((e4 x0 x1 x2) : (op x0 (op (op (op x1 x1) (op (op x2 x1) (op (op x0 x0) x1))) x0)) = x1))
  have e15 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e14 x0 h x2)⟩) (op (d1 (op x0 x3) x2 x0) x0) x3 (e14 x0 (op x0 x3) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d2 x0 x1))
  have e18 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1 x0) x0))).trans ((e14 x0 x1 x1) : (op x0 (op (d1 x1 x1 x0) x0)) = x1))
  have e19 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1) x0) x0)).trans ((e15 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1) x0) x0) = x1))
  have e20 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e15 x0 x2 x1) : (op (d1 (op x0 x1) x2 x0) x0) = x1)
  have e21 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 x0)) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(d1 h x2 x0), (e14 x0 h x2)⟩) (d1 (op x0 (op x3 x0)) x2 x0) x3 (e14 x0 (op x0 (op x3 x0)) x2)
  have e22 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x0)) x2 x0) = x1 := fun x0 x1 x2 => ((e21 x0 x2 x1) : (d1 (op x0 (op x1 x0)) x2 x0) = x1)
  have e37 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 x0) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 x0) x2 x1))) (e20 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 x0) x2 x1)) = (d2 (op (d1 (op x1 x0) x2 x1) x1) (d1 (op x1 x0) x2 x1))).trans ((e19 (d1 (op x1 x0) x2 x1) x1) : (d2 (op (d1 (op x1 x0) x2 x1) x1) (d1 (op x1 x0) x2 x1)) = x1))
  have e45 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((((e22 x1 (d1 x0 x0 x1) x2).symm : (d1 x0 x0 x1) = (d1 (op x1 (op (d1 x0 x0 x1) x1)) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (op x1 h) x2 x1)) (e17 x0 x1)) : (d1 (op x1 (op (d1 x0 x0 x1) x1)) x2 x1) = (d1 (op x1 (d2 x0 x1)) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e18 x1 x0)) : (d1 (op x1 (d2 x0 x1)) x2 x1) = (d1 x0 x2 x1)))
  obtain ⟨d3, e69⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x0 x1) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 x1) x0 x0), fun x0 x1 => rfl⟩
  have e71 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e69 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x1 x0) x1 x1))).trans ((e37 x0 x1 x1) : (d2 x0 (d1 (op x1 x0) x1 x1)) = x1))
  have e77 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e71 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e18 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e88 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op (op x2 x2) x0))) = (d1 x0 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x0) (op h (op (op x2 x2) x0)))) (e77 x0 x1).symm) : (op (op x0 x0) (op x1 (op (op x2 x2) x0))) = (op (op x0 x0) (op (op (d3 x0 x1) x0) (op (op x2 x2) x0)))).trans ((e9 x0 (d3 x0 x1) x2) : (op (op x0 x0) (op (op (d3 x0 x1) x0) (op (op x2 x2) x0))) = (d1 x0 (d3 x0 x1) x2))).trans ((e45 x0 x2 (d3 x0 x1)).symm : (d1 x0 (d3 x0 x1) x2) = (d1 x0 x0 x2)))
  have e207 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (op (op x0 x0) x2) := fun x0 x1 x2 => (((e88 x0 (d3 (op (op x1 x1) x0) x2) x1).symm : (d1 x0 x0 x1) = (op (op x0 x0) (op (d3 (op (op x1 x1) x0) x2) (op (op x1 x1) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) (e77 (op (op x1 x1) x0) x2)) : (op (op x0 x0) (op (d3 (op (op x1 x1) x0) x2) (op (op x1 x1) x0))) = (op (op x0 x0) x2)))
  have e220 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = x2 := fun x0 x1 x2 => (((e207 x0 x1 (d2 x2 (op x0 x0))) : (d1 x0 x0 x1) = (op (op x0 x0) (d2 x2 (op x0 x0)))).trans ((e18 (op x0 x0) x2) : (op (op x0 x0) (d2 x2 (op x0 x0))) = x2))
  intro ua ub
  exact (e220 ua ua ua).symm.trans (e220 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) (op (op x2 x0) (op (op x1 x1) x0))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
