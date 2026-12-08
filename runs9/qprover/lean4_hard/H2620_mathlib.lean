import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op (op x1 x0) (op x1 (op x1 x2))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op (op x1 x0) (op x1 (op x1 x2))) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op (op x0 x1) (op x0 (op x0 x2))) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op (op x0 x1) (op x0 (op x0 x2))) x1)) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op x0 (op x3 x0)) (op x0 (op x0 x2))) (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op (op (op x0 h) (op x0 (op x0 x2))) h)), (e2 x0 h x2)⟩) (op (op x0 x0) (op (op (op x0 (op x3 x0)) (op x0 (op x0 x2))) (op x3 x0))) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op (op (op x1 x0) (op x1 (op x1 x0))) x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op (op (op x1 x0) (op x1 (op x1 x0))) x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 x1) (op (op (op x1 x0) (op x1 (op x1 x0))) x0)) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 x1) (op (op (op x1 x0) (op x1 (op x1 x0))) x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 x1) (op (op (op x1 (op x0 x1)) (op x1 (op x1 (op x0 x1)))) (op x0 x1)))).trans ((e3 x1 (op x0 x1) x0) : (op (op x1 x1) (op (op (op x1 (op x0 x1)) (op x1 (op x1 (op x0 x1)))) (op x0 x1))) = x0))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op (op x0 x0) x3) x0)) (op x0 (op x0 x2))) (op (op (op x0 x0) x3) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(op (op (op x0 h) (op x0 (op x0 x2))) h), (e2 x0 h x2)⟩) (op (op (op x0 (op (op (op x0 x0) x3) x0)) (op x0 (op x0 x2))) (op (op (op x0 x0) x3) x0)) x3 (e2 x0 (op (op (op x0 x0) x3) x0) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) (op x1 (op x1 x0))) x0) := ⟨fun x0 x1 => (op (op (op x1 x0) (op x1 (op x1 x0))) x0), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e10 x1 x0)) : (op (op (op x0 x0) (d2 x1 x0)) x0) = (op (op (op x0 x0) (op (op (op x0 x1) (op x0 (op x0 x1))) x1)) x0)).trans ((e2 x0 x1 x1) : (op (op (op x0 x0) (op (op (op x0 x1) (op x0 (op x0 x1))) x1)) x0) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op (op x0 x0) x1) x0) x0) = x1 := fun x0 x1 => (((e10 (op (op (op x0 x0) x1) x0) x0) : (d2 (op (op (op x0 x0) x1) x0) x0) = (op (op (op x0 (op (op (op x0 x0) x1) x0)) (op x0 (op x0 (op (op (op x0 x0) x1) x0)))) (op (op (op x0 x0) x1) x0))).trans ((e9 x0 (op (op (op x0 x0) x1) x0) x1) : (op (op (op x0 (op (op (op x0 x0) x1) x0)) (op x0 (op x0 (op (op (op x0 x0) x1) x0)))) (op (op (op x0 x0) x1) x0)) = x1))
  have e20 : ∀ (x0 x2 : M), (op (op x0 x0) (d2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (d2 h x0)), (e12 x0 h)⟩) (op (op x0 x0) (d2 (op x2 x0) x0)) x2 (e12 x0 (op x2 x0))
  have e21 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e20 x0 x1) : (op (op x0 x0) (d2 (op x1 x0) x0)) = x1)
  have e24 : ∀ (x0 x2 : M), (op (op (op x0 x0) (d2 x2 x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op (op x0 x0) h) x0), (e13 x0 h)⟩) (op (op (op x0 x0) (d2 x2 x0)) x0) x2 (e13 x0 (d2 x2 x0))
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 x1) x0) x1), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = (d3 x1 x0) := fun x0 x1 => ((e25 x1 x0).symm : (op (op (op x0 x0) x1) x0) = (d3 x1 x0))
  have e27 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e25 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op (op x1 x1) x0) x1) x1)).trans ((e13 x1 x0) : (d2 (op (op (op x1 x1) x0) x1) x1) = x0))
  have e28 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e25 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op (op x1 x1) (d2 x0 x1)) x1)).trans ((e24 x1 x0) : (op (op (op x1 x1) (d2 x0 x1)) x1) = x0))
  have e29 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (op x0 x2))) x1) = (d2 x1 x0) := fun x0 x1 x2 => (((e13 x0 (op (op (op x0 x1) (op x0 (op x0 x2))) x1)).symm : (op (op (op x0 x1) (op x0 (op x0 x2))) x1) = (d2 (op (op (op x0 x0) (op (op (op x0 x1) (op x0 (op x0 x2))) x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e2 x0 x1 x2)) : (d2 (op (op (op x0 x0) (op (op (op x0 x1) (op x0 (op x0 x2))) x1)) x0) x0) = (d2 x1 x0)))
  have e32 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 (d3 x1 x0) x0) := fun x0 x1 => (((e7 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d1 (op (op (op x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e26 x0 x1)) : (d1 (op (op (op x0 x0) x1) x0) x0) = (d1 (d3 x1 x0) x0)))
  have e34 : ∀ (x0 x1 : M), (d1 x0 (d2 (op x0 x1) x1)) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x1))) (e21 x1 x0).symm) : (d1 x0 (d2 (op x0 x1) x1)) = (d1 (op (op x1 x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1))).trans ((e7 (op x1 x1) (d2 (op x0 x1) x1)) : (d1 (op (op x1 x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) = (op x1 x1)))
  have e64 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = (d2 x0 x0) := fun x0 x1 => ((((e6 (d3 (op x0 (op x0 x1)) x0) x0).symm : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (d3 (op x0 (op x0 x1)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e32 x0 (op x0 (op x0 x1))).symm) : (op (d1 (d3 (op x0 (op x0 x1)) x0) x0) x0) = (op (op (op x0 x0) (op x0 (op x0 x1))) x0))).trans ((e29 x0 x0 x1) : (op (op (op x0 x0) (op x0 (op x0 x1))) x0) = (d2 x0 x0)))
  have e73 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d2 (d2 x0 x0) x0) := fun x0 x1 => (((e27 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d2 (d3 (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e64 x0 x1)) : (d2 (d3 (op x0 (op x0 x1)) x0) x0) = (d2 (d2 x0 x0) x0)))
  have e78 : ∀ (x0 x1 : M), (d1 (d2 (d2 x0 x0) x0) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e73 x0 x1).symm) : (d1 (d2 (d2 x0 x0) x0) (op x0 x1)) = (d1 (op x0 (op x0 x1)) (op x0 x1))).trans ((e7 x0 (op x0 x1)) : (d1 (op x0 (op x0 x1)) (op x0 x1)) = x0))
  have e88 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) (op x0 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x2))) (e73 x0 x1)) : (d1 (op x0 (op x0 x1)) (op x0 x2)) = (d1 (d2 (d2 x0 x0) x0) (op x0 x2))).trans ((e78 x0 x2) : (d1 (d2 (d2 x0 x0) x0) (op x0 x2)) = x0))
  have e94 : ∀ (x0 x1 x2 : M), (d1 (op (d1 x0 x1) x0) (op (d1 x0 x1) x2)) = (d1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op (d1 x0 x1) h) (op (d1 x0 x1) x2))) (e6 x0 x1).symm) : (d1 (op (d1 x0 x1) x0) (op (d1 x0 x1) x2)) = (d1 (op (d1 x0 x1) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x2))).trans ((e88 (d1 x0 x1) x1 x2) : (d1 (op (d1 x0 x1) (op (d1 x0 x1) x1)) (op (d1 x0 x1) x2)) = (d1 x0 x1)))
  have e244 : ∀ (x0 x1 x2 : M), (d1 (d1 (d3 x0 x1) x1) (d1 (d3 x2 x1) x1)) = (op x1 x1) := fun x0 x1 x2 => (((((((congrArg (fun (h : M) => (d1 (d1 (d3 x0 x1) x1) h)) (e32 x1 x2).symm) : (d1 (d1 (d3 x0 x1) x1) (d1 (d3 x2 x1) x1)) = (d1 (d1 (d3 x0 x1) x1) (op (op x1 x1) x2))).trans ((congrArg (fun (h : M) => (d1 (d1 (d3 x0 x1) x1) (op h x2))) (e34 x0 x1).symm) : (d1 (d1 (d3 x0 x1) x1) (op (op x1 x1) x2)) = (d1 (d1 (d3 x0 x1) x1) (op (d1 x0 (d2 (op x0 x1) x1)) x2)))).trans ((congrArg (fun (h : M) => (d1 h (op (d1 x0 (d2 (op x0 x1) x1)) x2))) (e32 x1 x0).symm) : (d1 (d1 (d3 x0 x1) x1) (op (d1 x0 (d2 (op x0 x1) x1)) x2)) = (d1 (op (op x1 x1) x0) (op (d1 x0 (d2 (op x0 x1) x1)) x2)))).trans ((congrArg (fun (h : M) => (d1 (op h x0) (op (d1 x0 (d2 (op x0 x1) x1)) x2))) (e34 x0 x1).symm) : (d1 (op (op x1 x1) x0) (op (d1 x0 (d2 (op x0 x1) x1)) x2)) = (d1 (op (d1 x0 (d2 (op x0 x1) x1)) x0) (op (d1 x0 (d2 (op x0 x1) x1)) x2)))).trans ((e94 x0 (d2 (op x0 x1) x1) x2) : (d1 (op (d1 x0 (d2 (op x0 x1) x1)) x0) (op (d1 x0 (d2 (op x0 x1) x1)) x2)) = (d1 x0 (d2 (op x0 x1) x1)))).trans ((e34 x0 x1) : (d1 x0 (d2 (op x0 x1) x1)) = (op x1 x1)))
  have e396 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) (d1 (d3 x2 x1) x1)) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d1 h x1) (d1 (d3 x2 x1) x1))) (e28 x0 x1).symm) : (d1 (d1 x0 x1) (d1 (d3 x2 x1) x1)) = (d1 (d1 (d3 (d2 x0 x1) x1) x1) (d1 (d3 x2 x1) x1))).trans ((e244 (d2 x0 x1) x1 x2) : (d1 (d1 (d3 (d2 x0 x1) x1) x1) (d1 (d3 x2 x1) x1)) = (op x1 x1)))
  have e415 : ∀ (x0 x1 x2 : M), (d1 x0 (d1 (d3 x1 x2) x2)) = (op x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d1 (d3 x1 x2) x2))) (e7 x0 x2).symm) : (d1 x0 (d1 (d3 x1 x2) x2)) = (d1 (d1 (op x0 x2) x2) (d1 (d3 x1 x2) x2))).trans ((e396 (op x0 x2) x2 x1) : (d1 (d1 (op x0 x2) x2) (d1 (d3 x1 x2) x2)) = (op x2 x2)))
  have e439 : ∀ (x0 x1 x2 : M), (d1 (d3 (d1 (d3 x0 x1) x1) x1) x1) = x2 := fun x0 x1 x2 => ((((e32 x1 (d1 (d3 x0 x1) x1)).symm : (d1 (d3 (d1 (d3 x0 x1) x1) x1) x1) = (op (op x1 x1) (d1 (d3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op h (d1 (d3 x0 x1) x1))) (e415 x2 x0 x1).symm) : (op (op x1 x1) (d1 (d3 x0 x1) x1)) = (op (d1 x2 (d1 (d3 x0 x1) x1)) (d1 (d3 x0 x1) x1)))).trans ((e6 x2 (d1 (d3 x0 x1) x1)) : (op (d1 x2 (d1 (d3 x0 x1) x1)) (d1 (d3 x0 x1) x1)) = x2))
  intro ua ub
  exact (e439 ua ua ua).symm.trans (e439 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op (op x1 x0) (op x1 (op x1 x2))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
