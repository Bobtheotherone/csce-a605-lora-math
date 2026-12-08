import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x0 x1)) x2) x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x0 x1)) x2) x0)) x1) (op x1 x1)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x1 (op x1 x0)) x2) x1)) x0) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op (op x1 (op x1 x0)) x2) x1)) x0) (op x0 x0)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 (op x0 x1)) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 (op x0 x1)) x2) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x2) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op (op x0 (op x0 x1)) x2) x0) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x0 x2)) x0) (op x0 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) (op x0 x0))) (e9 x1 x0 x2).symm) : (op (op (op x0 (d1 x1 x0 x2)) x0) (op x0 x0)) = (op (op (op x0 (op (op (op x1 (op x1 x0)) x2) x1)) x0) (op x0 x0))).trans ((e4 x0 x1 x2) : (op (op (op x0 (op (op (op x1 (op x1 x0)) x2) x1)) x0) (op x0 x0)) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op (op x0 (d1 (op x3 (op x0 x0)) x0 x2)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (d1 h x0 x2)) x0), (e16 x0 h x2)⟩) (op (op x0 (d1 (op x3 (op x0 x0)) x0 x2)) x0) x3 (e16 x0 (op x3 (op x0 x0)) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x1 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x1 x0)) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e18 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op x1 (d1 x0 x1 x0)) x1) (op x1 x1))).trans ((e16 x1 x0 x0) : (op (op (op x1 (d1 x0 x1 x0)) x1) (op x1 x1)) = x0))
  have e22 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 (op x1 (op x0 x0)) x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op (op x0 (d1 (op x1 (op x0 x0)) x0 x2)) x0) = x1)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e24 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d3 x1 x0))
  obtain ⟨d4, e44⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e45 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d4 x0 x1) := fun x0 x1 => ((e44 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d4 x0 x1))
  have e77 : ∀ (x0 x2 x3 : M), (op (op (op x0 (d1 x3 x0 x2)) x0) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (d1 h x0 x2)) x0)) (fun (h : M) => ⟨(op h (op x0 x0)), (e22 x0 h x2)⟩) (op (op (op x0 (d1 x3 x0 x2)) x0) (op x0 x0)) x3 (e22 x0 (op (op x0 (d1 x3 x0 x2)) x0) x2)
  have e78 : ∀ (x0 x1 x2 : M), (d4 (op x0 (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((e45 (op x0 (d1 x1 x0 x2)) x0).symm : (d4 (op x0 (d1 x1 x0 x2)) x0) = (op (op (op x0 (d1 x1 x0 x2)) x0) (op x0 x0))).trans ((e77 x0 x2 x1) : (op (op (op x0 (d1 x1 x0 x2)) x0) (op x0 x0)) = x1))
  have e87 : ∀ (x0 x2 x3 : M), (op x0 (d1 (d4 x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e78 x0 h x2)⟩) (op x0 (d1 (d4 x3 x0) x0 x2)) x3 (e78 x0 (d4 x3 x0) x2)
  obtain ⟨d5, e88⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e89 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((e25 x1 x0).symm : (d3 x0 x1) = (op x1 (d1 x0 x1 x0))).trans ((e88 x0 x1).symm : (op x1 (d1 x0 x1 x0)) = (d5 x0 x1)))
  have e90 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e88 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op x1 (d1 x0 x1 x0)) x1)).trans ((e78 x1 x0 x0) : (d4 (op x1 (d1 x0 x1 x0)) x1) = x0))
  have e91 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((e88 (d4 x0 x1) x1) : (d5 (d4 x0 x1) x1) = (op x1 (d1 (d4 x0 x1) x1 (d4 x0 x1)))).trans ((e87 x1 (d4 x0 x1) x0) : (op x1 (d1 (d4 x0 x1) x1 (d4 x0 x1))) = x0))
  have e93 : ∀ (x0 x2 x3 : M), (d1 (d4 (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e78 x0 h x2)⟩) (d1 (d4 (op x0 x3) x0) x0 x2) x3 (e78 x0 (d4 (op x0 x3) x0) x2)
  have e94 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e93 x0 x2 x1) : (d1 (d4 (op x0 x1) x0) x0 x2) = x1)
  have e99 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d5 x1 x0) := fun x0 x1 x2 => (((e91 (op x0 (d1 x1 x0 x2)) x0).symm : (op x0 (d1 x1 x0 x2)) = (d5 (d4 (op x0 (d1 x1 x0 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e78 x0 x1 x2)) : (d5 (d4 (op x0 (d1 x1 x0 x2)) x0) x0) = (d5 x1 x0)))
  have e107 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((((e94 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (d4 (op x1 (d1 x0 x1 x0)) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x1 x2)) (e25 x1 x0)) : (d1 (d4 (op x1 (d1 x0 x1 x0)) x1) x1 x2) = (d1 (d4 (d3 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x1 x2)) (e89 x0 x1)) : (d1 (d4 (d3 x0 x1) x1) x1 x2) = (d1 (d4 (d5 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e90 x0 x1)) : (d1 (d4 (d5 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e134 : ∀ (x0 x1 x2 : M), (op (d5 x0 (op x1 (op x1 x2))) x1) = (d1 x1 x2 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x1)) (e99 (op x1 (op x1 x2)) x0 x0).symm) : (op (d5 x0 (op x1 (op x1 x2))) x1) = (op (op (op x1 (op x1 x2)) (d1 x0 (op x1 (op x1 x2)) x0)) x1)).trans ((e9 x1 x2 (d1 x0 (op x1 (op x1 x2)) x0)) : (op (op (op x1 (op x1 x2)) (d1 x0 (op x1 (op x1 x2)) x0)) x1) = (d1 x1 x2 (d1 x0 (op x1 (op x1 x2)) x0)))).trans ((e107 x1 x2 (d1 x0 (op x1 (op x1 x2)) x0)).symm : (d1 x1 x2 (d1 x0 (op x1 (op x1 x2)) x0)) = (d1 x1 x2 x1)))
  have e174 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e91 x0 (op x1 (op x1 x2))).symm) : (op x0 x1) = (op (d5 (d4 x0 (op x1 (op x1 x2))) (op x1 (op x1 x2))) x1)).trans ((e134 (d4 x0 (op x1 (op x1 x2))) x1 x2) : (op (d5 (d4 x0 (op x1 (op x1 x2))) (op x1 (op x1 x2))) x1) = (d1 x1 x2 x1)))
  have e186 : ∀ (x0 x1 x2 : M), (d1 (op x0 x0) x1 (op x0 x0)) = x2 := fun x0 x1 x2 => (((e174 (d2 x2 x0) (op x0 x0) x1).symm : (d1 (op x0 x0) x1 (op x0 x0)) = (op (d2 x2 x0) (op x0 x0))).trans ((e20 x2 x0) : (op (d2 x2 x0) (op x0 x0)) = x2))
  intro ua ub
  exact (e186 ua ua ua).symm.trans (e186 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x0 x1)) x2) x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
