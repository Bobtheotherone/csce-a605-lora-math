import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x0 x2) x1)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x0 x2) x1)) x0)) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op (op x1 x2) x0)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op (op x1 x2) x0)) x1)) x0) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op (op x0 x1) x2)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op (op x0 x1) x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 (op (op x0 x1) x2)) x0) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x2 x0)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e9 x1 x2 x0).symm) : (op (op (op x0 (d1 x1 x2 x0)) x0) x0) = (op (op (op x0 (op (op x1 (op (op x1 x2) x0)) x1)) x0) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op (op x1 (op (op x1 x2) x0)) x1)) x0) x0) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op (op x0 (d1 (op x3 x0) x2 x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x2 x0)) x0), (e16 x0 h x2)⟩) (op (op x0 (d1 (op x3 x0) x2 x0)) x0) x3 (e16 x0 (op x3 x0) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x0 x1)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x0 x1)) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x0 x1)) x1) x1)).trans ((e16 x1 x0 x0) : (op (op (op x1 (d1 x0 x0 x1)) x1) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) (op x0 x1) x1)) x1)).trans ((e17 x1 (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) (op x0 x1) x1)) x1) = x0))
  have e23 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x3 x0) x0) x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x2 x0)), (e16 x0 h x2)⟩) (op x0 (d1 (op (op x3 x0) x0) x2 x0)) x3 (e16 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x0 x1)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1 x0)) = (d3 x1 x0) := fun x0 x1 => ((e24 x1 x0).symm : (op x0 (d1 x1 x1 x0)) = (d3 x1 x0))
  have e26 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e24 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op x1 (d1 x0 x0 x1)) x1) x1)).trans ((e16 x1 x0 x0) : (op (op (op x1 (d1 x0 x0 x1)) x1) x1) = x0))
  have e28 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op (op x1 x0) x0) x2 x0)) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (op x0 (d1 (op (op x1 x0) x0) x2 x0)) = x1)
  have e29 : ∀ (x0 x2 x3 : M), (d1 (op (op (op x0 x3) x0) x0) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d1 h x2 x0), (e16 x0 h x2)⟩) (d1 (op (op (op x0 x3) x0) x0) x2 x0) x3 (e16 x0 (op (op (op x0 x3) x0) x0) x2)
  have e30 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x0) x0) x2 x0) = x1 := fun x0 x1 x2 => ((e29 x0 x2 x1) : (d1 (op (op (op x0 x1) x0) x0) x2 x0) = x1)
  have e73 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op (op x0 x1) x1) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op (op x0 x1) x1) x2 x1))) (e28 x1 x0 x2).symm) : (d2 x0 (d1 (op (op x0 x1) x1) x2 x1)) = (d2 (op x1 (d1 (op (op x0 x1) x1) x2 x1)) (d1 (op (op x0 x1) x1) x2 x1))).trans ((e21 x1 (d1 (op (op x0 x1) x1) x2 x1)) : (d2 (op x1 (d1 (op (op x0 x1) x1) x2 x1)) (d1 (op (op x0 x1) x1) x2 x1)) = x1))
  have e86 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((((e30 x1 (d1 x0 x0 x1) x2).symm : (d1 x0 x0 x1) = (d1 (op (op (op x1 (d1 x0 x0 x1)) x1) x1) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (op (op h x1) x1) x2 x1)) (e25 x1 x0)) : (d1 (op (op (op x1 (d1 x0 x0 x1)) x1) x1) x2 x1) = (d1 (op (op (d3 x0 x1) x1) x1) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e26 x0 x1)) : (d1 (op (op (d3 x0 x1) x1) x1) x2 x1) = (d1 x0 x2 x1)))
  have e125 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 (d2 x0 x3)) (d2 x0 x3)) x2 (d2 x0 x3)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op (op x0 h) h) x2 h), (e73 x0 h x2)⟩) (d1 (op (op x0 (d2 x0 x3)) (d2 x0 x3)) x2 (d2 x0 x3)) x3 (e73 x0 (d2 x0 x3) x2)
  obtain ⟨d4, e126⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op (op x1 x0) x0) x0 x0) := ⟨fun x0 x1 => (d1 (op (op x1 x0) x0) x0 x0), fun x0 x1 => rfl⟩
  have e128 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e126 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op (op x0 x1) x1) x1 x1))).trans ((e73 x0 x1 x1) : (d2 x0 (d1 (op (op x0 x1) x1) x1 x1)) = x1))
  have e129 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e126 (d2 x0 x1) x0) : (d4 (d2 x0 x1) x0) = (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e125 x0 (d2 x0 x1) x1) : (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e134 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e128 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (d2 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e20 x1 (d4 x0 x1)) : (op (d2 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e137 : ∀ (x0 x1 : M), (d4 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x0 x1))) (e21 x0 x1).symm) : (d4 x0 (op x0 x1)) = (d4 (d2 (op x0 x1) x1) (op x0 x1))).trans ((e129 (op x0 x1) x1) : (d4 (d2 (op x0 x1) x1) (op x0 x1)) = x1))
  have e141 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x2 x1) = (d4 x1 x0) := fun x0 x1 x2 => (((e129 x0 (d1 (op (op x0 x1) x1) x2 x1)).symm : (d1 (op (op x0 x1) x1) x2 x1) = (d4 (d2 x0 (d1 (op (op x0 x1) x1) x2 x1)) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e73 x0 x1 x2)) : (d4 (d2 x0 (d1 (op (op x0 x1) x1) x2 x1)) x0) = (d4 x1 x0)))
  have e150 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = (d1 x0 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (e134 x0 x1).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (op x0 (d4 x0 x1)) x2)) x0)).trans ((e9 x0 (d4 x0 x1) x2) : (op (op x0 (op (op x0 (d4 x0 x1)) x2)) x0) = (d1 x0 (d4 x0 x1) x2))).trans ((e86 x0 x2 (d4 x0 x1)).symm : (d1 x0 (d4 x0 x1) x2) = (d1 x0 x0 x2)))
  have e197 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (op (op x0 x2) x0) := fun x0 x1 x2 => (((e150 x0 (d2 x2 x1) x1).symm : (d1 x0 x0 x1) = (op (op x0 (op (d2 x2 x1) x1)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e20 x2 x1)) : (op (op x0 (op (d2 x2 x1) x1)) x0) = (op (op x0 x2) x0)))
  have e237 : ∀ (x0 x1 x2 x3 : M), (d1 (op (d1 x0 x0 x1) x0) x2 x0) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (d1 (op h x0) x2 x0)) (e197 x0 x1 x3)) : (d1 (op (d1 x0 x0 x1) x0) x2 x0) = (d1 (op (op (op x0 x3) x0) x0) x2 x0)).trans ((e141 (op x0 x3) x0 x2) : (d1 (op (op (op x0 x3) x0) x0) x2 x0) = (d4 x0 (op x0 x3)))).trans ((e137 x0 x3) : (d4 x0 (op x0 x3)) = x3))
  intro ua ub
  exact (e237 ua ua ua ua).symm.trans (e237 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x0 x2) x1)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
