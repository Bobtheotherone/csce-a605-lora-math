import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op (op x1 x2) x0) x2) x0) x1) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op (op x1 x2) x0) x2) x0) x1) x1) (op x1 x1)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op (op x0 x1) x2) x1) x2) x0) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op (op (op x0 x1) x2) x1) x2) x0) x0) (op x0 x0)) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op (op x1 x2) x0) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op (op x1 x2) x0) x2) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x1) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op (op x0 x1) x2) x1) x2) = (d1 x2 x0 x1))
  have e14 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d1 x2 (op x1 x2) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e9 x1 x2 x0).symm) : (op (d1 x0 x1 x2) x2) = (op (op (op (op (op x1 x2) x0) x2) x0) x2)).trans ((e9 (op x1 x2) x0 x2) : (op (op (op (op (op x1 x2) x0) x2) x0) x2) = (d1 x2 (op x1 x2) x0)))
  have e28 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) (op x1 x1))) (e9 x1 x2 x0).symm) : (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1)) = (op (op (op (op (op (op (op x1 x2) x0) x2) x0) x1) x1) (op x1 x1))).trans ((e4 x1 x2 x0) : (op (op (op (op (op (op (op x1 x2) x0) x2) x0) x1) x1) (op x1 x1)) = x0))
  have e29 : ∀ (x1 x2 x3 : M), (op (op (d1 (op x3 (op x1 x1)) x1 x2) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (op (d1 h x1 x2) x1) x1), (e28 h x1 x2)⟩) (op (op (d1 (op x3 (op x1 x1)) x1 x2) x1) x1) x3 (e28 (op x3 (op x1 x1)) x1 x2)
  have e34 : ∀ (x0 x1 x2 : M), (op (op (d1 (op x0 (op x1 x1)) x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((e29 x1 x2 x0) : (op (op (d1 (op x0 (op x1 x1)) x1 x2) x1) x1) = x0)
  obtain ⟨d3, e36⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e37 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d3 x0 x1) := fun x0 x1 => ((e36 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d3 x0 x1))
  obtain ⟨d4, e70⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e71 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d4 x0 x1) := fun x0 x1 => ((e70 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d4 x0 x1))
  have e84 : ∀ (x0 : M), (d1 x0 (op x0 x0) x0) = (d3 x0 x0) := fun x0 => (((e14 x0 x0 x0).symm : (d1 x0 (op x0 x0) x0) = (op (d1 x0 x0 x0) x0)).trans ((e37 x0 x0) : (op (d1 x0 x0 x0) x0) = (d3 x0 x0)))
  have e120 : ∀ (x1 x2 x3 : M), (op (op (op (d1 x3 x1 x2) x1) x1) (op x1 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op (d1 h x1 x2) x1) x1)) (fun (h : M) => ⟨(op h (op x1 x1)), (e34 h x1 x2)⟩) (op (op (op (d1 x3 x1 x2) x1) x1) (op x1 x1)) x3 (e34 (op (op (d1 x3 x1 x2) x1) x1) x1 x2)
  have e121 : ∀ (x0 x1 x2 : M), (d4 (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((e71 (op (d1 x0 x1 x2) x1) x1).symm : (d4 (op (d1 x0 x1 x2) x1) x1) = (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1))).trans ((e120 x1 x2 x0) : (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1)) = x0))
  obtain ⟨d5, e138⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e139 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((e37 x0 x1).symm : (d3 x0 x1) = (op (d1 x0 x1 x0) x1)).trans ((e138 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d5 x0 x1)))
  have e140 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e138 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (d1 x0 x1 x0) x1) x1)).trans ((e121 x0 x1 x0) : (d4 (op (d1 x0 x1 x0) x1) x1) = x0))
  have e143 : ∀ (x1 x2 x3 : M), (d1 (d4 (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d4 (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e121 h x1 x2)⟩) (d1 (d4 (op x3 x1) x1) x1 x2) x3 (e121 (d4 (op x3 x1) x1) x1 x2)
  have e144 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e143 x1 x2 x0) : (d1 (d4 (op x0 x1) x1) x1 x2) = x0)
  have e146 : ∀ (x0 x1 : M), (d4 (d1 x0 (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x0)) (e14 x1 x0 x0).symm) : (d4 (d1 x0 (op x0 x0) x1) x0) = (d4 (op (d1 x1 x0 x0) x0) x0)).trans ((e121 x1 x0 x0) : (d4 (op (d1 x1 x0 x0) x0) x0) = x1))
  have e165 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((((e144 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d1 (d4 (op (d1 x0 x1 x0) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x1 x2)) (e37 x0 x1)) : (d1 (d4 (op (d1 x0 x1 x0) x1) x1) x1 x2) = (d1 (d4 (d3 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x1 x2)) (e139 x0 x1)) : (d1 (d4 (d3 x0 x1) x1) x1 x2) = (d1 (d4 (d5 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e140 x0 x1)) : (d1 (d4 (d5 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e202 : ∀ (x0 : M), (d1 x0 (op x0 x0) x0) = (d5 x0 x0) := fun x0 => (((e84 x0) : (d1 x0 (op x0 x0) x0) = (d3 x0 x0)).trans ((e139 x0 x0) : (d3 x0 x0) = (d5 x0 x0)))
  have e217 : ∀ (x0 x2 : M), (d1 x0 (op x0 x0) (d4 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 h x0)) (fun (h : M) => ⟨(d1 x0 (op x0 x0) h), (e146 x0 h)⟩) (d1 x0 (op x0 x0) (d4 x2 x0)) x2 (e146 x0 (d4 x2 x0))
  have e218 : ∀ (x0 x1 : M), (d5 x0 x0) = x1 := fun x0 x1 => ((((e202 x0).symm : (d5 x0 x0) = (d1 x0 (op x0 x0) x0)).trans ((e165 x0 (op x0 x0) (d4 x1 x0)) : (d1 x0 (op x0 x0) x0) = (d1 x0 (op x0 x0) (d4 x1 x0)))).trans ((e217 x0 x1) : (d1 x0 (op x0 x0) (d4 x1 x0)) = x1))
  intro ua ub
  exact (e218 ua ua).symm.trans (e218 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op (op x1 x2) x0) x2) x0) x1) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
