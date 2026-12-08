import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x0 x1)) (op x1 x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x0 x1)) (op x1 x2)) x0)) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x1 (op x1 x0)) (op x0 x2)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op (op x1 (op x1 x0)) (op x0 x2)) x1)) x0) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 (op x0 x1)) (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 (op x0 x1)) (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op x1 x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op (op x0 (op x0 x1)) (op x1 x2)) x0) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x0 x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e9 x1 x0 x2).symm) : (op (op (op x0 (d1 x1 x0 x2)) x0) x0) = (op (op (op x0 (op (op (op x1 (op x1 x0)) (op x0 x2)) x1)) x0) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op (op (op x1 (op x1 x0)) (op x0 x2)) x1)) x0) x0) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op (op x0 (d1 (op x3 x0) x0 x2)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (d1 h x0 x2)) x0), (e16 x0 h x2)⟩) (op (op x0 (d1 (op x3 x0) x0 x2)) x0) x3 (e16 x0 (op x3 x0) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (d1 x0 x1 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x1 x0)) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (d1 x0 x1 x0)) x1) x1)).trans ((e16 x1 x0 x0) : (op (op (op x1 (d1 x0 x1 x0)) x1) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (d1 (op x0 x1) x1 (op x0 x1))) x1)).trans ((e17 x1 (op x0 x1) x0) : (op (op x1 (d1 (op x0 x1) x1 (op x0 x1))) x1) = x0))
  have e23 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x3 x0) x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e16 x0 h x2)⟩) (op x0 (d1 (op (op x3 x0) x0) x0 x2)) x3 (e16 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e24 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op x1 (d1 x0 x1 x0)) x1) x1)).trans ((e16 x1 x0 x0) : (op (op (op x1 (d1 x0 x1 x0)) x1) x1) = x0))
  have e27 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e24 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op x1 (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1)))).trans ((e23 x1 (op (op x0 x1) x1) x0) : (op x1 (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1))) = x0))
  have e28 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op (op x1 x0) x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (op x0 (d1 (op (op x1 x0) x0) x0 x2)) = x1)
  have e38 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (op x1 x2)) = (d2 (d1 x0 x1 x2) x0) := fun x0 x1 x2 => (((e21 (op (op x0 (op x0 x1)) (op x1 x2)) x0).symm : (op (op x0 (op x0 x1)) (op x1 x2)) = (d2 (op (op (op x0 (op x0 x1)) (op x1 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1 x2)) : (d2 (op (op (op x0 (op x0 x1)) (op x1 x2)) x0) x0) = (d2 (d1 x0 x1 x2) x0)))
  have e45 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e21 (op (d3 x0 x1) x1) x1).symm : (op (d3 x0 x1) x1) = (d2 (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e26 x0 x1)) : (d2 (op (op (d3 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e49 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d3 x1 x0) := fun x0 x1 x2 => (((e27 (op x0 (d1 x1 x0 x2)) x0).symm : (op x0 (d1 x1 x0 x2)) = (d3 (op (op (op x0 (d1 x1 x0 x2)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e16 x0 x1 x2)) : (d3 (op (op (op x0 (d1 x1 x0 x2)) x0) x0) x0) = (d3 x1 x0)))
  have e77 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op (op x0 x1) x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op (op x0 x1) x1) x1 x2))) (e28 x1 x0 x2).symm) : (d2 x0 (d1 (op (op x0 x1) x1) x1 x2)) = (d2 (op x1 (d1 (op (op x0 x1) x1) x1 x2)) (d1 (op (op x0 x1) x1) x1 x2))).trans ((e21 x1 (d1 (op (op x0 x1) x1) x1 x2)) : (d2 (op x1 (d1 (op (op x0 x1) x1) x1 x2)) (d1 (op (op x0 x1) x1) x1 x2)) = x1))
  have e115 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (d1 x0 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1 x2))) (e49 x1 x0 x2).symm) : (d2 (d3 x0 x1) (d1 x0 x1 x2)) = (d2 (op x1 (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e21 x1 (d1 x0 x1 x2)) : (d2 (op x1 (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x1))
  have e130 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 (d2 x0 x3)) (d2 x0 x3)) (d2 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op (op x0 h) h) h x2), (e77 x0 h x2)⟩) (d1 (op (op x0 (d2 x0 x3)) (d2 x0 x3)) (d2 x0 x3) x2) x3 (e77 x0 (d2 x0 x3) x2)
  obtain ⟨d4, e131⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op (op x1 x0) x0) x0 x0) := ⟨fun x0 x1 => (d1 (op (op x1 x0) x0) x0 x0), fun x0 x1 => rfl⟩
  have e132 : ∀ (x0 x1 : M), (d1 (op (op x0 x1) x1) x1 x1) = (d4 x1 x0) := fun x0 x1 => ((e131 x1 x0).symm : (d1 (op (op x0 x1) x1) x1 x1) = (d4 x1 x0))
  have e133 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e131 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op (op x0 x1) x1) x1 x1))).trans ((e77 x0 x1 x1) : (d2 x0 (d1 (op (op x0 x1) x1) x1 x1)) = x1))
  have e134 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e131 (d2 x0 x1) x0) : (d4 (d2 x0 x1) x0) = (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e130 x0 (d2 x0 x1) x1) : (d1 (op (op x0 (d2 x0 x1)) (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e140 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e133 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (d2 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e20 x1 (d4 x0 x1)) : (op (d2 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e145 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 x1 (d3 x0 x1)) := fun x0 x1 x2 => (((e134 (d3 x0 x1) (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d4 (d2 (d3 x0 x1) (d1 x0 x1 x2)) (d3 x0 x1))).trans ((congrArg (fun (h : M) => (d4 h (d3 x0 x1))) (e115 x0 x1 x2)) : (d4 (d2 (d3 x0 x1) (d1 x0 x1 x2)) (d3 x0 x1)) = (d4 x1 (d3 x0 x1))))
  have e151 : ∀ (x0 x1 : M), (d4 x0 (d3 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => ((((e132 (d3 x1 x0) x0).symm : (d4 x0 (d3 x1 x0)) = (d1 (op (op (d3 x1 x0) x0) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op h x0) x0 x0)) (e45 x1 x0)) : (d1 (op (op (d3 x1 x0) x0) x0) x0 x0) = (d1 (op (d2 x1 x0) x0) x0 x0))).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e20 x1 x0)) : (d1 (op (d2 x1 x0) x0) x0 x0) = (d1 x1 x0 x0)))
  have e171 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e151 x1 x0).symm : (d1 x0 x1 x1) = (d4 x1 (d3 x0 x1))).trans ((e145 x0 x1 x2).symm : (d4 x1 (d3 x0 x1)) = (d1 x0 x1 x2)))
  have e929 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x1) x0) = (op (op x0 (op x0 x1)) x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 h x0)) (e171 x0 x1 (d4 x1 x2))) : (d2 (d1 x0 x1 x1) x0) = (d2 (d1 x0 x1 (d4 x1 x2)) x0)).trans ((e38 x0 x1 (d4 x1 x2)).symm : (d2 (d1 x0 x1 (d4 x1 x2)) x0) = (op (op x0 (op x0 x1)) (op x1 (d4 x1 x2))))).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e140 x1 x2)) : (op (op x0 (op x0 x1)) (op x1 (d4 x1 x2))) = (op (op x0 (op x0 x1)) x2)))
  have e956 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x1) x0) = x2 := fun x0 x1 x2 => (((e929 x0 x1 (d4 (op x0 (op x0 x1)) x2)) : (d2 (d1 x0 x1 x1) x0) = (op (op x0 (op x0 x1)) (d4 (op x0 (op x0 x1)) x2))).trans ((e140 (op x0 (op x0 x1)) x2) : (op (op x0 (op x0 x1)) (d4 (op x0 (op x0 x1)) x2)) = x2))
  intro ua ub
  exact (e956 ua ua ua).symm.trans (e956 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op (op x0 (op x0 x1)) (op x1 x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
