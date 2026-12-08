import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x0 x2)) (op x0 x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x0 x2)) (op x0 x2)) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x1 x2)) (op x1 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x1 x2)) (op x1 x2)) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op x3 x0)) (op (op x3 x0) x2)) (op (op x3 x0) x2)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) (op h x2)) (op h x2)) x0), (e2 x0 h x2)⟩) (op (op (op (op x0 (op x3 x0)) (op (op x3 x0) x2)) (op (op x3 x0) x2)) x0) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) (op x0 x0)) (op x0 x0)) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x0 x0)) (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) (op x0 x0)) (op x0 x0)) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op x1 x0) (op x0 x0)) (op x0 x0)) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1))) x1)).trans ((e3 x1 (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1))) x1) = x0))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op x3 x0) x0)) (op (op (op x3 x0) x0) x2)) (op (op (op x3 x0) x0) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 h) (op h x2)) (op h x2)), (e2 x0 h x2)⟩) (op (op (op x0 (op (op x3 x0) x0)) (op (op (op x3 x0) x0) x2)) (op (op (op x3 x0) x0) x2)) x3 (e2 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) (op x0 x0)) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) (op x0 x0)) (op x0 x0)), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x1 x1)) (op x1 x1)) = (d2 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op (op (op x0 x1) (op x1 x1)) (op x1 x1)) = (d2 x1 x0))
  have e12 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e10 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op x1 x0) (op x0 x0)) (op x0 x0)) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op x1 x0) (op x0 x0)) (op x0 x0)) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e10 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op (op x0 x1) x1)))).trans ((e9 x1 (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) = x0))
  have e28 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e30 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 x2)) (op x1 x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((e13 (op (op (op x0 x1) (op x1 x2)) (op x1 x2)) x0).symm : (op (op (op x0 x1) (op x1 x2)) (op x1 x2)) = (d2 (op (op (op (op (op x0 x1) (op x1 x2)) (op x1 x2)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e2 x0 x1 x2)) : (d2 (op (op (op (op (op x0 x1) (op x1 x2)) (op x1 x2)) x0) x0) x0) = (d2 x1 x0)))
  have e32 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e6 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e13 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e41 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (op x1 x1)) = (d2 x1 (d1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x1 x1)) (op x1 x1))) (e6 x0 x1).symm) : (op (op x0 (op x1 x1)) (op x1 x1)) = (op (op (op (d1 x0 x1) x1) (op x1 x1)) (op x1 x1))).trans ((e11 (d1 x0 x1) x1) : (op (op (op (d1 x0 x1) x1) (op x1 x1)) (op x1 x1)) = (d2 x1 (d1 x0 x1))))
  have e62 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) (op x0 x2)) = (op x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 h (op x0 x2))) (e30 x1 x0 x2).symm) : (d2 (d2 x0 x1) (op x0 x2)) = (d2 (op (op (op x1 x0) (op x0 x2)) (op x0 x2)) (op x0 x2))).trans ((e32 (op (op x1 x0) (op x0 x2)) (op x0 x2)) : (d2 (op (op (op x1 x0) (op x0 x2)) (op x0 x2)) (op x0 x2)) = (d1 (op (op x1 x0) (op x0 x2)) (op x0 x2)))).trans ((e7 (op x1 x0) (op x0 x2)) : (d1 (op (op x1 x0) (op x0 x2)) (op x0 x2)) = (op x1 x0)))
  have e77 : ∀ (x0 x1 : M), (d2 x0 (d1 (d2 x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => ((((e41 (d2 x1 (op x0 x0)) x0).symm : (d2 x0 (d1 (d2 x1 (op x0 x0)) x0)) = (op (op (d2 x1 (op x0 x0)) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e28 x1 (op x0 x0))) : (op (op (d2 x1 (op x0 x0)) (op x0 x0)) (op x0 x0)) = (op (d1 x1 (op x0 x0)) (op x0 x0)))).trans ((e6 x1 (op x0 x0)) : (op (d1 x1 (op x0 x0)) (op x0 x0)) = x1))
  have e83 : ∀ (x0 x2 : M), (d1 (d2 (d2 x0 x2) (op x0 x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (d2 h (op x0 x0)) x0), (e77 x0 h)⟩) (d1 (d2 (d2 x0 x2) (op x0 x0)) x0) x2 (e77 x0 (d2 x0 x2))
  obtain ⟨d3, e84⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (d2 x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (d1 (d2 x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e87 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e84 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (d2 (d2 x0 x1) (op x0 x0)) x0)).trans ((e83 x0 x1) : (d1 (d2 (d2 x0 x1) (op x0 x0)) x0) = x1))
  have e91 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x1)) = (d2 x0 (op x1 x2)) := fun x0 x1 x2 => ((((e6 (d2 x0 (op x1 x1)) x1).symm : (d2 x0 (op x1 x1)) = (op (d1 (d2 x0 (op x1 x1)) x1) x1)).trans ((e62 x1 (d1 (d2 x0 (op x1 x1)) x1) x2).symm : (op (d1 (d2 x0 (op x1 x1)) x1) x1) = (d2 (d2 x1 (d1 (d2 x0 (op x1 x1)) x1)) (op x1 x2)))).trans ((congrArg (fun (h : M) => (d2 h (op x1 x2))) (e77 x1 x0)) : (d2 (d2 x1 (d1 (d2 x0 (op x1 x1)) x1)) (op x1 x2)) = (d2 x0 (op x1 x2))))
  have e100 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e32 x0 x1).symm) : (d3 (d1 x0 x1) (op x0 x1)) = (d3 (d2 (op x0 x1) x1) (op x0 x1))).trans ((e87 (op x0 x1) x1) : (d3 (d2 (op x0 x1) x1) (op x0 x1)) = x1))
  have e108 : ∀ (x0 x1 : M), (d3 x0 (op (op x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op (op x0 x1) x1))) (e7 x0 x1).symm) : (d3 x0 (op (op x0 x1) x1)) = (d3 (d1 (op x0 x1) x1) (op (op x0 x1) x1))).trans ((e100 (op x0 x1) x1) : (d3 (d1 (op x0 x1) x1) (op (op x0 x1) x1)) = x1))
  have e111 : ∀ (x0 x2 : M), (op (op x0 (d3 x0 x2)) (d3 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 x0 h)) (fun (h : M) => ⟨(op (op x0 h) h), (e108 x0 h)⟩) (op (op x0 (d3 x0 x2)) (d3 x0 x2)) x2 (e108 x0 (d3 x0 x2))
  have e112 : ∀ (x0 x1 : M), (op (op x0 (d3 x0 x1)) (d3 x0 x1)) = x1 := fun x0 x1 => ((e111 x0 x1) : (op (op x0 (d3 x0 x1)) (d3 x0 x1)) = x1)
  have e129 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e87 x0 (op x0 x0)).symm : (op x0 x0) = (d3 (d2 x0 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e91 x0 x0 x1)) : (d3 (d2 x0 (op x0 x0)) x0) = (d3 (d2 x0 (op x0 x1)) x0))).trans ((e87 x0 (op x0 x1)) : (d3 (d2 x0 (op x0 x1)) x0) = (op x0 x1)))
  have e132 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e129 x0 x1)) : (d1 (op x0 x0) x1) = (d1 (op x0 x1) x1)).trans ((e7 x0 x1) : (d1 (op x0 x1) x1) = x0))
  have e155 : ∀ (x1 x2 : M), (op (d1 x2 x1) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h h), (e132 h x1)⟩) (op (d1 x2 x1) (d1 x2 x1)) x2 (e132 (d1 x2 x1) x1)
  have e156 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d1 x0 x1)) = x0 := fun x0 x1 => ((e155 x1 x0) : (op (d1 x0 x1) (d1 x0 x1)) = x0)
  have e168 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e129 (d1 x0 x1) x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) (d1 x0 x1))).trans ((e156 x0 x1) : (op (d1 x0 x1) (d1 x0 x1)) = x0))
  have e187 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((e129 x0 (d3 (d1 x0 x0) x1)) : (op x0 x0) = (op x0 (d3 (d1 x0 x0) x1))).trans ((congrArg (fun (h : M) => (op h (d3 (d1 x0 x0) x1))) (e168 x0 x0 (d3 (d1 x0 x0) x1)).symm) : (op x0 (d3 (d1 x0 x0) x1)) = (op (op (d1 x0 x0) (d3 (d1 x0 x0) x1)) (d3 (d1 x0 x0) x1)))).trans ((e112 (d1 x0 x0) x1) : (op (op (d1 x0 x0) (d3 (d1 x0 x0) x1)) (d3 (d1 x0 x0) x1)) = x1))
  intro ua ub
  exact (e187 ua ua).symm.trans (e187 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x0 x2)) (op x0 x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
