import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 x1)) (op (op x0 (op (op x2 x3) x3)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 x1)) (op (op x0 (op (op x2 x3) x3)) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x0 x0)) (op (op x1 (op (op x2 x3) x3)) x1)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op x0 x0)) (op (op x1 (op (op x2 x3) x3)) x1)) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op (op x1 x2) x2)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op (op x1 x2) x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 (op (op x1 x2) x2)) x0) = (d1 x0 x1 x2))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x0 x0)) (d1 x1 x2 x3)) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x0)) h) x0)) (e9 x1 x2 x3).symm) : (op (op (op x0 (op x0 x0)) (d1 x1 x2 x3)) x0) = (op (op (op x0 (op x0 x0)) (op (op x1 (op (op x2 x3) x3)) x1)) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 (op x0 x0)) (op (op x1 (op (op x2 x3) x3)) x1)) x0) = x1))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x0 x0)) (d1 (op x4 x0) x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x0)) (d1 h x2 x3)), (e17 x0 h x2 x3)⟩) (op (op x0 (op x0 x0)) (d1 (op x4 x0) x2 x3)) x4 (e17 x0 (op x4 x0) x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x1)) (d1 x0 x0 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 x1)) (d1 x0 x0 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) (d1 x1 x1 x1)) = (d2 x1 x0) := fun x0 x1 => ((e19 x1 x0).symm : (op (op x0 (op x0 x0)) (d1 x1 x1 x1)) = (d2 x1 x0))
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (op x1 x1)) (d1 x0 x0 x0)) x1)).trans ((e17 x1 x0 x0 x0) : (op (op (op x1 (op x1 x1)) (d1 x0 x0 x0)) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x1 x1)) (d1 (op x0 x1) (op x0 x1) (op x0 x1)))).trans ((e18 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op x1 x1)) (d1 (op x0 x1) (op x0 x1) (op x0 x1))) = x0))
  have e24 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op (op x0 (op x0 x0)) x4) x0) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x0)) h) x0)) (fun (h : M) => ⟨(d1 h x2 x3), (e17 x0 h x2 x3)⟩) (d1 (op (op (op x0 (op x0 x0)) x4) x0) x2 x3) x4 (e17 x0 (op (op (op x0 (op x0 x0)) x4) x0) x2 x3)
  have e25 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 (op x0 x0)) x1) x0) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e24 x0 x2 x3 x1) : (d1 (op (op (op x0 (op x0 x0)) x1) x0) x2 x3) = x1)
  have e31 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 x2) x2) = (op (op x0 (op x1 x2)) x0) := fun x0 x1 x2 => (((e9 x0 (d2 x1 x2) x2).symm : (d1 x0 (d2 x1 x2) x2) = (op (op x0 (op (op (d2 x1 x2) x2) x2)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (e21 x1 x2)) : (op (op x0 (op (op (d2 x1 x2) x2) x2)) x0) = (op (op x0 (op x1 x2)) x0)))
  have e46 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e25 x0 (d1 x0 x0 x0) x1 x2).symm : (d1 x0 x0 x0) = (d1 (op (op (op x0 (op x0 x0)) (d1 x0 x0 x0)) x0) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x0) x1 x2)) (e20 x0 x0)) : (d1 (op (op (op x0 (op x0 x0)) (d1 x0 x0 x0)) x0) x1 x2) = (d1 (op (d2 x0 x0) x0) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e21 x0 x0)) : (d1 (op (d2 x0 x0) x0) x1 x2) = (d1 x0 x1 x2)))
  have e85 : ∀ (x0 x1 x2 : M), (d1 (op (d1 x0 x0 x0) x0) x1 x2) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 (op h x0) x1 x2)) (e46 x0 (d2 x0 x0) x0)) : (d1 (op (d1 x0 x0 x0) x0) x1 x2) = (d1 (op (d1 x0 (d2 x0 x0) x0) x0) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x0) x1 x2)) (e31 x0 x0 x0)) : (d1 (op (d1 x0 (d2 x0 x0) x0) x0) x1 x2) = (d1 (op (op (op x0 (op x0 x0)) x0) x0) x1 x2))).trans ((e25 x0 x0 x1 x2) : (d1 (op (op (op x0 (op x0 x0)) x0) x0) x1 x2) = x0))
  have e98 : ∀ (x1 x2 x3 : M), (op (d1 (d1 x3 x1 x2) (d1 x3 x1 x2) (d1 x3 x1 x2)) (d1 x3 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x1 x2)) (fun (h : M) => ⟨(op (d1 h h h) h), (e85 h x1 x2)⟩) (op (d1 (d1 x3 x1 x2) (d1 x3 x1 x2) (d1 x3 x1 x2)) (d1 x3 x1 x2)) x3 (e85 (d1 x3 x1 x2) x1 x2)
  obtain ⟨d3, e99⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (d1 x0 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0 x0) x0), fun x0 => rfl⟩
  have e100 : ∀ (x0 : M), (op (d1 x0 x0 x0) x0) = (d3 x0) := fun x0 => ((e99 x0).symm : (op (d1 x0 x0 x0) x0) = (d3 x0))
  have e101 : ∀ (x0 x1 x2 : M), (d1 (d3 x0) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e99 x0)) : (d1 (d3 x0) x1 x2) = (d1 (op (d1 x0 x0 x0) x0) x1 x2)).trans ((e85 x0 x1 x2) : (d1 (op (d1 x0 x0 x0) x0) x1 x2) = x0))
  have e102 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2)) = x0 := fun x0 x1 x2 => (((e99 (d1 x0 x1 x2)) : (d3 (d1 x0 x1 x2)) = (op (d1 (d1 x0 x1 x2) (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e98 x1 x2 x0) : (op (d1 (d1 x0 x1 x2) (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x0))
  have e113 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 x0)) x1) x0) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x0)) h) x0)) (e101 x1 x0 x0).symm) : (op (op (op x0 (op x0 x0)) x1) x0) = (op (op (op x0 (op x0 x0)) (d1 (d3 x1) x0 x0)) x0)).trans ((e17 x0 (d3 x1) x0 x0) : (op (op (op x0 (op x0 x0)) (d1 (d3 x1) x0 x0)) x0) = (d3 x1)))
  have e119 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 (op x1 x2)) x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h)) (e31 x0 x1 x2).symm) : (d3 (op (op x0 (op x1 x2)) x0)) = (d3 (d1 x0 (d2 x1 x2) x2))).trans ((e102 x0 (d2 x1 x2) x2) : (d3 (d1 x0 (d2 x1 x2) x2)) = x0))
  have e130 : ∀ (x0 : M), (op x0 (d3 x0)) = (d3 (d3 x0)) := fun x0 => (((congrArg (fun (h : M) => (op h (d3 x0))) (e101 x0 (d3 x0) (d3 x0)).symm) : (op x0 (d3 x0)) = (op (d1 (d3 x0) (d3 x0) (d3 x0)) (d3 x0))).trans ((e100 (d3 x0)) : (op (d1 (d3 x0) (d3 x0) (d3 x0)) (d3 x0)) = (d3 (d3 x0))))
  have e155 : ∀ (x1 x2 x3 : M), (op (op (d3 x3) (op x1 x2)) (d3 x3)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(op (op h (op x1 x2)) h), (e119 h x1 x2)⟩) (op (op (d3 x3) (op x1 x2)) (d3 x3)) x3 (e119 (d3 x3) x1 x2)
  obtain ⟨d4, e156⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op x0 (op x0 x0)) x0) := ⟨fun x0 => (op (op x0 (op x0 x0)) x0), fun x0 => rfl⟩
  have e158 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e156 x0)) : (d3 (d4 x0)) = (d3 (op (op x0 (op x0 x0)) x0))).trans ((e119 x0 x0 x0) : (d3 (op (op x0 (op x0 x0)) x0)) = x0))
  have e159 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e156 (d3 x0)) : (d4 (d3 x0)) = (op (op (d3 x0) (op (d3 x0) (d3 x0))) (d3 x0))).trans ((e155 (d3 x0) (d3 x0) x0) : (op (op (d3 x0) (op (d3 x0) (d3 x0))) (d3 x0)) = x0))
  have e163 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op (op x0 h) x0))) (e17 x0 x1 x0 x0).symm) : (d3 (op (op x0 x1) x0)) = (d3 (op (op x0 (op (op (op x0 (op x0 x0)) (d1 x1 x0 x0)) x0)) x0))).trans ((e119 x0 (op (op x0 (op x0 x0)) (d1 x1 x0 x0)) x0) : (d3 (op (op x0 (op (op (op x0 (op x0 x0)) (d1 x1 x0 x0)) x0)) x0)) = x0))
  have e191 : ∀ (x0 : M), (d3 (op (d3 (d3 x0)) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 (op h x0))) (e130 x0).symm) : (d3 (op (d3 (d3 x0)) x0)) = (d3 (op (op x0 (d3 x0)) x0))).trans ((e163 x0 (d3 x0)) : (d3 (op (op x0 (d3 x0)) x0)) = x0))
  have e193 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d4 x0) := fun x0 x1 => (((e159 (op (op x0 x1) x0)).symm : (op (op x0 x1) x0) = (d4 (d3 (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (d4 h)) (e163 x0 x1)) : (d4 (d3 (op (op x0 x1) x0))) = (d4 x0)))
  have e205 : ∀ (x0 : M), (op (d3 (d3 x0)) x0) = (d4 x0) := fun x0 => (((e159 (op (d3 (d3 x0)) x0)).symm : (op (d3 (d3 x0)) x0) = (d4 (d3 (op (d3 (d3 x0)) x0)))).trans ((congrArg (fun (h : M) => (d4 h)) (e191 x0)) : (d4 (d3 (op (d3 (d3 x0)) x0))) = (d4 x0)))
  have e211 : ∀ (x0 x1 : M), (op x0 x1) = (d2 (d4 x0) x0) := fun x0 x1 => (((e22 (op x0 x1) x0).symm : (op x0 x1) = (d2 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e193 x0 x1)) : (d2 (op (op x0 x1) x0) x0) = (d2 (d4 x0) x0)))
  have e214 : ∀ (x0 : M), (d2 (d4 x0) x0) = (d3 (d3 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e205 x0).symm) : (d2 (d4 x0) x0) = (d2 (op (d3 (d3 x0)) x0) x0)).trans ((e22 (d3 (d3 x0)) x0) : (d2 (op (d3 (d3 x0)) x0) x0) = (d3 (d3 x0))))
  have e218 : ∀ (x0 x1 : M), (op x0 x1) = (d3 (d3 x0)) := fun x0 x1 => (((e211 x0 x1) : (op x0 x1) = (d2 (d4 x0) x0)).trans ((e214 x0) : (d2 (d4 x0) x0) = (d3 (d3 x0))))
  have e219 : ∀ (x0 x1 : M), (d3 (d3 (d2 x0 x1))) = x0 := fun x0 x1 => (((e218 (d2 x0 x1) x1).symm : (d3 (d3 (d2 x0 x1))) = (op (d2 x0 x1) x1)).trans ((e21 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e224 : ∀ (x0 x1 : M), (d3 (d2 x0 x1)) = (d4 x0) := fun x0 x1 => (((e159 (d3 (d2 x0 x1))).symm : (d3 (d2 x0 x1)) = (d4 (d3 (d3 (d2 x0 x1))))).trans ((congrArg (fun (h : M) => (d4 h)) (e219 x0 x1)) : (d4 (d3 (d3 (d2 x0 x1)))) = (d4 x0)))
  have e236 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = (d4 (d4 x0)) := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e214 x0).symm) : (d3 (d3 (d3 x0))) = (d3 (d2 (d4 x0) x0))).trans ((e224 (d4 x0) x0) : (d3 (d2 (d4 x0) x0)) = (d4 (d4 x0))))
  have e240 : ∀ (x0 x1 : M), (d3 x0) = (d3 x1) := fun x0 x1 => (((((((((congrArg (fun (h : M) => (d3 h)) (e158 x0).symm) : (d3 x0) = (d3 (d3 (d4 x0)))).trans ((e218 (d4 x0) x0).symm : (d3 (d3 (d4 x0))) = (op (d4 x0) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e158 (d4 x0)).symm) : (op (d4 x0) x0) = (op (d3 (d4 (d4 x0))) x0))).trans ((congrArg (fun (h : M) => (op (d3 h) x0)) (e236 x0).symm) : (op (d3 (d4 (d4 x0))) x0) = (op (d3 (d3 (d3 (d3 x0)))) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e218 (d3 (d3 x0)) x1).symm) : (op (d3 (d3 (d3 (d3 x0)))) x0) = (op (op (d3 (d3 x0)) x1) x0))).trans ((congrArg (fun (h : M) => (op (op h x1) x0)) (e218 x0 (d3 (d3 x0))).symm) : (op (op (d3 (d3 x0)) x1) x0) = (op (op (op x0 (d3 (d3 x0))) x1) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x1) x0)) (e218 x0 x0).symm) : (op (op (op x0 (d3 (d3 x0))) x1) x0) = (op (op (op x0 (op x0 x0)) x1) x0))).trans ((e113 x0 x1) : (op (op (op x0 (op x0 x0)) x1) x0) = (d3 x1)))
  have e241 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => (((e240 (d4 x1) x0).symm : (d3 x0) = (d3 (d4 x1))).trans ((e158 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e241 ua ua).symm.trans (e241 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 x1)) (op (op x0 (op (op x2 x3) x3)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
