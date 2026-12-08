import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x1 x0) (op x0 x0)) x2)) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x1 x0) (op x0 x0)) x2)) (op x1 x3)) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op (op x0 x1) (op x1 x1)) x2)) (op x0 x3)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op (op x0 x1) (op x1 x1)) x2)) (op x0 x3)) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op x0 (op x4 x0)) (op (op x4 x0) (op x4 x0))) x2)) (op x0 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op (op x0 h) (op h h)) x2)) (op x0 x3)), (e2 x0 h x2 x3)⟩) (op (op x0 (op (op (op x0 (op x4 x0)) (op (op x4 x0) (op x4 x0))) x2)) (op x0 x3)) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op (op x1 x0) (op x0 x0)) x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op (op (op x1 x0) (op x0 x0)) x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op x0 (op (op (op x0 x1) (op x1 x1)) x1)) (op x0 x1)) = (d1 x1 x0) := fun x0 x1 => ((e4 x1 x0).symm : (op (op x0 (op (op (op x0 x1) (op x1 x1)) x1)) (op x0 x1)) = (d1 x1 x0))
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op (op x1 x0) (op x0 x0)) x0)) (op x1 x0)) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op x1 (op (op (op x1 x0) (op x0 x0)) x0)) (op x1 x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op x0 x1))) (op x1 (op x0 x1)))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op x0 x1))) (op x1 (op x0 x1))) = x0))
  have e9 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op x0 (op (op x4 (op x0 x3)) x0)) (op (op (op x4 (op x0 x3)) x0) (op (op x4 (op x0 x3)) x0))) x2)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x0 x3)) x0)) (fun (h : M) => ⟨(op x0 (op (op (op x0 h) (op h h)) x2)), (e2 x0 h x2 x3)⟩) (op x0 (op (op (op x0 (op (op x4 (op x0 x3)) x0)) (op (op (op x4 (op x0 x3)) x0) (op (op x4 (op x0 x3)) x0))) x2)) x4 (e2 x0 (op (op x4 (op x0 x3)) x0) x2 x3)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op (op x1 x0) (op x0 x0)) x0)) := ⟨fun x0 x1 => (op x1 (op (op (op x1 x0) (op x0 x0)) x0)), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (op (op (op x0 x1) (op x1 x1)) x1)) = (d2 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op x0 (op (op (op x0 x1) (op x1 x1)) x1)) = (d2 x1 x0))
  have e12 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e10 x0 x1)) : (op (op (d2 x0 x1) (op x1 x2)) x1) = (op (op (op x1 (op (op (op x1 x0) (op x0 x0)) x0)) (op x1 x2)) x1)).trans ((e2 x1 x0 x0 x2) : (op (op (op x1 (op (op (op x1 x0) (op x0 x0)) x0)) (op x1 x2)) x1) = x0))
  have e13 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 (op x1 x2)) x1) x1) = x0 := fun x0 x1 x2 => (((e10 (op (op x0 (op x1 x2)) x1) x1) : (d2 (op (op x0 (op x1 x2)) x1) x1) = (op x1 (op (op (op x1 (op (op x0 (op x1 x2)) x1)) (op (op (op x0 (op x1 x2)) x1) (op (op x0 (op x1 x2)) x1))) (op (op x0 (op x1 x2)) x1)))).trans ((e9 x1 (op (op x0 (op x1 x2)) x1) x2 x0) : (op x1 (op (op (op x1 (op (op x0 (op x1 x2)) x1)) (op (op (op x0 (op x1 x2)) x1) (op (op x0 (op x1 x2)) x1))) (op (op x0 (op x1 x2)) x1))) = x0))
  obtain ⟨d3, e34⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e35 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x1) = (d3 x0 x1) := fun x0 x1 => ((e34 x0 x1).symm : (op (op x0 (op x1 x0)) x1) = (d3 x0 x1))
  have e36 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e34 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 (op x1 x0)) x1) x1)).trans ((e13 x0 x1 x0) : (d2 (op (op x0 (op x1 x0)) x1) x1) = x0))
  have e54 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 (d3 x0 x1) x1) := fun x0 x1 => (((e7 (op x0 (op x1 x0)) x1).symm : (op x0 (op x1 x0)) = (d1 (op (op x0 (op x1 x0)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e35 x0 x1)) : (d1 (op (op x0 (op x1 x0)) x1) x1) = (d1 (d3 x0 x1) x1)))
  have e81 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) (d2 x2 x1)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) h) x1)) (e11 x1 x2).symm) : (op (op (d2 x0 x1) (d2 x2 x1)) x1) = (op (op (d2 x0 x1) (op x1 (op (op (op x1 x2) (op x2 x2)) x2))) x1)).trans ((e12 x0 x1 (op (op (op x1 x2) (op x2 x2)) x2)) : (op (op (d2 x0 x1) (op x1 (op (op (op x1 x2) (op x2 x2)) x2))) x1) = x0))
  have e154 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d2 x0 x1) h) x1)) (e36 x2 x1).symm) : (op (op (d2 x0 x1) x2) x1) = (op (op (d2 x0 x1) (d2 (d3 x2 x1) x1)) x1)).trans ((e81 x0 x1 (d3 x2 x1)) : (op (op (d2 x0 x1) (d2 (d3 x2 x1) x1)) x1) = x0))
  have e165 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 x1) x1) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d2 h x1) x2), (e154 h x1 x2)⟩) (op (d2 (op x3 x1) x1) x2) x3 (e154 (op x3 x1) x1 x2)
  have e166 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x1) x2) = x0 := fun x0 x1 x2 => ((e165 x1 x2 x0) : (op (d2 (op x0 x1) x1) x2) = x0)
  have e167 : ∀ (x1 x2 x3 : M), (d2 (op (op x3 x2) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x2) x1)) (fun (h : M) => ⟨(d2 h x1), (e154 h x1 x2)⟩) (d2 (op (op x3 x2) x1) x1) x3 (e154 (op (op x3 x2) x1) x1 x2)
  have e168 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x2) x2) = x0 := fun x0 x1 x2 => ((e167 x2 x1 x0) : (d2 (op (op x0 x1) x2) x2) = x0)
  have e182 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d2 (op x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e166 x0 x2 x1).symm) : (d1 x0 x1) = (d1 (op (d2 (op x0 x2) x2) x1) x1)).trans ((e7 (d2 (op x0 x2) x2) x1) : (d1 (op (d2 (op x0 x2) x2) x1) x1) = (d2 (op x0 x2) x2)))
  have e209 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e168 x0 x2 x0).symm) : (op x0 x1) = (op (d2 (op (op x0 x2) x0) x0) x1)).trans ((e166 (op x0 x2) x0 x1) : (op (d2 (op (op x0 x2) x0) x0) x1) = (op x0 x2)))
  have e210 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e209 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e6 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e211 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e209 x0 x2 x1).symm) : (d1 (op x0 x1) x2) = (d1 (op x0 x2) x2)).trans ((e7 x0 x2) : (d1 (op x0 x2) x2) = x0))
  have e214 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d3 x0 x2) x2) := fun x0 x1 x2 => (((e209 x0 (op x2 x0) x1).symm : (op x0 x1) = (op x0 (op x2 x0))).trans ((e54 x0 x2) : (op x0 (op x2 x0)) = (d1 (d3 x0 x2) x2)))
  have e286 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d2 (op (d3 x0 x2) x3) x3) := fun x0 x1 x2 x3 => (((e214 x0 x1 x2) : (op x0 x1) = (d1 (d3 x0 x2) x2)).trans ((e182 (d3 x0 x2) x2 x3) : (d1 (d3 x0 x2) x2) = (d2 (op (d3 x0 x2) x3) x3)))
  have e1223 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 (op (d3 x0 x1) x2) x2) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x3)) (e286 x0 x0 x1 x2).symm) : (d1 (d2 (op (d3 x0 x1) x2) x2) x3) = (d1 (op x0 x0) x3)).trans ((e211 x0 x0 x3) : (d1 (op x0 x0) x3) = x0))
  obtain ⟨d4, e9325⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d2 (op (d3 x0 x0) x0) x0) := ⟨fun x0 => (d2 (op (d3 x0 x0) x0) x0), fun x0 => rfl⟩
  have e9327 : ∀ (x0 x1 : M), (d1 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e9325 x0)) : (d1 (d4 x0) x1) = (d1 (d2 (op (d3 x0 x0) x0) x0) x1)).trans ((e1223 x0 x0 x0 x1) : (d1 (d2 (op (d3 x0 x0) x0) x0) x1) = x0))
  have e9396 : ∀ (x0 x1 : M), (op x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e9327 x0 x0).symm) : (op x0 x1) = (op (d1 (d4 x0) x0) x1)).trans ((e210 (d4 x0) x0 x1) : (op (d1 (d4 x0) x0) x1) = (d4 x0)))
  have e13145 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 (d4 x1)) := fun x0 x1 => (((((((((e5 x1 x0).symm : (d1 x0 x1) = (op (op x1 (op (op (op x1 x0) (op x0 x0)) x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (op (op x1 (op (op h (op x0 x0)) x0)) (op x1 x0))) (e9396 x1 x0)) : (op (op x1 (op (op (op x1 x0) (op x0 x0)) x0)) (op x1 x0)) = (op (op x1 (op (op (d4 x1) (op x0 x0)) x0)) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op (op x1 (op (op (d4 x1) h) x0)) (op x1 x0))) (e9396 x0 x0)) : (op (op x1 (op (op (d4 x1) (op x0 x0)) x0)) (op x1 x0)) = (op (op x1 (op (op (d4 x1) (d4 x0)) x0)) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op (op x1 (op h x0)) (op x1 x0))) (e9396 (d4 x1) (d4 x0))) : (op (op x1 (op (op (d4 x1) (d4 x0)) x0)) (op x1 x0)) = (op (op x1 (op (d4 (d4 x1)) x0)) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op (op x1 h) (op x1 x0))) (e9396 (d4 (d4 x1)) x0)) : (op (op x1 (op (d4 (d4 x1)) x0)) (op x1 x0)) = (op (op x1 (d4 (d4 (d4 x1)))) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op h (op x1 x0))) (e9396 x1 (d4 (d4 (d4 x1))))) : (op (op x1 (d4 (d4 (d4 x1)))) (op x1 x0)) = (op (d4 x1) (op x1 x0)))).trans ((congrArg (fun (h : M) => (op (d4 x1) h)) (e9396 x1 x0)) : (op (d4 x1) (op x1 x0)) = (op (d4 x1) (d4 x1)))).trans ((e9396 (d4 x1) (d4 x1)) : (op (d4 x1) (d4 x1)) = (d4 (d4 x1))))
  have e13146 : ∀ (x0 x1 : M), (d4 (d4 x0)) = x1 := fun x0 x1 => (((e13145 (d4 x1) x0).symm : (d4 (d4 x0)) = (d1 (d4 x1) x0)).trans ((e9327 x1 x0) : (d1 (d4 x1) x0) = x1))
  intro ua ub
  exact (e13146 ua ua).symm.trans (e13146 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x1 x0) (op x0 x0)) x2)) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
