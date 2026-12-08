import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x1)) (op x1 (op (op x0 x2) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x1)) (op x1 (op (op x0 x2) x1)))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x0)) (op x0 (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x0)) (op x0 (op (op x1 x2) x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x0 x0)) (op x0 (op (op (op x0 x3) x2) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x0 x0)) (op x0 (op (op h x2) x0))), (e2 x0 h x2)⟩) (op (op (op x0 x3) (op x0 x0)) (op x0 (op (op (op x0 x3) x2) x0))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x1)) (op x1 (op (op x0 x0) x1))) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) (op x1 (op (op x0 x0) x1))), fun x0 x1 => rfl⟩
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 x0)) (op x0 (op (op (op x0 x1) (op x0 x1)) x0)))).trans ((e3 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op x0 x0)) (op x0 (op (op (op x0 x1) (op x0 x1)) x0))) = x1))
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x0)) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x0)) (op x0 (op h x0))))) (e2 x1 x2 x0).symm) : (op x0 (op (op x1 (op x0 x0)) (op x0 (op x2 x0)))) = (op x0 (op (op x1 (op x0 x0)) (op x0 (op (op x1 (op (op x2 (op x1 x1)) (op x1 (op (op x2 x0) x1)))) x0))))).trans ((e2 x0 x1 (op (op x2 (op x1 x1)) (op x1 (op (op x2 x0) x1)))) : (op x0 (op (op x1 (op x0 x0)) (op x0 (op (op x1 (op (op x2 (op x1 x1)) (op x1 (op (op x2 x0) x1)))) x0)))) = x1))
  have e26 : ∀ (x0 x2 x3 : M), (op (op x0 (op x3 (op x0 (op x2 x0)))) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x0 (op x2 x0))))) (fun (h : M) => ⟨(op h (op x0 x0)), (e9 x0 h x2)⟩) (op (op x0 (op x3 (op x0 (op x2 x0)))) (op x0 x0)) x3 (e9 x0 (op x0 (op x3 (op x0 (op x2 x0)))) x2)
  have e27 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x0 (op x2 x0)))) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e26 x0 x2 x1) : (op (op x0 (op x1 (op x0 (op x2 x0)))) (op x0 x0)) = x1)
  have e34 : ∀ (x0 x2 x3 : M), (op x0 (op (op x3 (op x0 x0)) (op x0 (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op x0 (op h (op x0 (op x2 x0)))), (e27 x0 h x2)⟩) (op x0 (op (op x3 (op x0 x0)) (op x0 (op x2 x0)))) x3 (e27 x0 (op x3 (op x0 x0)) x2)
  obtain ⟨d2, e35⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op x0 (op x1 (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x0 (op x1 (op x0 x1)))), fun x0 x1 => rfl⟩
  have e37 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e35 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op x1 (op x0 (op x1 (op x0 x1)))) (op x1 x1))).trans ((e27 x1 x0 x0) : (op (op x1 (op x0 (op x1 (op x0 x1)))) (op x1 x1)) = x0))
  have e38 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e35 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op x1 (op (op x0 (op x1 x1)) (op x1 (op (op x0 (op x1 x1)) x1))))).trans ((e34 x1 (op x0 (op x1 x1)) x0) : (op x1 (op (op x0 (op x1 x1)) (op x1 (op (op x0 (op x1 x1)) x1)))) = x0))
  have e49 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x1 (d2 x1 x0)) := fun x0 x1 => (((e7 (d2 x1 x0) (op x0 x0)).symm : (op x0 x0) = (d1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (d2 x1 x0))) (e37 x1 x0)) : (d1 (op (d2 x1 x0) (op x0 x0)) (d2 x1 x0)) = (d1 x1 (d2 x1 x0))))
  have e52 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op x2 x0)))) = (d2 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op x2 x0))))) (e37 x1 x0).symm) : (op x0 (op x1 (op x0 (op x2 x0)))) = (op x0 (op (op (d2 x1 x0) (op x0 x0)) (op x0 (op x2 x0))))).trans ((e9 x0 (d2 x1 x0) x2) : (op x0 (op (op (d2 x1 x0) (op x0 x0)) (op x0 (op x2 x0)))) = (d2 x1 x0)))
  have e83 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (d1 x2 (d2 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e49 x1 x2).symm) : (op (d2 x0 x1) (d1 x2 (d2 x2 x1))) = (op (d2 x0 x1) (op x1 x1))).trans ((e37 x0 x1) : (op (d2 x0 x1) (op x1 x1)) = x0))
  have e85 : ∀ (x0 x1 x2 : M), (d2 (op x0 (d1 x1 (d2 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 h) x2)) (e49 x2 x1).symm) : (d2 (op x0 (d1 x1 (d2 x1 x2))) x2) = (d2 (op x0 (op x2 x2)) x2)).trans ((e38 x0 x2) : (d2 (op x0 (op x2 x2)) x2) = x0))
  have e97 : ∀ (x1 x2 x3 : M), (op (d2 x3 x2) (d1 x1 (d2 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(op h (d1 x1 (d2 x1 x2))), (e85 h x1 x2)⟩) (op (d2 x3 x2) (d1 x1 (d2 x1 x2))) x3 (e85 (d2 x3 x2) x1 x2)
  obtain ⟨d3, e98⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (d1 x0 (d2 x0 x1))) := ⟨fun x0 x1 => (op x0 (d1 x0 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e99 : ∀ (x0 x1 : M), (op x0 (d1 x0 (d2 x0 x1))) = (d3 x0 x1) := fun x0 x1 => ((e98 x0 x1).symm : (op x0 (d1 x0 (d2 x0 x1))) = (d3 x0 x1))
  have e100 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e98 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op x0 (d1 x0 (d2 x0 x1))) x1)).trans ((e85 x0 x0 x1) : (d2 (op x0 (d1 x0 (d2 x0 x1))) x1) = x0))
  have e101 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e98 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (d2 x0 x1) (d1 (d2 x0 x1) (d2 (d2 x0 x1) x1)))).trans ((e97 (d2 x0 x1) x1 x0) : (op (d2 x0 x1) (d1 (d2 x0 x1) (d2 (d2 x0 x1) x1))) = x0))
  have e109 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (d2 x1 x2))) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (d2 x1 x2)))) (e100 x0 x2).symm) : (op x0 (d1 x1 (d2 x1 x2))) = (op (d2 (d3 x0 x2) x2) (d1 x1 (d2 x1 x2)))).trans ((e83 (d3 x0 x2) x2 x1) : (op (d2 (d3 x0 x2) x2) (d1 x1 (d2 x1 x2))) = (d3 x0 x2)))
  have e114 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x0) = (d1 x0 (d2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e99 x0 x1).symm) : (d1 (d3 x0 x1) x0) = (d1 (op x0 (d1 x0 (d2 x0 x1))) x0)).trans ((e7 x0 (d1 x0 (d2 x0 x1))) : (d1 (op x0 (d1 x0 (d2 x0 x1))) x0) = (d1 x0 (d2 x0 x1))))
  have e175 : ∀ (x0 x1 : M), (op x0 (op x1 (d3 x0 x0))) = (d2 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e109 x0 x0 x0).symm) : (op x0 (op x1 (d3 x0 x0))) = (op x0 (op x1 (op x0 (d1 x0 (d2 x0 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op x1 (op x0 h)))) (e49 x0 x0).symm) : (op x0 (op x1 (op x0 (d1 x0 (d2 x0 x0))))) = (op x0 (op x1 (op x0 (op x0 x0)))))).trans ((e52 x0 x1 x0) : (op x0 (op x1 (op x0 (op x0 x0)))) = (d2 x1 x0)))
  have e183 : ∀ (x0 x1 : M), (op x0 (d3 x1 x1)) = (d1 (d2 x0 x1) x1) := fun x0 x1 => (((e7 x1 (op x0 (d3 x1 x1))).symm : (op x0 (d3 x1 x1)) = (d1 (op x1 (op x0 (d3 x1 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e175 x1 x0)) : (d1 (op x1 (op x0 (d3 x1 x1))) x1) = (d1 (d2 x0 x1) x1)))
  have e185 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x1) x1) x0) = (d3 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e183 x0 x1).symm) : (d1 (d1 (d2 x0 x1) x1) x0) = (d1 (op x0 (d3 x1 x1)) x0)).trans ((e7 x0 (d3 x1 x1)) : (d1 (op x0 (d3 x1 x1)) x0) = (d3 x1 x1)))
  have e187 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (d3 x0 x1)) = (d3 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 h x1) (d3 x0 x1))) (e100 x0 x1).symm) : (d1 (d1 x0 x1) (d3 x0 x1)) = (d1 (d1 (d2 (d3 x0 x1) x1) x1) (d3 x0 x1))).trans ((e185 (d3 x0 x1) x1) : (d1 (d1 (d2 (d3 x0 x1) x1) x1) (d3 x0 x1)) = (d3 x1 x1)))
  have e189 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 x0) x1)) = (d3 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 x0) x1))) (e7 x1 x0).symm) : (d1 x0 (d3 (op x1 x0) x1)) = (d1 (d1 (op x1 x0) x1) (d3 (op x1 x0) x1))).trans ((e187 (op x1 x0) x1) : (d1 (d1 (op x1 x0) x1) (d3 (op x1 x0) x1)) = (d3 x1 x1)))
  have e200 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d3 x0 x0) := fun x0 x1 => (((((e7 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (op x0 (op x0 (op x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 (op x0 (op x1 x0))) h)) (e101 x0 x0).symm) : (d1 (op x0 (op x0 (op x1 x0))) x0) = (d1 (op x0 (op x0 (op x1 x0))) (d3 (d2 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (d1 (op x0 (op x0 (op x1 x0))) (d3 h x0))) (e52 x0 x0 x1).symm) : (d1 (op x0 (op x0 (op x1 x0))) (d3 (d2 x0 x0) x0)) = (d1 (op x0 (op x0 (op x1 x0))) (d3 (op x0 (op x0 (op x0 (op x1 x0)))) x0)))).trans ((e189 (op x0 (op x0 (op x1 x0))) x0) : (d1 (op x0 (op x0 (op x1 x0))) (d3 (op x0 (op x0 (op x0 (op x1 x0)))) x0)) = (d3 x0 x0)))
  have e203 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => (((((e49 x0 x0) : (op x0 x0) = (d1 x0 (d2 x0 x0))).trans ((e114 x0 x0).symm : (d1 x0 (d2 x0 x0)) = (d1 (d3 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e200 x0 x1).symm) : (d1 (d3 x0 x0) x0) = (d1 (op x0 (op x1 x0)) x0))).trans ((e7 x0 (op x1 x0)) : (d1 (op x0 (op x1 x0)) x0) = (op x1 x0)))
  have e211 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e203 x0 x1)) : (d1 (op x0 x0) x1) = (d1 (op x1 x0) x1)).trans ((e7 x1 x0) : (d1 (op x1 x0) x1) = x0))
  have e229 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e49 x0 (op x1 x1)) : (op x0 x0) = (d1 (op x1 x1) (d2 (op x1 x1) x0))).trans ((e211 x1 (d2 (op x1 x1) x0)) : (d1 (op x1 x1) (d2 (op x1 x1) x0)) = x1))
  intro ua ub
  exact (e229 ua ua).symm.trans (e229 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x1)) (op x1 (op (op x0 x2) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
