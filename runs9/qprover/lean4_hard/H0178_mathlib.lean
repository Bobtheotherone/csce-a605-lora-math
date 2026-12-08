import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 x1) (op (op (op x0 x2) x0) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 x1) (op (op (op x0 x2) x0) x1)))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x1 x2) x1) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x1 x2) x1) x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op (op (op x0 x3) x0) (op (op (op (op x0 x3) x2) (op x0 x3)) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op (op h x0) (op (op (op h x2) h) x0))), (e2 x0 h x2)⟩) (op (op (op x0 x3) x0) (op (op (op x0 x3) x0) (op (op (op (op x0 x3) x2) (op x0 x3)) x0))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op x0 x1) (op (op (op x0 x0) x0) x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 x1) (op (op (op x0 x0) x0) x1))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x1 x1) x1) x0))))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x1 x1) x1) x0)))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x0)))).trans ((e3 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x0))) = x1))
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x0) (op (op x2 x1) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x1 x0) (op (op h x1) x0))))) (e2 x1 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x1 x0) (op (op x2 x1) x0)))) = (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op x2 x1) (op (op (op x2 x0) x2) x1)))) x1) x0))))).trans ((e2 x0 x1 (op (op x2 x1) (op (op x2 x1) (op (op (op x2 x0) x2) x1)))) : (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x1 (op (op x2 x1) (op (op x2 x1) (op (op (op x2 x0) x2) x1)))) x1) x0)))) = x1))
  have e26 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e7 x1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1)))).symm : (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))) = (d1 (op x1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e10 x1 x0 x2)) : (d1 (op x1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1)))) x1) = (d1 x0 x1)))
  have e42 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x0) x1)) = (d1 (d1 x0 x1) (op x0 x1)) := fun x0 x1 x2 => (((e7 (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))).symm : (op (op x0 x1) (op (op x2 x0) x1)) = (d1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e26 x0 x1 x2)) : (d1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))) (op x0 x1)) = (d1 (d1 x0 x1) (op x0 x1))))
  have e56 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d1 (d1 (d1 x1 x2) (op x1 x2)) (op x1 x2)) := fun x0 x1 x2 => (((e7 (op x1 x2) (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d1 (op (op x1 x2) (op (op x0 x1) x2)) (op x1 x2))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e42 x1 x2 x0)) : (d1 (op (op x1 x2) (op (op x0 x1) x2)) (op x1 x2)) = (d1 (d1 (d1 x1 x2) (op x1 x2)) (op x1 x2))))
  have e70 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e56 x2 x0 x1).symm) : (d1 (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) (op x2 x0)) = (d1 (op (op x2 x0) x1) (op x2 x0))).trans ((e7 (op x2 x0) x1) : (d1 (op (op x2 x0) x1) (op x2 x0)) = x1))
  have e99 : ∀ (x0 x2 x3 : M), (d1 (d1 (d1 x0 (d1 x3 (op x2 x0))) (op x0 (d1 x3 (op x2 x0)))) (op x0 (d1 x3 (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x2 x0))) (fun (h : M) => ⟨(d1 (d1 (d1 x0 h) (op x0 h)) (op x0 h)), (e70 x0 h x2)⟩) (d1 (d1 (d1 x0 (d1 x3 (op x2 x0))) (op x0 (d1 x3 (op x2 x0)))) (op x0 (d1 x3 (op x2 x0)))) x3 (e70 x0 (d1 x3 (op x2 x0)) x2)
  obtain ⟨d2, e100⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x1 x0)) := ⟨fun x0 x1 => (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e101 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e100 x1 x0).symm : (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) = (d2 x1 x0))
  have e102 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e100 x0 x1)) : (d1 (d2 x0 x1) (op x2 x1)) = (d1 (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x1 x0)) (op x2 x1))).trans ((e70 x1 x0 x2) : (d1 (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x1 x0)) (op x2 x1)) = x0))
  have e103 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 x2)) x2) = x0 := fun x0 x1 x2 => (((e100 (d1 x0 (op x1 x2)) x2) : (d2 (d1 x0 (op x1 x2)) x2) = (d1 (d1 (d1 x2 (d1 x0 (op x1 x2))) (op x2 (d1 x0 (op x1 x2)))) (op x2 (d1 x0 (op x1 x2))))).trans ((e99 x2 x1 x0) : (d1 (d1 (d1 x2 (d1 x0 (op x1 x2))) (op x2 (d1 x0 (op x1 x2)))) (op x2 (d1 x0 (op x1 x2)))) = x0))
  have e123 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d1 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 (d1 x1 x2)) h)) (e6 x2 x1).symm) : (d1 (d2 x0 (d1 x1 x2)) x1) = (d1 (d2 x0 (d1 x1 x2)) (op x2 (d1 x1 x2)))).trans ((e102 x0 (d1 x1 x2) x2) : (d1 (d2 x0 (d1 x1 x2)) (op x2 (d1 x1 x2))) = x0))
  have e124 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e102 x2 x1 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1)))).trans ((e6 (op x0 x1) (d2 x2 x1)) : (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1))) = (d2 x2 x1)))
  have e153 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x0 x1)) = (d2 (d2 x1 x0) x1) := fun x0 x1 => (((e103 (d1 (d1 x0 x1) (op x0 x1)) x0 x1).symm : (d1 (d1 x0 x1) (op x0 x1)) = (d2 (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e101 x0 x1)) : (d2 (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) x1) = (d2 (d2 x1 x0) x1)))
  have e159 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (d2 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 h) (d2 x1 x2))) (e102 x1 x2 x0).symm) : (d1 (d2 x0 x1) (d2 x1 x2)) = (d1 (d2 x0 (d1 (d2 x1 x2) (op x0 x2))) (d2 x1 x2))).trans ((e123 x0 (d2 x1 x2) (op x0 x2)) : (d1 (d2 x0 (d1 (d2 x1 x2) (op x0 x2))) (d2 x1 x2)) = x0))
  have e214 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = (d2 (d2 x1 (op x1 x0)) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 x0 h)) (e124 x1 x0 x1).symm) : (d1 x0 (d2 x1 x0)) = (d1 x0 (op (op x1 x0) x1))).trans ((congrArg (fun (h : M) => (d1 h (op (op x1 x0) x1))) (e7 x1 x0).symm) : (d1 x0 (op (op x1 x0) x1)) = (d1 (d1 (op x1 x0) x1) (op (op x1 x0) x1)))).trans ((e153 (op x1 x0) x1) : (d1 (d1 (op x1 x0) x1) (op (op x1 x0) x1)) = (d2 (d2 x1 (op x1 x0)) x1)))
  have e243 : ∀ (x0 x1 : M), (d2 (d2 x0 (op x0 (d2 x1 x0))) x0) = x1 := fun x0 x1 => (((e214 (d2 x1 x0) x0).symm : (d2 (d2 x0 (op x0 (d2 x1 x0))) x0) = (d1 (d2 x1 x0) (d2 x0 (d2 x1 x0)))).trans ((e159 x1 x0 (d2 x1 x0)) : (d1 (d2 x1 x0) (d2 x0 (d2 x1 x0))) = x1))
  have e256 : ∀ (x0 x2 : M), (d2 x0 (op x0 (d2 (d2 x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(d2 x0 (op x0 (d2 h x0))), (e243 x0 h)⟩) (d2 x0 (op x0 (d2 (d2 x2 x0) x0))) x2 (e243 x0 (d2 x2 x0))
  obtain ⟨d3, e257⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 x1 (op x1 (d2 x0 x1))) := ⟨fun x0 x1 => (d2 x1 (op x1 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e258 : ∀ (x0 x1 : M), (d2 x0 (op x0 (d2 x1 x0))) = (d3 x1 x0) := fun x0 x1 => ((e257 x1 x0).symm : (d2 x0 (op x0 (d2 x1 x0))) = (d3 x1 x0))
  have e260 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e257 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (d2 x1 (op x1 (d2 (d2 x0 x1) x1)))).trans ((e256 x1 x0) : (d2 x1 (op x1 (d2 (d2 x0 x1) x1))) = x0))
  have e297 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (d3 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 x1) h)) (e258 x1 x2).symm) : (d1 (d2 x0 x1) (d3 x2 x1)) = (d1 (d2 x0 x1) (d2 x1 (op x1 (d2 x2 x1))))).trans ((e159 x0 x1 (op x1 (d2 x2 x1))) : (d1 (d2 x0 x1) (d2 x1 (op x1 (d2 x2 x1)))) = x0))
  have e343 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 x1) h)) (e260 x2 x1).symm) : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x1) (d3 (d2 x2 x1) x1))).trans ((e297 x0 x1 (d2 x2 x1)) : (d1 (d2 x0 x1) (d3 (d2 x2 x1) x1)) = x0))
  have e352 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e258 x1 x0).symm) : (d1 (d3 x0 x1) x2) = (d1 (d2 x1 (op x1 (d2 x0 x1))) x2)).trans ((e343 x1 (op x1 (d2 x0 x1)) x2) : (d1 (d2 x1 (op x1 (d2 x0 x1))) x2) = x1))
  have e377 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e260 x0 x2).symm) : (d1 x0 x1) = (d1 (d3 (d2 x0 x2) x2) x1)).trans ((e352 (d2 x0 x2) x2 x1) : (d1 (d3 (d2 x0 x2) x2) x1) = x2))
  intro ua ub
  exact (e377 ua ua ua).symm.trans (e377 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 x1) (op (op (op x0 x2) x0) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
