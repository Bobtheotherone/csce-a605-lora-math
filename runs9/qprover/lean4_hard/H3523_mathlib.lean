import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x2 (op x2 x3)) x0) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x2 (op x2 x3)) x0) x1)))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op (op x2 (op x2 x3)) x1) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x1 (op x0 (op (op (op x2 (op x2 x3)) x1) x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 x4) (op x0 (op (op (op x2 (op x2 x3)) (op x0 x4)) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op (op (op x2 (op x2 x3)) h) x0))), (e2 x0 h x2 x3)⟩) (op (op x0 x4) (op x0 (op (op (op x2 (op x2 x3)) (op x0 x4)) x0))) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op (op x0 (op x0 x0)) x0) x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op (op x0 (op x0 x0)) x0) x1))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op (op (op x1 (op x1 x1)) x1) x0))))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x1 (op x0 (op (op (op x1 (op x1 x1)) x1) x0)))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x1)) x0)))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 x1) (op x0 (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x1)) x0))) = x1))
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op (op x2 x1) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op (op h x1) x0))))) (e2 x2 x2 x0 x0).symm) : (op x0 (op x1 (op x0 (op (op x2 x1) x0)))) = (op x0 (op x1 (op x0 (op (op (op x2 (op x2 (op x2 (op (op (op x0 (op x0 x0)) x2) x2)))) x1) x0))))).trans ((e2 x0 x1 x2 (op x2 (op (op (op x0 (op x0 x0)) x2) x2))) : (op x0 (op x1 (op x0 (op (op (op x2 (op x2 (op x2 (op (op (op x0 (op x0 x0)) x2) x2)))) x1) x0)))) = x1))
  have e24 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x0) x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e7 x1 (op x0 (op x1 (op (op x2 x0) x1)))).symm : (op x0 (op x1 (op (op x2 x0) x1))) = (d1 (op x1 (op x0 (op x1 (op (op x2 x0) x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e9 x1 x0 x2)) : (d1 (op x1 (op x0 (op x1 (op (op x2 x0) x1)))) x1) = (d1 x0 x1)))
  have e39 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (op x1 (op (op x2 x0) x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e24 x0 x1 x2).symm) : (d1 (d1 x0 x1) x0) = (d1 (op x0 (op x1 (op (op x2 x0) x1))) x0)).trans ((e7 x0 (op x1 (op (op x2 x0) x1))) : (d1 (op x0 (op x1 (op (op x2 x0) x1))) x0) = (op x1 (op (op x2 x0) x1))))
  have e44 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d1 (d1 (d1 x1 x2) x1) x2) := fun x0 x1 x2 => (((e7 x2 (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d1 (op x2 (op (op x0 x1) x2)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e39 x1 x2 x0).symm) : (d1 (op x2 (op (op x0 x1) x2)) x2) = (d1 (d1 (d1 x1 x2) x1) x2)))
  have e53 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e44 x2 x0 x1).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 x0)) = (d1 (op (op x2 x0) x1) (op x2 x0))).trans ((e7 (op x2 x0) x1) : (d1 (op (op x2 x0) x1) (op x2 x0)) = x1))
  have e55 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => ((((e7 x2 (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d1 (op x2 (op (op x0 x1) x2)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e39 x1 x2 x0).symm) : (d1 (op x2 (op (op x0 x1) x2)) x2) = (d1 (d1 (d1 x1 x2) x1) x2))).trans ((e44 x3 x1 x2).symm : (d1 (d1 (d1 x1 x2) x1) x2) = (op (op x3 x1) x2)))
  have e61 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (d1 x2 (op x3 x1))) = x2 := fun x0 x1 x2 x3 => (((e55 x3 x1 (d1 x2 (op x3 x1)) x0).symm : (op (op x0 x1) (d1 x2 (op x3 x1))) = (op (op x3 x1) (d1 x2 (op x3 x1)))).trans ((e6 (op x3 x1) x2) : (op (op x3 x1) (d1 x2 (op x3 x1))) = x2))
  have e74 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 (op x2 (d1 x0 x3)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d1 x1 (op x2 (d1 x0 x3))))) (e6 x3 x0).symm) : (op x0 (d1 x1 (op x2 (d1 x0 x3)))) = (op (op x3 (d1 x0 x3)) (d1 x1 (op x2 (d1 x0 x3))))).trans ((e61 x3 (d1 x0 x3) x1 x2) : (op (op x3 (d1 x0 x3)) (d1 x1 (op x2 (d1 x0 x3)))) = x1))
  have e109 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (op x1 (d1 x2 x3))) = (d1 x0 x2) := fun x0 x1 x2 x3 => (((e7 x2 (d1 x0 (op x1 (d1 x2 x3)))).symm : (d1 x0 (op x1 (d1 x2 x3))) = (d1 (op x2 (d1 x0 (op x1 (d1 x2 x3)))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e74 x2 x0 x1 x3)) : (d1 (op x2 (d1 x0 (op x1 (d1 x2 x3)))) x2) = (d1 x0 x2)))
  obtain ⟨d2, e144⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 (d1 x1 x0) x1) x0) := ⟨fun x0 x1 => (d1 (d1 (d1 x1 x0) x1) x0), fun x0 x1 => rfl⟩
  have e145 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e144 x1 x0).symm : (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0))
  have e146 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e144 x0 x1)) : (d1 (d2 x0 x1) (op x2 x1)) = (d1 (d1 (d1 (d1 x1 x0) x1) x0) (op x2 x1))).trans ((e53 x1 x0 x2) : (d1 (d1 (d1 (d1 x1 x0) x1) x0) (op x2 x1)) = x0))
  have e162 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((((e53 x0 (op x0 (d1 x1 x2)) x0).symm : (op x0 (d1 x1 x2)) = (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) (op x0 (d1 x1 x2))) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e109 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) x0 x1 x2)) : (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) (op x0 (d1 x1 x2))) (op x0 x0)) = (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) x1) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 h x0) x1) (op x0 x0))) (e109 x0 x0 x1 x2)) : (d1 (d1 (d1 (d1 x0 (op x0 (d1 x1 x2))) x0) x1) (op x0 x0)) = (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x0 x0)))).trans ((e53 x0 x1 x0) : (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x0 x0)) = x1))
  have e167 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e146 x2 x1 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1)))).trans ((e6 (op x0 x1) (d2 x2 x1)) : (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1))) = (d2 x2 x1)))
  have e185 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = (d1 (d1 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e145 x1 x0).symm) : (op x0 (d2 x0 x1)) = (op x0 (d1 (d1 (d1 x1 x0) x1) x0))).trans ((e6 x0 (d1 (d1 x1 x0) x1)) : (op x0 (d1 (d1 (d1 x1 x0) x1) x0)) = (d1 (d1 x1 x0) x1)))
  have e201 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h x2), (e162 x0 h x2)⟩) (d1 (op x0 x3) x2) x3 (e162 x0 (op x0 x3) x2)
  have e202 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((e201 x0 x2 x1) : (d1 (op x0 x1) x2) = x1)
  have e204 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e162 x1 x0 x2).symm) : (d1 x0 x1) = (d1 (op x1 (d1 x0 x2)) x1)).trans ((e7 x1 (d1 x0 x2)) : (d1 (op x1 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e222 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e204 (d2 x0 x1) (op x0 x1) x2).symm : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x1) (op x0 x1))).trans ((e146 x0 x1 x0) : (d1 (d2 x0 x1) (op x0 x1)) = x0))
  have e243 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x1 x0) := fun x0 x1 x2 => (((e167 x0 (d1 x1 x2) x0).symm : (d2 x0 (d1 x1 x2)) = (op (op x0 (d1 x1 x2)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e162 x0 x1 x2)) : (op (op x0 (d1 x1 x2)) x0) = (op x1 x0)))
  have e272 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((((e243 x0 x0 x1).symm : (op x0 x0) = (d2 x0 (d1 x0 x1))).trans ((e145 (d1 x0 x1) x0).symm : (d2 x0 (d1 x0 x1)) = (d1 (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 (d1 h (d1 x0 x1)) x0)) (e185 x1 x0).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x0) = (d1 (d1 (op x1 (d2 x1 x0)) (d1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e202 x1 (d2 x1 x0) (d1 x0 x1))) : (d1 (d1 (op x1 (d2 x1 x0)) (d1 x0 x1)) x0) = (d1 (d2 x1 x0) x0))).trans ((e222 x1 x0 x0) : (d1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e272 ua ua).symm.trans (e272 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x2 (op x2 x3)) x0) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
