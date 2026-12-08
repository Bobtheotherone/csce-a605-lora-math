import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x2) (op (op x1 x0) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x2) (op (op x1 x0) x1))))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op (op x0 x1) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) (op (op x0 x1) x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op x0 x3) x0) (op (op (op x0 x3) x2) (op (op x0 (op x0 x3)) x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op h x0) (op (op h x2) (op (op x0 h) x0)))), (e2 x0 h x2)⟩) (op x0 (op (op (op x0 x3) x0) (op (op (op x0 x3) x2) (op (op x0 (op x0 x3)) x0)))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) (op (op x0 x0) (op (op x1 x0) x1)))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op (op x0 x0) (op (op x1 x0) x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op (op x0 x1) x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op (op x0 x1) x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op x0 x1) x0) (op (op (op x0 x1) (op x0 x1)) (op (op x0 (op x0 x1)) x0))))).trans ((e3 x0 (op x0 x1) x1) : (op x0 (op (op (op x0 x1) x0) (op (op (op x0 x1) (op x0 x1)) (op (op x0 (op x0 x1)) x0)))) = x1))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x0 x3)) x0) (op (op (op x0 (op x0 x3)) x2) (op (op x0 (op x0 (op x0 x3))) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op h x0) (op (op h x2) (op (op x0 h) x0))), (e2 x0 h x2)⟩) (op (op (op x0 (op x0 x3)) x0) (op (op (op x0 (op x0 x3)) x2) (op (op x0 (op x0 (op x0 x3))) x0))) x3 (e2 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op (op x0 x0) (op (op x1 x0) x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 x0) (op (op x1 x0) x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op (op x0 x1) x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op (op x0 x1) x0))))) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e10 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op (op x0 (op x0 x1)) x0) (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) (op (op x0 (op x0 (op x0 x1))) x0)))).trans ((e9 x0 (op x0 (op x0 x1)) x1) : (op (op (op x0 (op x0 x1)) x0) (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) (op (op x0 (op x0 (op x0 x1))) x0))) = x1))
  have e15 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x1) x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op h (op (op x0 x1) x0)))))) (e2 x1 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 (op (op x0 x1) x0))))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) (op (op x1 x2) x1))))) (op (op x0 x1) x0)))))).trans ((e2 x0 x1 (op x1 (op (op x2 x1) (op (op x2 x0) (op (op x1 x2) x1))))) : (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) (op (op x1 x2) x1))))) (op (op x0 x1) x0))))) = x1))
  have e26 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e7 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e12 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e30 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e6 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e13 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e38 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e26 x1 x0).symm) : (d1 (d1 x0 x1) x1) = (d1 (op x1 (d2 x0 x1)) x1)).trans ((e7 x1 (d2 x0 x1)) : (d1 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e56 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (op (op x1 x0) x1))) = (d2 x0 x1) := fun x0 x1 x2 => ((((e7 x1 (op (op x0 x1) (op x2 (op (op x1 x0) x1)))).symm : (op (op x0 x1) (op x2 (op (op x1 x0) x1))) = (d1 (op x1 (op (op x0 x1) (op x2 (op (op x1 x0) x1)))) x1)).trans ((e30 x1 (op x1 (op (op x0 x1) (op x2 (op (op x1 x0) x1))))).symm : (d1 (op x1 (op (op x0 x1) (op x2 (op (op x1 x0) x1)))) x1) = (d2 (op x1 (op x1 (op (op x0 x1) (op x2 (op (op x1 x0) x1))))) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e15 x1 x0 x2)) : (d2 (op x1 (op x1 (op (op x0 x1) (op x2 (op (op x1 x0) x1))))) x1) = (d2 x0 x1)))
  have e70 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x1)) = (d1 (d2 x2 x1) (op x2 x1)) := fun x0 x1 x2 => (((e7 (op x2 x1) (op x0 (op (op x1 x2) x1))).symm : (op x0 (op (op x1 x2) x1)) = (d1 (op (op x2 x1) (op x0 (op (op x1 x2) x1))) (op x2 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e56 x2 x1 x0)) : (d1 (op (op x2 x1) (op x0 (op (op x1 x2) x1))) (op x2 x1)) = (d1 (d2 x2 x1) (op x2 x1))))
  have e79 : ∀ (x0 x1 x2 : M), (d1 (d1 (d2 x0 x1) (op x0 x1)) x2) = (op (op x1 x0) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e70 x2 x1 x0).symm) : (d1 (d1 (d2 x0 x1) (op x0 x1)) x2) = (d1 (op x2 (op (op x1 x0) x1)) x2)).trans ((e7 x2 (op (op x1 x0) x1)) : (d1 (op x2 (op (op x1 x0) x1)) x2) = (op (op x1 x0) x1)))
  have e96 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (op x0 x1)) = (op (op x1 x0) x1) := fun x0 x1 => (((e38 (d2 x0 x1) (op x0 x1)).symm : (d2 (d2 x0 x1) (op x0 x1)) = (d1 (d1 (d2 x0 x1) (op x0 x1)) (op x0 x1))).trans ((e79 x0 x1 (op x0 x1)) : (d1 (d1 (d2 x0 x1) (op x0 x1)) (op x0 x1)) = (op (op x1 x0) x1)))
  have e99 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op (op x1 x2) x1)) x3) = (op (op x1 x2) x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x3)) (e70 x0 x1 x2)) : (d1 (op x0 (op (op x1 x2) x1)) x3) = (d1 (d1 (d2 x2 x1) (op x2 x1)) x3)).trans ((e79 x2 x1 x3) : (d1 (d1 (d2 x2 x1) (op x2 x1)) x3) = (op (op x1 x2) x1)))
  have e109 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x1 x2)) x3) = (op x1 x2) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (d1 (op x0 (op h x2)) x3)) (e6 x2 x1).symm) : (d1 (op x0 (op x1 x2)) x3) = (d1 (op x0 (op (op x2 (d1 x1 x2)) x2)) x3)).trans ((e99 x0 x2 (d1 x1 x2) x3) : (d1 (op x0 (op (op x2 (d1 x1 x2)) x2)) x3) = (op (op x2 (d1 x1 x2)) x2))).trans ((congrArg (fun (h : M) => (op h x2)) (e6 x2 x1)) : (op (op x2 (d1 x1 x2)) x2) = (op x1 x2)))
  have e117 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 (op x0 h) x2)) (e6 x0 x1).symm) : (d1 (op x0 x1) x2) = (d1 (op x0 (op x0 (d1 x1 x0))) x2)).trans ((e109 x0 x0 (d1 x1 x0) x2) : (d1 (op x0 (op x0 (d1 x1 x0))) x2) = (op x0 (d1 x1 x0)))).trans ((e6 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  have e124 : ∀ (x0 x2 x3 : M), (op x0 (d1 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op x0 h), (e117 x0 h x2)⟩) (op x0 (d1 x3 x2)) x3 (e117 x0 (d1 x3 x2) x2)
  have e125 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => ((e124 x0 x2 x1) : (op x0 (d1 x1 x2)) = x1)
  have e126 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e6 x2 x0).symm) : (d1 x0 x1) = (d1 (op x2 (d1 x0 x2)) x1)).trans ((e117 x2 (d1 x0 x2) x1) : (d1 (op x2 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e128 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e26 x1 x0).symm) : (d1 (d1 x0 x1) x2) = (d1 (op x1 (d2 x0 x1)) x2)).trans ((e117 x1 (d2 x0 x1) x2) : (d1 (op x1 (d2 x0 x1)) x2) = (d2 x0 x1)))
  have e140 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 (d1 x1 x2)) x1) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 (d2 x0 (d1 x1 x2)) h)) (e125 x0 x1 x2).symm) : (d2 (d2 x0 (d1 x1 x2)) x1) = (d2 (d2 x0 (d1 x1 x2)) (op x0 (d1 x1 x2)))).trans ((e96 x0 (d1 x1 x2)) : (d2 (d2 x0 (d1 x1 x2)) (op x0 (d1 x1 x2))) = (op (op (d1 x1 x2) x0) (d1 x1 x2)))).trans ((e125 (op (d1 x1 x2) x0) x1 x2) : (op (op (d1 x1 x2) x0) (d1 x1 x2)) = x1))
  have e153 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e128 x0 x1 x0).symm : (d2 x0 x1) = (d1 (d1 x0 x1) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e126 x0 x2 x1).symm) : (d1 (d1 x0 x1) x0) = (d1 (d1 x0 x2) x0))).trans ((e128 x0 x2 x0) : (d1 (d1 x0 x2) x0) = (d2 x0 x2)))
  have e177 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) x2) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e153 x0 (d1 x2 x0) x1).symm) : (d2 (d2 x0 x1) x2) = (d2 (d2 x0 (d1 x2 x0)) x2)).trans ((e140 x0 x2 x0) : (d2 (d2 x0 (d1 x2 x0)) x2) = x2))
  have e182 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e177 x0 x0 x0).symm : x0 = (d2 (d2 x0 x0) x0)).trans ((e153 (d2 x0 x0) x1 x0).symm : (d2 (d2 x0 x0) x0) = (d2 (d2 x0 x0) x1))).trans ((e177 x0 x0 x1) : (d2 (d2 x0 x0) x1) = x1))
  intro ua ub
  exact (e182 ua ua).symm.trans (e182 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x2) (op (op x1 x0) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
