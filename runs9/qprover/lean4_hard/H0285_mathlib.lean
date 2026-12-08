import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x2 (op x2 (op x1 (op x0 x2))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x2 (op x2 (op x1 (op x0 x2)))))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 (op x2 (op x0 (op x1 x2)))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x1 (op x2 (op x2 (op x0 (op x1 x2)))))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op x0 x3) (op x2 (op x2 (op x0 (op (op x0 x3) x2))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x2 (op x2 (op x0 (op h x2))))), (e4 x0 h x2)⟩) (op (op x0 x3) (op x2 (op x2 (op x0 (op (op x0 x3) x2))))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) := ⟨fun x0 x1 => (op x0 (op x0 (op x0 (op x1 (op x0 x0))))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x1 (op x1 (op x0 (op x1 x1))))))).trans ((e4 x0 x1 x1) : (op x0 (op x1 (op x1 (op x1 (op x0 (op x1 x1)))))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) (op x0 (op (op x0 x1) (op x0 x1))))))).trans ((e7 x0 (op x0 x1) x1) : (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) (op x0 (op (op x0 x1) (op x0 x1)))))) = x1))
  have e18 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x1 (op x2 (op x0 x1))))) = (d1 x0 x2) := fun x0 x1 x2 => (((e11 x2 (op x0 (op x1 (op x1 (op x2 (op x0 x1)))))).symm : (op x0 (op x1 (op x1 (op x2 (op x0 x1))))) = (d1 (op x2 (op x0 (op x1 (op x1 (op x2 (op x0 x1)))))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e4 x2 x0 x1)) : (d1 (op x2 (op x0 (op x1 (op x1 (op x2 (op x0 x1)))))) x2) = (d1 x0 x2)))
  have e32 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (op x2 (op x2 (op x1 (op x0 x2)))) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e18 x0 x2 x1).symm) : (d1 (d1 x0 x1) x0) = (d1 (op x0 (op x2 (op x2 (op x1 (op x0 x2))))) x0)).trans ((e11 x0 (op x2 (op x2 (op x1 (op x0 x2))))) : (d1 (op x0 (op x2 (op x2 (op x1 (op x0 x2))))) x0) = (op x2 (op x2 (op x1 (op x0 x2))))))
  have e39 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (d1 (d1 (d1 x2 x1) x2) x0) := fun x0 x1 x2 => (((e11 x0 (op x0 (op x1 (op x2 x0)))).symm : (op x0 (op x1 (op x2 x0))) = (d1 (op x0 (op x0 (op x1 (op x2 x0)))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e32 x2 x1 x0).symm) : (d1 (op x0 (op x0 (op x1 (op x2 x0)))) x0) = (d1 (d1 (d1 x2 x1) x2) x0)))
  have e57 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 x1) x0) x2) x2) = (op x1 (op x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e39 x2 x1 x0).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) x2) x2) = (d1 (op x2 (op x1 (op x0 x2))) x2)).trans ((e11 x2 (op x1 (op x0 x2))) : (d1 (op x2 (op x1 (op x0 x2))) x2) = (op x1 (op x0 x2))))
  have e81 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) x2)) = (d1 (d1 (d1 x1 (op x0 x1)) x2) x2) := fun x0 x1 x2 => (((e57 (op x0 x1) x0 x2).symm : (op x0 (op (op x0 x1) x2)) = (d1 (d1 (d1 (d1 (op x0 x1) x0) (op x0 x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 h (op x0 x1)) x2) x2)) (e11 x0 x1)) : (d1 (d1 (d1 (d1 (op x0 x1) x0) (op x0 x1)) x2) x2) = (d1 (d1 (d1 x1 (op x0 x1)) x2) x2)))
  have e280 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 (op x1 x0)) x2) x2) x1) = (op (op x1 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e81 x1 x0 x2).symm) : (d1 (d1 (d1 (d1 x0 (op x1 x0)) x2) x2) x1) = (d1 (op x1 (op (op x1 x0) x2)) x1)).trans ((e11 x1 (op (op x1 x0) x2)) : (d1 (op x1 (op (op x1 x0) x2)) x1) = (op (op x1 x0) x2)))
  have e329 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (op (op x0 x0) x0) := fun x0 => (((e57 x0 (op x0 x0) x0).symm : (op (op x0 x0) (op x0 x0)) = (d1 (d1 (d1 (d1 x0 (op x0 x0)) x0) x0) x0)).trans ((e280 x0 x0 x0) : (d1 (d1 (d1 (d1 x0 (op x0 x0)) x0) x0) x0) = (op (op x0 x0) x0)))
  have e341 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((e11 (op x0 x0) (op x0 x0)).symm : (op x0 x0) = (d1 (op (op x0 x0) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e329 x0)) : (d1 (op (op x0 x0) (op x0 x0)) (op x0 x0)) = (d1 (op (op x0 x0) x0) (op x0 x0)))).trans ((e11 (op x0 x0) x0) : (d1 (op (op x0 x0) x0) (op x0 x0)) = x0))
  have e354 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e341 x0).symm) : (d1 x0 x0) = (d1 (op x0 x0) x0)).trans ((e11 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e369 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 (op x1 x0)))) = x1 := fun x0 x1 => ((((e32 x1 x1 x0).symm : (op x0 (op x0 (op x1 (op x1 x0)))) = (d1 (d1 x1 x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e354 x1)) : (d1 (d1 x1 x1) x1) = (d1 x1 x1))).trans ((e354 x1) : (d1 x1 x1) = x1))
  have e371 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x0) = x0 := fun x0 x1 => ((((((e354 (d1 (d1 x0 x1) x0)).symm : (d1 (d1 x0 x1) x0) = (d1 (d1 (d1 x0 x1) x0) (d1 (d1 x0 x1) x0))).trans ((congrArg (fun (h : M) => (d1 h (d1 (d1 x0 x1) x0))) (e354 (d1 (d1 x0 x1) x0)).symm) : (d1 (d1 (d1 x0 x1) x0) (d1 (d1 x0 x1) x0)) = (d1 (d1 (d1 (d1 x0 x1) x0) (d1 (d1 x0 x1) x0)) (d1 (d1 x0 x1) x0)))).trans ((e57 x0 x1 (d1 (d1 x0 x1) x0)) : (d1 (d1 (d1 (d1 x0 x1) x0) (d1 (d1 x0 x1) x0)) (d1 (d1 x0 x1) x0)) = (op x1 (op x0 (d1 (d1 x0 x1) x0))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e10 x0 (d1 x0 x1))) : (op x1 (op x0 (d1 (d1 x0 x1) x0))) = (op x1 (d1 x0 x1)))).trans ((e10 x1 x0) : (op x1 (d1 x0 x1)) = x0))
  have e377 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => ((((e10 x0 (d1 x0 x1)).symm : (d1 x0 x1) = (op x0 (d1 (d1 x0 x1) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e371 x0 x1)) : (op x0 (d1 (d1 x0 x1) x0)) = (op x0 x0))).trans ((e341 x0) : (op x0 x0) = x0))
  have e386 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e377 x1 x0).symm) : (op x0 x1) = (op x0 (d1 x1 x0))).trans ((e10 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  have e387 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((((e386 x0 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op x0 h)) (e386 x0 x0).symm) : (op x0 x0) = (op x0 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e386 x1 x0).symm) : (op x0 (op x0 x0)) = (op x0 (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op x1 h)))) (e386 x1 x0).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op x1 (op x1 x0)))))).trans ((e369 x0 x1) : (op x0 (op x0 (op x1 (op x1 x0)))) = x1))
  intro ua ub
  exact (e387 ua ua).symm.trans (e387 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x0 (op x2 (op x2 (op x1 (op x0 x2))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
