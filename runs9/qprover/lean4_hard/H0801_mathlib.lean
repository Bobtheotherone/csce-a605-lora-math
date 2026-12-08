import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op x2 (op x3 x0)) (op x1 (op x1 x3))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op x2 (op x3 x0)) (op x1 (op x1 x3)))))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op x2 (op x3 x1)) (op x0 (op x0 x3)))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x1 (op x0 (op (op x2 (op x3 x1)) (op x0 (op x0 x3)))))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 x4) (op x0 (op (op x2 (op x3 (op x0 x4))) (op x0 (op x0 x3))))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op (op x2 (op x3 h)) (op x0 (op x0 x3))))), (e2 x0 h x2 x3)⟩) (op (op x0 x4) (op x0 (op (op x2 (op x3 (op x0 x4))) (op x0 (op x0 x3))))) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op x0 (op x0 x0)) (op x1 (op x1 x0))))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op x0 (op x0 x0)) (op x1 (op x1 x0))))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op (op x1 (op x1 x1)) (op x0 (op x0 x1))))))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x1 (op x0 (op (op x1 (op x1 x1)) (op x0 (op x0 x1)))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 (op x0 (op x0 x1))))))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 x1) (op x0 (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 (op x0 (op x0 x1)))))) = x1))
  have e14 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op x2 (op (d1 x3 x0) x1)) (op x0 x3))))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op (op x2 (op (d1 x3 x0) x1)) (op x0 h)))))) (e6 x0 x3).symm) : (op x0 (op x1 (op x0 (op (op x2 (op (d1 x3 x0) x1)) (op x0 x3))))) = (op x0 (op x1 (op x0 (op (op x2 (op (d1 x3 x0) x1)) (op x0 (op x0 (d1 x3 x0)))))))).trans ((e2 x0 x1 x2 (d1 x3 x0)) : (op x0 (op x1 (op x0 (op (op x2 (op (d1 x3 x0) x1)) (op x0 (op x0 (d1 x3 x0))))))) = x1))
  have e47 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op x2 (op (d1 (d1 x3 x0) x0) x1)) x3)))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op (op x2 (op (d1 (d1 x3 x0) x0) x1)) h))))) (e6 x0 x3).symm) : (op x0 (op x1 (op x0 (op (op x2 (op (d1 (d1 x3 x0) x0) x1)) x3)))) = (op x0 (op x1 (op x0 (op (op x2 (op (d1 (d1 x3 x0) x0) x1)) (op x0 (d1 x3 x0))))))).trans ((e14 x0 x1 x2 (d1 x3 x0)) : (op x0 (op x1 (op x0 (op (op x2 (op (d1 (d1 x3 x0) x0) x1)) (op x0 (d1 x3 x0)))))) = x1))
  have e78 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3))) = (d1 x0 x1) := fun x0 x1 x2 x3 => (((e7 x1 (op x0 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3)))).symm : (op x0 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3))) = (d1 (op x1 (op x0 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e47 x1 x0 x2 x3)) : (d1 (op x1 (op x0 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3)))) x1) = (d1 x0 x1)))
  have e155 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 x0 x1) x0) = (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0)) (e78 x0 x1 x2 x3).symm) : (d1 (d1 x0 x1) x0) = (d1 (op x0 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3))) x0)).trans ((e7 x0 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3))) : (d1 (op x0 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3))) x0) = (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3))))
  have e241 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (d1 x0 x1) x0) x1) = (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1)) (e155 x0 x1 x2 x3)) : (d1 (d1 (d1 x0 x1) x0) x1) = (d1 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3)) x1)).trans ((e7 x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3)) : (d1 (op x1 (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3)) x1) = (op (op x2 (op (d1 (d1 x3 x1) x1) x0)) x3)))
  have e346 : ∀ (x0 x1 x2 x3 x4 : M), (op x0 (op x1 (op (d1 (d1 (d1 x2 x3) x2) x3) x4))) = (d1 x0 x1) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op x0 (op x1 (op h x4)))) (e241 x2 x3 x0 (op (d1 (d1 x4 x1) x1) x0))) : (op x0 (op x1 (op (d1 (d1 (d1 x2 x3) x2) x3) x4))) = (op x0 (op x1 (op (op (op x0 (op (d1 (d1 (op (d1 (d1 x4 x1) x1) x0) x3) x3) x2)) (op (d1 (d1 x4 x1) x1) x0)) x4)))).trans ((e78 x0 x1 (op x0 (op (d1 (d1 (op (d1 (d1 x4 x1) x1) x0) x3) x3) x2)) x4) : (op x0 (op x1 (op (op (op x0 (op (d1 (d1 (op (d1 (d1 x4 x1) x1) x0) x3) x3) x2)) (op (d1 (d1 x4 x1) x1) x0)) x4))) = (d1 x0 x1)))
  have e368 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e6 (d1 (d1 (d1 x0 x0) x0) x0) x2).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op (d1 (d1 (d1 x0 x0) x0) x0) (d1 x2 (d1 (d1 (d1 x0 x0) x0) x0)))))).trans ((e346 x0 x1 x0 x0 (d1 x2 (d1 (d1 (d1 x0 x0) x0) x0))) : (op x0 (op x1 (op (d1 (d1 (d1 x0 x0) x0) x0) (d1 x2 (d1 (d1 (d1 x0 x0) x0) x0))))) = (d1 x0 x1)))
  have e432 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e6 x2 x1).symm) : (op x0 x1) = (op x0 (op x2 (d1 x1 x2)))).trans ((e368 x0 x2 (d1 x1 x2)) : (op x0 (op x2 (d1 x1 x2))) = (d1 x0 x2)))
  have e435 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = x2 := fun x0 x1 x2 => (((e432 x0 (d1 x2 x0) x1).symm : (d1 x0 x1) = (op x0 (d1 x2 x0))).trans ((e6 x0 x2) : (op x0 (d1 x2 x0)) = x2))
  intro ua ub
  exact (e435 ua ua ua).symm.trans (e435 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op x2 (op x3 x0)) (op x1 (op x1 x3))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
