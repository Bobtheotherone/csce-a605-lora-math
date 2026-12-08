import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x3) x1) (op x0 (op x1 x0)))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x3) x1) (op x0 (op x1 x0)))) x1)) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 x3) x0) (op x1 (op x0 x1)))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 x3) x0) (op x1 (op x0 x1)))) x0)) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 x4) (op (op (op x2 x3) x0) (op (op x0 x4) (op x0 (op x0 x4))))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op (op (op x2 x3) x0) (op h (op x0 h)))) x0), (e2 x0 h x2 x3)⟩) (op (op (op x0 x4) (op (op (op x2 x3) x0) (op (op x0 x4) (op x0 (op x0 x4))))) x0) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op (op x0 x0) x1) (op x0 (op x1 x0)))) x1) := ⟨fun x0 x1 => (op (op x0 (op (op (op x0 x0) x1) (op x0 (op x1 x0)))) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op (op (op x1 x1) x0) (op x1 (op x0 x1)))) x0))).trans ((e2 x0 x1 x1 x1) : (op x0 (op (op x1 (op (op (op x1 x1) x0) (op x1 (op x0 x1)))) x0)) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op x0 x1) (op x0 (op x0 x1))))) x0)).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op x0 x1) (op x0 (op x0 x1))))) x0) = x1))
  have e9 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x4 x0)) (op (op (op x2 x3) x0) (op (op x0 (op x4 x0)) (op x0 (op x0 (op x4 x0)))))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(op h (op (op (op x2 x3) x0) (op h (op x0 h)))), (e2 x0 h x2 x3)⟩) (op (op x0 (op x4 x0)) (op (op (op x2 x3) x0) (op (op x0 (op x4 x0)) (op x0 (op x0 (op x4 x0)))))) x4 (e2 x0 (op x0 (op x4 x0)) x2 x3)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op (op x0 x0) x1) (op x0 (op x1 x0)))) := ⟨fun x0 x1 => (op x0 (op (op (op x0 x0) x1) (op x0 (op x1 x0)))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (op (d2 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e10 x1 x0)) : (op x0 (op (d2 x1 x0) x0)) = (op x0 (op (op x1 (op (op (op x1 x1) x0) (op x1 (op x0 x1)))) x0))).trans ((e2 x0 x1 x1 x1) : (op x0 (op (op x1 (op (op (op x1 x1) x0) (op x1 (op x0 x1)))) x0)) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x0)) x0) = x1 := fun x0 x1 => (((e10 (op x0 (op x1 x0)) x0) : (d2 (op x0 (op x1 x0)) x0) = (op (op x0 (op x1 x0)) (op (op (op (op x0 (op x1 x0)) (op x0 (op x1 x0))) x0) (op (op x0 (op x1 x0)) (op x0 (op x0 (op x1 x0))))))).trans ((e9 x0 (op x0 (op x1 x0)) (op x0 (op x1 x0)) x1) : (op (op x0 (op x1 x0)) (op (op (op (op x0 (op x1 x0)) (op x0 (op x1 x0))) x0) (op (op x0 (op x1 x0)) (op x0 (op x0 (op x1 x0)))))) = x1))
  have e15 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) (op x1 (op x0 x1)))) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) (op x1 (op x0 x1)))) x0))) (e2 x0 x2 x0 x0).symm) : (op x0 (op (op x1 (op (op x2 x0) (op x1 (op x0 x1)))) x0)) = (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op (op (op x0 x0) x0) (op x2 (op x0 x2)))) x0)) x0) (op x1 (op x0 x1)))) x0))).trans ((e2 x0 x1 x0 (op (op x2 (op (op (op x0 x0) x0) (op x2 (op x0 x2)))) x0)) : (op x0 (op (op x1 (op (op (op x0 (op (op x2 (op (op (op x0 x0) x0) (op x2 (op x0 x2)))) x0)) x0) (op x1 (op x0 x1)))) x0)) = x1))
  have e27 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 x1 (op (d2 x0 x1) x1)).symm : (op (d2 x0 x1) x1) = (d1 (op x1 (op (d2 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x1 x0)) : (d1 (op x1 (op (d2 x0 x1) x1)) x1) = (d1 x0 x1)))
  have e64 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op x0 (op x2 x0)))) = (d2 x0 x2) := fun x0 x1 x2 => (((e13 x2 (op x0 (op (op x1 x2) (op x0 (op x2 x0))))).symm : (op x0 (op (op x1 x2) (op x0 (op x2 x0)))) = (d2 (op x2 (op (op x0 (op (op x1 x2) (op x0 (op x2 x0)))) x2)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e15 x2 x0 x1)) : (d2 (op x2 (op (op x0 (op (op x1 x2) (op x0 (op x2 x0)))) x2)) x2) = (d2 x0 x2)))
  have e76 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2) (op x0 (op x2 x0)))) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op x2 x0))))) (e27 x1 x2).symm) : (op x0 (op (d1 x1 x2) (op x0 (op x2 x0)))) = (op x0 (op (op (d2 x1 x2) x2) (op x0 (op x2 x0))))).trans ((e64 x0 (d2 x1 x2) x2) : (op x0 (op (op (d2 x1 x2) x2) (op x0 (op x2 x0)))) = (d2 x0 x2)))
  have e98 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op x2 x0)))) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op x2 x0))))) (e7 x2 x1).symm) : (op x0 (op x1 (op x0 (op x2 x0)))) = (op x0 (op (d1 (op x2 x1) x2) (op x0 (op x2 x0))))).trans ((e76 x0 (op x2 x1) x2) : (op x0 (op (d1 (op x2 x1) x2) (op x0 (op x2 x0)))) = (d2 x0 x2)))
  have e116 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x0 (d2 x2 x0)) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e6 x0 x2).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op x0 (d1 x2 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x1 (op x0 h)))) (e27 x2 x0).symm) : (op x0 (op x1 (op x0 (d1 x2 x0)))) = (op x0 (op x1 (op x0 (op (d2 x2 x0) x0)))))).trans ((e98 x0 x1 (d2 x2 x0)) : (op x0 (op x1 (op x0 (op (d2 x2 x0) x0)))) = (d2 x0 (d2 x2 x0))))
  have e127 : ∀ (x0 x1 : M), (d2 (d2 x0 (d2 x0 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e116 x0 x1 x0).symm) : (d2 (d2 x0 (d2 x0 x0)) x0) = (d2 (op x0 (op x1 x0)) x0)).trans ((e13 x0 x1) : (d2 (op x0 (op x1 x0)) x0) = x1))
  intro ua ub
  exact (e127 ua ua).symm.trans (e127 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x3) x1) (op x0 (op x1 x0)))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
