import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 x1) (op (op x0 (op (op (op x3 x2) x0) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 x1) (op (op x0 (op (op (op x3 x2) x0) x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op x2 (op (op (op x3 x1) x2) x2)) x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op (op x1 x0) (op (op x2 (op (op (op x3 x1) x2) x2)) x0))) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op (op x1 x2) x0) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x1 x2) x0) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x2) x0) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op (op x1 x2) x0) x0)) = (d1 x0 x1 x2))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (d1 x2 x3 x1) x0))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (e9 x2 x3 x1).symm) : (op x0 (op (op x1 x0) (op (d1 x2 x3 x1) x0))) = (op x0 (op (op x1 x0) (op (op x2 (op (op (op x3 x1) x2) x2)) x0)))).trans ((e4 x0 x1 x2 x3) : (op x0 (op (op x1 x0) (op (op x2 (op (op (op x3 x1) x2) x2)) x0))) = x2))
  have e22 : ∀ (x0 x1 x3 x4 : M), (op (d1 (op x0 (op (op x1 x0) x4)) x3 x1) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 (op (op x1 x0) h))) (fun (h : M) => ⟨(op (d1 h x3 x1) x0), (e15 x0 x1 h x3)⟩) (op (d1 (op x0 (op (op x1 x0) x4)) x3 x1) x0) x4 (e15 x0 x1 (op x0 (op (op x1 x0) x4)) x3)
  have e23 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 (op (op x1 x0) x2)) x3 x1) x0) = x2 := fun x0 x1 x2 x3 => ((e22 x0 x1 x3 x2) : (op (d1 (op x0 (op (op x1 x0) x2)) x3 x1) x0) = x2)
  have e24 : ∀ (x0 x1 x3 x4 : M), (d1 (op x0 (op (op x1 x0) (op x4 x0))) x3 x1) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (fun (h : M) => ⟨(d1 h x3 x1), (e15 x0 x1 h x3)⟩) (d1 (op x0 (op (op x1 x0) (op x4 x0))) x3 x1) x4 (e15 x0 x1 (op x0 (op (op x1 x0) (op x4 x0))) x3)
  have e25 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op (op x1 x0) (op x2 x0))) x3 x1) = x2 := fun x0 x1 x2 x3 => ((e24 x0 x1 x3 x2) : (d1 (op x0 (op (op x1 x0) (op x2 x0))) x3 x1) = x2)
  have e66 : ∀ (x0 x1 x2 x3 : M), (op (d1 (d1 x0 x1 x2) x3 (op x1 x2)) x0) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d1 h x3 (op x1 x2)) x0)) (e9 x0 x1 x2).symm) : (op (d1 (d1 x0 x1 x2) x3 (op x1 x2)) x0) = (op (d1 (op x0 (op (op (op x1 x2) x0) x0)) x3 (op x1 x2)) x0)).trans ((e23 x0 (op x1 x2) x0 x3) : (op (d1 (op x0 (op (op (op x1 x2) x0) x0)) x3 (op x1 x2)) x0) = x0))
  have e84 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e15 x0 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x0 (op (op x2 x0) (op (d1 x0 x3 x2) x0))) x1 x2)).trans ((e25 x0 x2 (d1 x0 x3 x2) x1) : (d1 (op x0 (op (op x2 x0) (op (d1 x0 x3 x2) x0))) x1 x2) = (d1 x0 x3 x2)))
  have e122 : ∀ (x0 x1 x2 x3 x4 : M), (op (d1 (d1 x0 x1 x2) x3 (op x4 x2)) x0) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op (d1 h x3 (op x4 x2)) x0)) (e84 x0 x4 x2 x1).symm) : (op (d1 (d1 x0 x1 x2) x3 (op x4 x2)) x0) = (op (d1 (d1 x0 x4 x2) x3 (op x4 x2)) x0)).trans ((e66 x0 x4 x2 x3) : (op (d1 (d1 x0 x4 x2) x3 (op x4 x2)) x0) = x0))
  have e220 : ∀ (x0 x1 x2 x3 x4 : M), (op (d1 (d1 x0 x1 x2) x3 x4) x0) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op (d1 (d1 x0 x1 x2) x3 h) x0)) (e23 x2 x0 x4 x0).symm) : (op (d1 (d1 x0 x1 x2) x3 x4) x0) = (op (d1 (d1 x0 x1 x2) x3 (op (d1 (op x2 (op (op x0 x2) x4)) x0 x0) x2)) x0)).trans ((e122 x0 x1 x2 x3 (d1 (op x2 (op (op x0 x2) x4)) x0 x0)) : (op (d1 (d1 x0 x1 x2) x3 (op (d1 (op x2 (op (op x0 x2) x4)) x0 x0) x2)) x0) = x0))
  have e228 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (op x0 (op (op x3 x0) x0)) := fun x0 x1 x2 x3 => (((e15 x0 x3 (d1 x0 x1 x2) x0).symm : (d1 x0 x1 x2) = (op x0 (op (op x3 x0) (op (d1 (d1 x0 x1 x2) x0 x3) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op (op x3 x0) h))) (e220 x0 x1 x2 x0 x3)) : (op x0 (op (op x3 x0) (op (d1 (d1 x0 x1 x2) x0 x3) x0))) = (op x0 (op (op x3 x0) x0))))
  have e259 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (op x0 (op x3 x0)) := fun x0 x1 x2 x3 => (((e228 x0 x1 x2 (d1 (op x0 (op (op x0 x0) x3)) x0 x0)) : (d1 x0 x1 x2) = (op x0 (op (op (d1 (op x0 (op (op x0 x0) x3)) x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (e23 x0 x0 x3 x0)) : (op x0 (op (op (d1 (op x0 (op (op x0 x0) x3)) x0 x0) x0) x0)) = (op x0 (op x3 x0))))
  have e338 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d1 x0 x2 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 h)) (e23 x0 x0 x1 x0).symm) : (op x0 x1) = (op x0 (op (d1 (op x0 (op (op x0 x0) x1)) x0 x0) x0))).trans ((e259 x0 x2 x3 (d1 (op x0 (op (op x0 x0) x1)) x0 x0)).symm : (op x0 (op (d1 (op x0 (op (op x0 x0) x1)) x0 x0) x0)) = (d1 x0 x2 x3)))
  have e372 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = x3 := fun x0 x1 x2 x3 => (((e338 x0 (op (op x0 x0) (op (d1 x3 x0 x0) x0)) x1 x2).symm : (d1 x0 x1 x2) = (op x0 (op (op x0 x0) (op (d1 x3 x0 x0) x0)))).trans ((e15 x0 x0 x3 x0) : (op x0 (op (op x0 x0) (op (d1 x3 x0 x0) x0))) = x3))
  intro ua ub
  exact (e372 ua ua ua ua).symm.trans (e372 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 x1) (op (op x0 (op (op (op x3 x2) x0) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
