import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) x2) (op (op x0 (op (op x3 x2) x2)) x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) x2) (op (op x0 (op (op x3 x2) x2)) x2)) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x1) (op (op x2 (op (op x3 x1) x1)) x1)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x1) x1) (op (op x2 (op (op x3 x1) x1)) x1)) = x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) x2)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x2)), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e10 x0 x1 x2).symm : (op x0 (op (op x1 x2) x2)) = (d1 x0 x1 x2))
  have e18 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x1) (op (d1 x2 x3 x1) x1)) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x1) (op h x1))) (e11 x2 x3 x1).symm) : (op (op (op x0 x1) x1) (op (d1 x2 x3 x1) x1)) = (op (op (op x0 x1) x1) (op (op x2 (op (op x3 x1) x1)) x1))).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 x1) x1) (op (op x2 (op (op x3 x1) x1)) x1)) = x2))
  have e19 : ∀ (x0 x1 x3 x4 : M), (op (d1 (op (op (op x0 x1) x1) x4) x3 x1) x1) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 x1) x1) h)) (fun (h : M) => ⟨(op (d1 h x3 x1) x1), (e18 x0 x1 h x3)⟩) (op (d1 (op (op (op x0 x1) x1) x4) x3 x1) x1) x4 (e18 x0 x1 (op (op (op x0 x1) x1) x4) x3)
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => ((e20 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d2 x0 x1))
  have e22 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (d2 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x1) h)) (e20 x2 x1)) : (op (op (op x0 x1) x1) (d2 x2 x1)) = (op (op (op x0 x1) x1) (op (d1 x2 x2 x1) x1))).trans ((e18 x0 x1 x2 x2) : (op (op (op x0 x1) x1) (op (d1 x2 x2 x1) x1)) = x2))
  have e24 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op (op (op x0 x1) x1) x2) x3 x1) x1) = x2 := fun x0 x1 x2 x3 => ((e19 x0 x1 x3 x2) : (op (d1 (op (op (op x0 x1) x1) x2) x3 x1) x1) = x2)
  have e94 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d2 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (d2 x2 x1))) (e24 x0 x1 x0 x0).symm) : (op (op x0 x1) (d2 x2 x1)) = (op (op (op (d1 (op (op (op x0 x1) x1) x0) x0 x1) x1) x1) (d2 x2 x1))).trans ((e22 (d1 (op (op (op x0 x1) x1) x0) x0 x1) x1 x2) : (op (op (op (d1 (op (op (op x0 x1) x1) x0) x0 x1) x1) x1) (d2 x2 x1)) = x2))
  obtain ⟨d6, e126⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e127 : ∀ (x0 x1 : M), (d2 x0 x1) = (d6 x0 x1) := fun x0 x1 => (((e21 x0 x1).symm : (d2 x0 x1) = (op (d1 x0 x0 x1) x1)).trans ((e126 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d6 x0 x1)))
  have e155 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d6 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e127 x2 x1).symm) : (op (op x0 x1) (d6 x2 x1)) = (op (op x0 x1) (d2 x2 x1))).trans ((e94 x0 x1 x2) : (op (op x0 x1) (d2 x2 x1)) = x2))
  have e165 : ∀ (x0 x1 x2 : M), (op x0 (d6 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d6 x1 x2))) (e24 x0 x2 x0 x0).symm) : (op x0 (d6 x1 x2)) = (op (op (d1 (op (op (op x0 x2) x2) x0) x0 x2) x2) (d6 x1 x2))).trans ((e155 (d1 (op (op (op x0 x2) x2) x0) x0 x2) x2 x1) : (op (op (d1 (op (op (op x0 x2) x2) x0) x0 x2) x2) (d6 x1 x2)) = x1))
  have e182 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e165 (d1 x1 x0 (d6 x0 x0)) x0 x0).symm) : (op x0 x0) = (op x0 (op (d1 x1 x0 (d6 x0 x0)) (d6 x0 x0)))).trans ((congrArg (fun (h : M) => (op h (op (d1 x1 x0 (d6 x0 x0)) (d6 x0 x0)))) (e165 (op x0 (d6 x0 x0)) x0 x0).symm) : (op x0 (op (d1 x1 x0 (d6 x0 x0)) (d6 x0 x0))) = (op (op (op x0 (d6 x0 x0)) (d6 x0 x0)) (op (d1 x1 x0 (d6 x0 x0)) (d6 x0 x0))))).trans ((e18 x0 (d6 x0 x0) x1 x0) : (op (op (op x0 (d6 x0 x0)) (d6 x0 x0)) (op (d1 x1 x0 (d6 x0 x0)) (d6 x0 x0))) = x1))
  intro ua ub
  exact (e182 ua ua).symm.trans (e182 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) x2) (op (op x0 (op (op x3 x2) x2)) x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
