import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x1))) := e0
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 x0)) (op (op x2 (op x0 x3)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x0 (op x1 x0)) (op (op x2 (op x0 x3)) x0))) = x1)
  have e36 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op x0 x4) x0)) (op (op x2 (op x0 x3)) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 (op h x0)) (op (op x2 (op x0 x3)) x0)), (e8 x0 h x2 x3)⟩) (op (op x0 (op (op x0 x4) x0)) (op (op x2 (op x0 x3)) x0)) x4 (e8 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e37⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 x1)) (op (op x0 (op x1 x0)) x1)) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) (op (op x0 (op x1 x0)) x1)), fun x0 x1 => rfl⟩
  have e39 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e37 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x0 (op x1 x0)) (op (op x1 (op x0 x1)) x0)))).trans ((e8 x0 x1 x1 x1) : (op x0 (op (op x0 (op x1 x0)) (op (op x1 (op x0 x1)) x0))) = x1))
  have e41 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x0 x1) x0)) (op (op x2 (op x0 x3)) x0)) = x1 := fun x0 x1 x2 x3 => ((e36 x0 x2 x3 x1) : (op (op x0 (op (op x0 x1) x0)) (op (op x2 (op x0 x3)) x0)) = x1)
  have e42 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op x0 (op x4 (op (op x2 (op x0 x3)) x0))) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op h (op (op x2 (op x0 x3)) x0)))) (fun (h : M) => ⟨(op x0 (op h x0)), (e8 x0 h x2 x3)⟩) (op x0 (op (op x0 (op x4 (op (op x2 (op x0 x3)) x0))) x0)) x4 (e8 x0 (op x0 (op x4 (op (op x2 (op x0 x3)) x0))) x2 x3)
  have e43 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 (op (op x2 (op x0 x3)) x0))) x0)) = x1 := fun x0 x1 x2 x3 => ((e42 x0 x2 x3 x1) : (op x0 (op (op x0 (op x1 (op (op x2 (op x0 x3)) x0))) x0)) = x1)
  have e134 : ∀ (x0 : M), (op x0 (op (op x0 x0) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 (op (op x0 h) x0))) (e43 x0 x0 x0 x0).symm) : (op x0 (op (op x0 x0) x0)) = (op x0 (op (op x0 (op x0 (op (op x0 (op x0 (op (op x0 (op x0 x0)) x0))) x0))) x0))).trans ((e43 x0 x0 x0 (op (op x0 (op x0 x0)) x0)) : (op x0 (op (op x0 (op x0 (op (op x0 (op x0 (op (op x0 (op x0 x0)) x0))) x0))) x0)) = x0))
  have e147 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x2)) x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 (op x0 x2)) x0))) (e134 x0).symm) : (op x0 (op (op x1 (op x0 x2)) x0)) = (op (op x0 (op (op x0 x0) x0)) (op (op x1 (op x0 x2)) x0))).trans ((e41 x0 x0 x1 x2) : (op (op x0 (op (op x0 x0) x0)) (op (op x1 (op x0 x2)) x0)) = x0))
  have e185 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((e41 x0 (op x0 x1) x0 x0).symm : (op x0 x1) = (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op x0 (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (op h (op (op x0 (op x0 x0)) x0))) (e147 x0 x0 x1)) : (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op x0 (op x0 x0)) x0)) = (op x0 (op (op x0 (op x0 x0)) x0)))).trans ((e147 x0 x0 x0) : (op x0 (op (op x0 (op x0 x0)) x0)) = x0))
  have e195 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e185 x0 (d1 x1 x0)).symm : x0 = (op x0 (d1 x1 x0))).trans ((e39 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e195 ua ua).symm.trans (e195 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x2 (op x1 x3)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
