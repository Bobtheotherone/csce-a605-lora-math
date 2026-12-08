import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x0 x1) (op (op x1 x2) (op x2 x3))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x0 x1) (op (op x1 x2) (op x2 x3))) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x0) (op (op x0 x2) (op x2 x3))) x1)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op (op (op x1 x0) (op (op x0 x2) (op x2 x3))) x1)) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x0 x1) (op (op x1 x0) (op x0 x0))) x0)) := ⟨fun x0 x1 => (op x1 (op (op (op x0 x1) (op (op x1 x0) (op x0 x0))) x0)), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op (op x1 x0) (op x0 x0))) x0)) x1)).trans ((e4 x1 x0 x0 x0) : (op (op x1 (op (op (op x0 x1) (op (op x1 x0) (op x0 x0))) x0)) x1) = x0))
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) (op (op x1 x0) (op x0 x0))) x0) := ⟨fun x0 x1 => (op (op (op x0 x1) (op (op x1 x0) (op x0 x0))) x0), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e14 x1 x0)) : (op (op x0 (d2 x1 x0)) x0) = (op (op x0 (op (op (op x1 x0) (op (op x0 x1) (op x1 x1))) x1)) x0)).trans ((e4 x0 x1 x1 x1) : (op (op x0 (op (op (op x1 x0) (op (op x0 x1) (op x1 x1))) x1)) x0) = x1))
  have e26 : ∀ (x0 x2 : M), (op x0 (d2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d2 h x0)), (e16 x0 h)⟩) (op x0 (d2 (op x2 x0) x0)) x2 (e16 x0 (op x2 x0))
  have e27 : ∀ (x0 x1 : M), (op x0 (d2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e26 x0 x1) : (op x0 (d2 (op x1 x0) x0)) = x1)
  have e41 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x0) (op (op x0 x2) x3)) x1)) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op (op (op x1 x0) (op (op x0 x2) h)) x1)) x0)) (e27 x2 x3).symm) : (op (op x0 (op (op (op x1 x0) (op (op x0 x2) x3)) x1)) x0) = (op (op x0 (op (op (op x1 x0) (op (op x0 x2) (op x2 (d2 (op x3 x2) x2)))) x1)) x0)).trans ((e4 x0 x1 x2 (d2 (op x3 x2) x2)) : (op (op x0 (op (op (op x1 x0) (op (op x0 x2) (op x2 (d2 (op x3 x2) x2)))) x1)) x0) = x1))
  have e117 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op (op x1 x0) h) x1)) x0)) (e41 x0 x2 x0 x0).symm) : (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = (op (op x0 (op (op (op x1 x0) (op (op x0 (op (op (op x2 x0) (op (op x0 x0) x0)) x2)) x0)) x1)) x0)).trans ((e41 x0 x1 (op (op (op x2 x0) (op (op x0 x0) x0)) x2) x0) : (op (op x0 (op (op (op x1 x0) (op (op x0 (op (op (op x2 x0) (op (op x0 x0) x0)) x2)) x0)) x1)) x0) = x1))
  have e118 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op x3 x0) x0) x2) (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op (op h x0) x2) h)), (e117 x0 h x2)⟩) (op x0 (op (op (op (op x3 x0) x0) x2) (op x3 x0))) x3 (e117 x0 (op x3 x0) x2)
  have e119 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x1 x0) x0) x2) (op x1 x0))) = x1 := fun x0 x1 x2 => ((e118 x0 x2 x1) : (op x0 (op (op (op (op x1 x0) x0) x2) (op x1 x0))) = x1)
  have e147 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (e119 (op x2 x0) x1 x0).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (op (op x2 x0) (op (op (op (op x1 (op x2 x0)) (op x2 x0)) x0) (op x1 (op x2 x0)))) x2)) x0)).trans ((e117 x0 x2 (op (op (op (op x1 (op x2 x0)) (op x2 x0)) x0) (op x1 (op x2 x0)))) : (op (op x0 (op (op (op x2 x0) (op (op (op (op x1 (op x2 x0)) (op x2 x0)) x0) (op x1 (op x2 x0)))) x2)) x0) = x2))
  have e155 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e10 x1 x2).symm) : (op (op x0 x1) x0) = (op (op x0 (op (d1 x1 x2) x2)) x0)).trans ((e147 x0 (d1 x1 x2) x2) : (op (op x0 (op (d1 x1 x2) x2)) x0) = x2))
  intro ua ub
  exact (e155 ua ua ua).symm.trans (e155 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x0 x1) (op (op x1 x2) (op x2 x3))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
