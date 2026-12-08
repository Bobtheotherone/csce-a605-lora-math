import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op (op x0 x1) (op (op x0 x2) (op x2 x3)))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op (op x0 x1) (op (op x0 x2) (op x2 x3)))) x2) := e0
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (op x1 x0) (op (op x1 x2) (op x2 x3)))) x2) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 x1) (op (op x1 x0) (op (op x1 x2) (op x2 x3)))) x2) = x1)
  have e11 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x4 x2)) (op (op (op x4 x2) x0) (op (op (op x4 x2) x2) (op x2 x3)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op x0 h) (op (op h x0) (op (op h x2) (op x2 x3)))), (e6 x0 h x2 x3)⟩) (op (op x0 (op x4 x2)) (op (op (op x4 x2) x0) (op (op (op x4 x2) x2) (op x2 x3)))) x4 (e6 x0 (op x4 x2) x2 x3)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op (op x0 x0) (op (op x0 x1) (op x1 x0)))) := ⟨fun x0 x1 => (op (op x0 x0) (op (op x0 x0) (op (op x0 x1) (op x1 x0)))), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op x0 x0) (op (op x0 x1) (op x1 x0)))) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op (op x0 x0) (op (op x0 x0) (op (op x0 x1) (op x1 x0)))) = (d1 x0 x1))
  have e14 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e12 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x0 x0) (op (op x0 x0) (op (op x0 x1) (op x1 x0)))) x1)).trans ((e6 x0 x0 x1 x0) : (op (op (op x0 x0) (op (op x0 x0) (op (op x0 x1) (op x1 x0)))) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e12 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x0 x1) (op x0 x1)) (op (op (op x0 x1) (op x0 x1)) (op (op (op x0 x1) x1) (op x1 (op x0 x1)))))).trans ((e11 (op x0 x1) x1 (op x0 x1) x0) : (op (op (op x0 x1) (op x0 x1)) (op (op (op x0 x1) (op x0 x1)) (op (op (op x0 x1) x1) (op x1 (op x0 x1))))) = x0))
  have e20 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 (d1 x0 x1)) (op (op x1 x2) (op x2 x3)))) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op (op x1 (d1 x0 x1)) (op (op x1 x2) (op x2 x3)))) x2)) (e14 x0 x1).symm) : (op (op x0 (op (op x1 (d1 x0 x1)) (op (op x1 x2) (op x2 x3)))) x2) = (op (op (op (d1 x0 x1) x1) (op (op x1 (d1 x0 x1)) (op (op x1 x2) (op x2 x3)))) x2)).trans ((e6 (d1 x0 x1) x1 x2 x3) : (op (op (op (d1 x0 x1) x1) (op (op x1 (d1 x0 x1)) (op (op x1 x2) (op x2 x3)))) x2) = x1))
  obtain ⟨d2, e45⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x0 (d1 x1 x0)) (op (op x0 x2) (op x2 x0))) := ⟨fun x0 x1 x2 => (op (op x0 (d1 x1 x0)) (op (op x0 x2) (op x2 x0))), fun x0 x1 x2 => rfl⟩
  have e47 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e45 x1 x0 x2)) : (op (op x0 (d2 x1 x0 x2)) x2) = (op (op x0 (op (op x1 (d1 x0 x1)) (op (op x1 x2) (op x2 x1)))) x2)).trans ((e20 x0 x1 x2 x1) : (op (op x0 (op (op x1 (d1 x0 x1)) (op (op x1 x2) (op x2 x1)))) x2) = x1))
  have e60 : ∀ (x0 x2 x3 : M), (op x0 (d2 (op x3 x2) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (d2 h x0 x2)), (e47 x0 h x2)⟩) (op x0 (d2 (op x3 x2) x0 x2)) x3 (e47 x0 (op x3 x2) x2)
  have e61 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x2) x0 x2)) = x1 := fun x0 x1 x2 => ((e60 x0 x2 x1) : (op x0 (d2 (op x1 x2) x0 x2)) = x1)
  have e91 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (op x1 x0) (op (op x1 x2) x3))) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op (op x1 x0) (op (op x1 x2) h))) x2)) (e61 x2 x3 x0).symm) : (op (op (op x0 x1) (op (op x1 x0) (op (op x1 x2) x3))) x2) = (op (op (op x0 x1) (op (op x1 x0) (op (op x1 x2) (op x2 (d2 (op x3 x0) x2 x0))))) x2)).trans ((e6 x0 x1 x2 (d2 (op x3 x0) x2 x0)) : (op (op (op x0 x1) (op (op x1 x0) (op (op x1 x2) (op x2 (d2 (op x3 x0) x2 x0))))) x2) = x1))
  have e92 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x2 x1))) (e61 x2 x0 x1).symm) : (d1 x0 (d2 (op x0 x1) x2 x1)) = (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1))).trans ((e15 x2 (d2 (op x0 x1) x2 x1)) : (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1)) = x2))
  obtain ⟨d3, e128⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e130 : ∀ (x0 x1 : M), (d1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e128 x1 x0)) : (d1 x0 (d3 x1 x0)) = (d1 x0 (d2 (op x0 x1) x1 x1))).trans ((e92 x0 x1 x1) : (d1 x0 (d2 (op x0 x1) x1 x1)) = x1))
  have e237 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d1 x0 x1)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e13 x0 x1).symm) : (op (op (op x0 x0) (d1 x0 x1)) x0) = (op (op (op x0 x0) (op (op x0 x0) (op (op x0 x0) (op (op x0 x1) (op x1 x0))))) x0)).trans ((e91 x0 x0 x0 (op (op x0 x1) (op x1 x0))) : (op (op (op x0 x0) (op (op x0 x0) (op (op x0 x0) (op (op x0 x1) (op x1 x0))))) x0) = x0))
  have e278 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e130 x0 x1).symm) : (op (op (op x0 x0) x1) x0) = (op (op (op x0 x0) (d1 x0 (d3 x1 x0))) x0)).trans ((e237 x0 (d3 x1 x0)) : (op (op (op x0 x0) (d1 x0 (d3 x1 x0))) x0) = x0))
  have e298 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e20 (op x1 x1) x0 x1 x0).symm : x0 = (op (op (op x1 x1) (op (op x0 (d1 (op x1 x1) x0)) (op (op x0 x1) (op x1 x0)))) x1)).trans ((e278 x1 (op (op x0 (d1 (op x1 x1) x0)) (op (op x0 x1) (op x1 x0)))) : (op (op (op x1 x1) (op (op x0 (d1 (op x1 x1) x0)) (op (op x0 x1) (op x1 x0)))) x1) = x1))
  intro ua ub
  exact (e298 ua ua).symm.trans (e298 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op (op x0 x1) (op (op x0 x2) (op x2 x3)))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
