import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 (op x0 x1))) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 (op x0 x1))) (op x1 x1)))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) (op x0 x0)))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op x1 (op x0 x2))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (op x0 x2))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 x2))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op x1 (op x0 x2))) = (d1 x0 x1 x2))
  have e29 : ∀ (x0 x1 x2 : M), (op x0 (d1 x0 (d1 x1 x2 x0) x0)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 h)) (e9 x0 (d1 x1 x2 x0) x0).symm) : (op x0 (d1 x0 (d1 x1 x2 x0) x0)) = (op x0 (op x0 (op (d1 x1 x2 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op h (op x0 x0))))) (e9 x1 x2 x0).symm) : (op x0 (op x0 (op (d1 x1 x2 x0) (op x0 x0)))) = (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) (op x0 x0)))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op x1 (op x2 (op x1 x0))) (op x0 x0)))) = x1))
  have e30 : ∀ (x0 x2 x3 : M), (d1 x0 (d1 (op x0 x3) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 x0 (d1 h x2 x0) x0), (e29 x0 h x2)⟩) (d1 x0 (d1 (op x0 x3) x2 x0) x0) x3 (e29 x0 (op x0 x3) x2)
  obtain ⟨d2, e31⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x1 (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (d1 x1 (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e32 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x1 x0) x0) = (d2 x1 x0) := fun x0 x1 => ((e31 x1 x0).symm : (d1 x0 (d1 x1 x1 x0) x0) = (d2 x1 x0))
  have e33 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e31 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (d1 x0 (d1 x1 x1 x0) x0))).trans ((e29 x0 x1 x1) : (op x0 (d1 x0 (d1 x1 x1 x0) x0)) = x1))
  have e35 : ∀ (x0 x1 x2 : M), (d1 x0 (d1 (op x0 x1) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e30 x0 x2 x1) : (d1 x0 (d1 (op x0 x1) x2 x0) x0) = x1)
  have e64 : ∀ (x0 x1 : M), (op x0 (d1 x0 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d1 x0 h x0))) (e35 x0 x1 x0).symm) : (op x0 (d1 x0 x1 x0)) = (op x0 (d1 x0 (d1 x0 (d1 (op x0 x1) x0 x0) x0) x0))).trans ((e29 x0 x0 (d1 (op x0 x1) x0 x0)) : (op x0 (d1 x0 (d1 x0 (d1 (op x0 x1) x0 x0) x0) x0)) = x0))
  have e78 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e33 x1 x0).symm : x0 = (op x1 (d2 x0 x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e32 x1 x0).symm) : (op x1 (d2 x0 x1)) = (op x1 (d1 x1 (d1 x0 x0 x1) x1)))).trans ((e64 x1 (d1 x0 x0 x1)) : (op x1 (d1 x1 (d1 x0 x0 x1) x1)) = x1))
  intro ua ub
  exact (e78 ua ua).symm.trans (e78 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 (op x0 x1))) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
