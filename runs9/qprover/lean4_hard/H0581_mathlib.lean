import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x1 (op x0 (op x0 x2))) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x1 (op x0 (op x0 x2))) x1)))) := e0
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x1 (op x1 x2))) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x1 (op x1 x2))) x0)))) = x1)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) (op (op x1 (op x0 (op x0 x0))) x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op (op x1 (op x0 (op x0 x0))) x1))), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x1 (op x1 x1))) x0))))).trans ((e8 x0 x1 x1) : (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x1 (op x1 x1))) x0)))) = x1))
  have e67 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op (op x0 h) x0))))) (e8 x1 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) (op (op x0 x2) x0)))) = (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x1 (op x1 (op (op x2 x1) (op (op x1 (op x2 (op x2 x0))) x1))))) x0))))).trans ((e8 x0 x1 (op (op x2 x1) (op (op x1 (op x2 (op x2 x0))) x1))) : (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x1 (op x1 (op (op x2 x1) (op (op x1 (op x2 (op x2 x0))) x1))))) x0)))) = x1))
  have e160 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 (op x3 (op (op x0 x2) x0)))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h (op (op x0 x2) x0))))) (fun (h : M) => ⟨(op h x0), (e67 x0 h x2)⟩) (op (op x0 (op x0 (op x3 (op (op x0 x2) x0)))) x0) x3 (e67 x0 (op x0 (op x0 (op x3 (op (op x0 x2) x0)))) x2)
  have e161 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x1 (op (op x0 x2) x0)))) x0) = x1 := fun x0 x1 x2 => ((e160 x0 x2 x1) : (op (op x0 (op x0 (op x1 (op (op x0 x2) x0)))) x0) = x1)
  have e242 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (e161 x0 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) x2))) = (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x0 (op x2 (op (op x0 x0) x0)))) x0))))).trans ((e67 x0 x1 (op x0 (op x2 (op (op x0 x0) x0)))) : (op x0 (op x0 (op (op x1 x0) (op (op x0 (op x0 (op x2 (op (op x0 x0) x0)))) x0)))) = x1))
  have e258 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e43 (op x2 x0) x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x2 x0) (d1 x1 (op x2 x0)))))).trans ((e242 x0 x2 (d1 x1 (op x2 x0))) : (op x0 (op x0 (op (op x2 x0) (d1 x1 (op x2 x0))))) = x2))
  intro ua ub
  exact (e258 ua ua ua).symm.trans (e258 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op (op (op x2 x0) x0) x1)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op (op (op x2 x0) x0) x1)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
