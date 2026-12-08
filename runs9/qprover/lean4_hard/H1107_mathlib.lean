import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x0 x2)) x1) (op x0 x2)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x0 x2)) x1) (op x0 x2)) x1) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)) x0) = x1)
  have e16 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op x3 x0)) (op (op x3 x0) x2)) x0) (op (op x3 x0) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) (op h x2)) x0) (op h x2)), (e6 x0 h x2)⟩) (op (op (op (op x0 (op x3 x0)) (op (op x3 x0) x2)) x0) (op (op x3 x0) x2)) x3 (e6 x0 (op x3 x0) x2)
  obtain ⟨d1, e17⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) (op x0 x0)) x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x0 x0)) x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) (op x0 x0)) x1) (op x0 x0)) x1)).trans ((e6 x1 x0 x0) : (op (op (op (op (op x1 x0) (op x0 x0)) x1) (op x0 x0)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) x1) (op (op x0 x1) (op x0 x1)))).trans ((e16 x1 (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) x1) (op (op x0 x1) (op x0 x1))) = x0))
  have e31 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (d1 x1 x2)) x1) x0) x1) x0) = (d1 x1 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (op (op x0 (d1 x1 x2)) x1) x0) h) x0)) (e19 x1 x2).symm) : (op (op (op (op (op x0 (d1 x1 x2)) x1) x0) x1) x0) = (op (op (op (op (op x0 (d1 x1 x2)) x1) x0) (op (d1 x1 x2) x2)) x0)).trans ((congrArg (fun (h : M) => (op (op (op (op (op x0 (d1 x1 x2)) h) x0) (op (d1 x1 x2) x2)) x0)) (e19 x1 x2).symm) : (op (op (op (op (op x0 (d1 x1 x2)) x1) x0) (op (d1 x1 x2) x2)) x0) = (op (op (op (op (op x0 (d1 x1 x2)) (op (d1 x1 x2) x2)) x0) (op (d1 x1 x2) x2)) x0))).trans ((e6 x0 (d1 x1 x2) x2) : (op (op (op (op (op x0 (d1 x1 x2)) (op (d1 x1 x2) x2)) x0) (op (d1 x1 x2) x2)) x0) = (d1 x1 x2)))
  have e34 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)) = (d1 x1 x0) := fun x0 x1 x2 => (((e20 (op (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)) x0).symm : (op (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)) = (d1 (op (op (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e6 x0 x1 x2)) : (d1 (op (op (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)) x0) x0) = (d1 x1 x0)))
  have e62 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (d1 x1 x2)) x1) x0) x1) = (d1 (d1 x1 x2) x0) := fun x0 x1 x2 => (((e20 (op (op (op (op x0 (d1 x1 x2)) x1) x0) x1) x0).symm : (op (op (op (op x0 (d1 x1 x2)) x1) x0) x1) = (d1 (op (op (op (op (op x0 (d1 x1 x2)) x1) x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e31 x0 x1 x2)) : (d1 (op (op (op (op (op x0 (d1 x1 x2)) x1) x0) x1) x0) x0) = (d1 (d1 x1 x2) x0)))
  have e74 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 x2)) x0) = (d1 (d1 x1 x0) (op x1 x2)) := fun x0 x1 x2 => (((e20 (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)).symm : (op (op (op x0 x1) (op x1 x2)) x0) = (d1 (op (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)) (op x1 x2))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e34 x0 x1 x2)) : (d1 (op (op (op (op x0 x1) (op x1 x2)) x0) (op x1 x2)) (op x1 x2)) = (d1 (d1 x1 x0) (op x1 x2))))
  have e98 : ∀ (x0 x1 x2 : M), (op (op (op x0 (d1 x1 x2)) x1) x0) = (d1 (d1 (d1 x1 x2) x0) x1) := fun x0 x1 x2 => (((e20 (op (op (op x0 (d1 x1 x2)) x1) x0) x1).symm : (op (op (op x0 (d1 x1 x2)) x1) x0) = (d1 (op (op (op (op x0 (d1 x1 x2)) x1) x0) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e62 x0 x1 x2)) : (d1 (op (op (op (op x0 (d1 x1 x2)) x1) x0) x1) x1) = (d1 (d1 (d1 x1 x2) x0) x1)))
  have e111 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 x0 x1) (op x0 x2)) x1) = (op (op x1 x0) (op x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e74 x1 x0 x2).symm) : (d1 (d1 (d1 x0 x1) (op x0 x2)) x1) = (d1 (op (op (op x1 x0) (op x0 x2)) x1) x1)).trans ((e20 (op (op x1 x0) (op x0 x2)) x1) : (d1 (op (op (op x1 x0) (op x0 x2)) x1) x1) = (op (op x1 x0) (op x0 x2))))
  have e126 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 x1) x2) x0) x2) = (op (op x2 (d1 x0 x1)) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e98 x2 x0 x1).symm) : (d1 (d1 (d1 (d1 x0 x1) x2) x0) x2) = (d1 (op (op (op x2 (d1 x0 x1)) x0) x2) x2)).trans ((e20 (op (op x2 (d1 x0 x1)) x0) x2) : (d1 (op (op (op x2 (d1 x0 x1)) x0) x2) x2) = (op (op x2 (d1 x0 x1)) x0)))
  have e146 : ∀ (x0 x1 : M), (op (op (op x0 x1) (d1 x0 x0)) x0) = (op x0 x0) := fun x0 x1 => ((((e126 x0 x0 (op x0 x1)).symm : (op (op (op x0 x1) (d1 x0 x0)) x0) = (d1 (d1 (d1 (d1 x0 x0) (op x0 x1)) x0) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e111 x0 x0 x1)) : (d1 (d1 (d1 (d1 x0 x0) (op x0 x1)) x0) (op x0 x1)) = (d1 (op (op x0 x0) (op x0 x1)) (op x0 x1)))).trans ((e20 (op x0 x0) (op x0 x1)) : (d1 (op (op x0 x0) (op x0 x1)) (op x0 x1)) = (op x0 x0)))
  have e152 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 x0 x0)) = x0 := fun x0 x1 => ((((e20 (op (op x0 x1) (d1 x0 x0)) x0).symm : (op (op x0 x1) (d1 x0 x0)) = (d1 (op (op (op x0 x1) (d1 x0 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e146 x0 x1)) : (d1 (op (op (op x0 x1) (d1 x0 x0)) x0) x0) = (d1 (op x0 x0) x0))).trans ((e20 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e160 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x0 (d1 x0 x0)) := fun x0 x1 => (((e20 (op x0 x1) (d1 x0 x0)).symm : (op x0 x1) = (d1 (op (op x0 x1) (d1 x0 x0)) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (d1 x0 x0))) (e152 x0 x1)) : (d1 (op (op x0 x1) (d1 x0 x0)) (d1 x0 x0)) = (d1 x0 (d1 x0 x0))))
  have e168 : ∀ (x0 x1 : M), (d1 (d1 x0 (d1 x0 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e160 x0 x1).symm) : (d1 (d1 x0 (d1 x0 x0)) x1) = (d1 (op x0 x1) x1)).trans ((e20 x0 x1) : (d1 (op x0 x1) x1) = x0))
  obtain ⟨d2, e181⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 x0 (d1 x0 x0)) := ⟨fun x0 => (d1 x0 (d1 x0 x0)), fun x0 => rfl⟩
  have e182 : ∀ (x0 : M), (d1 x0 (d1 x0 x0)) = (d2 x0) := fun x0 => ((e181 x0).symm : (d1 x0 (d1 x0 x0)) = (d2 x0))
  have e183 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e181 x0)) : (d1 (d2 x0) x1) = (d1 (d1 x0 (d1 x0 x0)) x1)).trans ((e168 x0 x1) : (d1 (d1 x0 (d1 x0 x0)) x1) = x0))
  have e199 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e183 x0 x1).symm) : (op x0 x1) = (op (d1 (d2 x0) x1) x1)).trans ((e19 (d2 x0) x1) : (op (d1 (d2 x0) x1) x1) = (d2 x0)))
  have e207 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e183 x0 (d1 (d2 x0) (d2 x0))).symm) : (d1 x0 x1) = (d1 (d1 (d2 x0) (d1 (d2 x0) (d2 x0))) x1)).trans ((e168 (d2 x0) x1) : (d1 (d1 (d2 x0) (d1 (d2 x0) (d2 x0))) x1) = (d2 x0)))
  have e216 : ∀ (x0 x1 : M), (op (op (op x0 (d2 x1)) x1) x0) = (d1 x1 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op (op x0 h) x1) x0)) (e182 x1).symm) : (op (op (op x0 (d2 x1)) x1) x0) = (op (op (op x0 (d1 x1 (d1 x1 x1))) x1) x0)).trans ((e98 x0 x1 (d1 x1 x1)) : (op (op (op x0 (d1 x1 (d1 x1 x1))) x1) x0) = (d1 (d1 (d1 x1 (d1 x1 x1)) x0) x1))).trans ((congrArg (fun (h : M) => (d1 (d1 h x0) x1)) (e182 x1)) : (d1 (d1 (d1 x1 (d1 x1 x1)) x0) x1) = (d1 (d1 (d2 x1) x0) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e183 x1 x0)) : (d1 (d1 (d2 x1) x0) x1) = (d1 x1 x1)))
  have e220 : ∀ (x0 : M), (d2 (d2 x0)) = x0 := fun x0 => (((e182 (d2 x0)).symm : (d2 (d2 x0)) = (d1 (d2 x0) (d1 (d2 x0) (d2 x0)))).trans ((e183 x0 (d1 (d2 x0) (d2 x0))) : (d1 (d2 x0) (d1 (d2 x0) (d2 x0))) = x0))
  have e226 : ∀ (x0 x1 : M), (d2 x0) = (d2 x1) := fun x0 x1 => (((((((e199 x0 x0).symm : (d2 x0) = (op x0 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e220 x0).symm) : (op x0 x0) = (op (d2 (d2 x0)) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e199 (d2 x0) x1).symm) : (op (d2 (d2 x0)) x0) = (op (op (d2 x0) x1) x0))).trans ((congrArg (fun (h : M) => (op (op h x1) x0)) (e199 x0 (d2 x1)).symm) : (op (op (d2 x0) x1) x0) = (op (op (op x0 (d2 x1)) x1) x0))).trans ((e216 x0 x1) : (op (op (op x0 (d2 x1)) x1) x0) = (d1 x1 x1))).trans ((e207 x1 x1) : (d1 x1 x1) = (d2 x1)))
  have e227 : ∀ (x0 x1 : M), (d2 x0) = x1 := fun x0 x1 => (((e226 (d2 x1) x0).symm : (d2 x0) = (d2 (d2 x1))).trans ((e220 x1) : (d2 (d2 x1)) = x1))
  intro ua ub
  exact (e227 ua ua).symm.trans (e227 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x0) (op x1 (op (op x2 x0) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x0) (op x1 (op (op x2 x0) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
