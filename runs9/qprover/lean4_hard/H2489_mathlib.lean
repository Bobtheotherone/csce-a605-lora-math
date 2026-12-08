import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x0) x2)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x0) x2)) (op x1 x0)) x1) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) x2)) (op x0 x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x1) x2)) (op x0 x1)) x0) = x1)
  have e16 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op x3 x0) (op x3 x0)) x2)) (op x0 (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h h) x2)) (op x0 h)), (e6 x0 h x2)⟩) (op (op x0 (op (op (op x3 x0) (op x3 x0)) x2)) (op x0 (op x3 x0))) x3 (e6 x0 (op x3 x0) x2)
  obtain ⟨d1, e17⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 x0) x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op x1 (op x0 x1)))).trans ((e16 x1 (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op x1 (op x0 x1))) = x0))
  have e32 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x1) x2)) (op x0 x1)) = (d1 x1 x0) := fun x0 x1 x2 => (((e20 (op (op x0 (op (op x1 x1) x2)) (op x0 x1)) x0).symm : (op (op x0 (op (op x1 x1) x2)) (op x0 x1)) = (d1 (op (op (op x0 (op (op x1 x1) x2)) (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e6 x0 x1 x2)) : (d1 (op (op (op x0 (op (op x1 x1) x2)) (op x0 x1)) x0) x0) = (d1 x1 x0)))
  have e62 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x1) x2)) = (d1 (d1 x1 x0) (op x0 x1)) := fun x0 x1 x2 => (((e20 (op x0 (op (op x1 x1) x2)) (op x0 x1)).symm : (op x0 (op (op x1 x1) x2)) = (d1 (op (op x0 (op (op x1 x1) x2)) (op x0 x1)) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e32 x0 x1 x2)) : (d1 (op (op x0 (op (op x1 x1) x2)) (op x0 x1)) (op x0 x1)) = (d1 (d1 x1 x0) (op x0 x1))))
  obtain ⟨d2, e94⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 x1 x0) (op x0 x1)) := ⟨fun x0 x1 => (d1 (d1 x1 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e95 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e94 x1 x0).symm : (d1 (d1 x0 x1) (op x1 x0)) = (d2 x1 x0))
  have e130 : ∀ (x0 x1 : M), (d1 x0 (op x1 (op x0 x1))) = (d2 x1 (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 (op x0 x1)))) (e20 x0 x1).symm) : (d1 x0 (op x1 (op x0 x1))) = (d1 (d1 (op x0 x1) x1) (op x1 (op x0 x1)))).trans ((e95 (op x0 x1) x1) : (d1 (d1 (op x0 x1) x1) (op x1 (op x0 x1))) = (d2 x1 (op x0 x1))))
  have e191 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x1) x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((e62 x0 x1 x2) : (op x0 (op (op x1 x1) x2)) = (d1 (d1 x1 x0) (op x0 x1))).trans ((e95 x1 x0) : (d1 (d1 x1 x0) (op x0 x1)) = (d2 x0 x1)))
  have e194 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op (op x1 x1) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x1) x2))) (e191 x0 x1 x2).symm) : (d1 (d2 x0 x1) (op (op x1 x1) x2)) = (d1 (op x0 (op (op x1 x1) x2)) (op (op x1 x1) x2))).trans ((e20 x0 (op (op x1 x1) x2)) : (d1 (op x0 (op (op x1 x1) x2)) (op (op x1 x1) x2)) = x0))
  have e208 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x1) x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e191 (op x1 x1) x2 x0).symm) : (op x0 (d2 (op x1 x1) x2)) = (op x0 (op (op x1 x1) (op (op x2 x2) x0)))).trans ((e191 x0 x1 (op (op x2 x2) x0)) : (op x0 (op (op x1 x1) (op (op x2 x2) x0))) = (d2 x0 x1)))
  have e219 : ∀ (x0 x1 : M), (d2 (op x0 x0) (op (d2 x1 x0) (op x0 x0))) = x1 := fun x0 x1 => (((e130 (d2 x1 x0) (op x0 x0)).symm : (d2 (op x0 x0) (op (d2 x1 x0) (op x0 x0))) = (d1 (d2 x1 x0) (op (op x0 x0) (op (d2 x1 x0) (op x0 x0))))).trans ((e194 x1 x0 (op (d2 x1 x0) (op x0 x0))) : (d1 (d2 x1 x0) (op (op x0 x0) (op (d2 x1 x0) (op x0 x0)))) = x1))
  obtain ⟨d4, e299⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d2 x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (d2 x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e301 : ∀ (x0 x1 : M), (d2 (op x0 x0) (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 x0) h)) (e299 x1 x0)) : (d2 (op x0 x0) (d4 x1 x0)) = (d2 (op x0 x0) (op (d2 x1 x0) (op x0 x0)))).trans ((e219 x0 x1) : (d2 (op x0 x0) (op (d2 x1 x0) (op x0 x0))) = x1))
  have e309 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e219 x2 x1).symm) : (op x0 x1) = (op x0 (d2 (op x2 x2) (op (d2 x1 x2) (op x2 x2))))).trans ((e208 x0 x2 (op (d2 x1 x2) (op x2 x2))) : (op x0 (d2 (op x2 x2) (op (d2 x1 x2) (op x2 x2)))) = (d2 x0 x2)))
  have e365 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x1) = x2 := fun x0 x1 x2 => (((e309 (op x0 x0) x1 (d4 x2 x0)) : (op (op x0 x0) x1) = (d2 (op x0 x0) (d4 x2 x0))).trans ((e301 x0 x2) : (d2 (op x0 x0) (d4 x2 x0)) = x2))
  intro ua ub
  exact (e365 ua ua ua).symm.trans (e365 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x0) x2)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
