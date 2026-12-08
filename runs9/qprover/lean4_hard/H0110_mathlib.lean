import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x1 (op x2 (op x1 x1))))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x1 (op x2 (op x1 x1))))) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) x2)) x0) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op x0 (op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) h)), (e2 x0 x1 h)⟩) (op x0 (op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) (op x3 x0))) x3 (e2 x0 x1 (op x3 x0))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) (op x2 x0))) = x2 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (op x0 (op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) (op x2 x0))) = x2)
  have e9 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) (op (op x0 x3) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) h), (e2 x0 x1 h)⟩) (op (op x0 (op x0 (op x0 (op x1 (op x0 x0))))) (op (op x0 x3) x0)) x3 (e2 x0 x1 (op (op x0 x3) x0))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 (op x1 (op x0 (op x1 x1))))) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x1 (op x0 (op x1 x1))))) x0), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x1) x0) x0) : (d2 (op (op x0 x1) x0) x0) = (op (op x0 (op x0 (op x0 (op (op (op x0 x1) x0) (op x0 x0))))) (op (op x0 x1) x0))).trans ((e9 x0 (op (op x0 x1) x0) x1) : (op (op x0 (op x0 (op x0 (op (op (op x0 x1) x0) (op x0 x0))))) (op (op x0 x1) x0)) = x1))
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 (op x0 x1))) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 (op x0 h))) x2)) x0)) (e2 (op x0 x0) x0 x1).symm) : (op (op x0 (op (op x0 (op x0 (op x0 x1))) x2)) x0) = (op (op x0 (op (op x0 (op x0 (op x0 (op (op (op x0 x0) (op (op (op x0 x0) (op (op x0 x0) (op (op x0 x0) (op x0 (op (op x0 x0) (op x0 x0)))))) x1)) (op x0 x0))))) x2)) x0)).trans ((e2 x0 (op (op x0 x0) (op (op (op x0 x0) (op (op x0 x0) (op (op x0 x0) (op x0 (op (op x0 x0) (op x0 x0)))))) x1)) x2) : (op (op x0 (op (op x0 (op x0 (op x0 (op (op (op x0 x0) (op (op (op x0 x0) (op (op x0 x0) (op (op x0 x0) (op x0 (op (op x0 x0) (op x0 x0)))))) x1)) (op x0 x0))))) x2)) x0) = x2))
  have e51 : ∀ (x0 x1 : M), (op (op x0 (op (op x0 (op x0 x0)) x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op (op x0 (op x0 h)) x1)) x0)) (e8 x0 x0 x0).symm) : (op (op x0 (op (op x0 (op x0 x0)) x1)) x0) = (op (op x0 (op (op x0 (op x0 (op x0 (op (op x0 (op x0 (op x0 (op x0 (op x0 x0))))) (op x0 x0))))) x1)) x0)).trans ((e2 x0 (op x0 (op x0 (op x0 (op x0 (op x0 x0))))) x1) : (op (op x0 (op (op x0 (op x0 (op x0 (op (op x0 (op x0 (op x0 (op x0 (op x0 x0))))) (op x0 x0))))) x1)) x0) = x1))
  have e64 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) x1) = (d2 x1 x0) := fun x0 x1 => (((e13 x0 (op (op x0 (op x0 x0)) x1)).symm : (op (op x0 (op x0 x0)) x1) = (d2 (op (op x0 (op (op x0 (op x0 x0)) x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e51 x0 x1)) : (d2 (op (op x0 (op (op x0 (op x0 x0)) x1)) x0) x0) = (d2 x1 x0)))
  have e81 : ∀ (x0 : M), (d2 (d2 x0 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e64 x0 x0).symm) : (d2 (d2 x0 x0) x0) = (d2 (op (op x0 (op x0 x0)) x0) x0)).trans ((e13 x0 (op x0 x0)) : (d2 (op (op x0 (op x0 x0)) x0) x0) = (op x0 x0)))
  have e262 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x0 x1))) x2) = (d2 x2 x0) := fun x0 x1 x2 => (((e13 x0 (op (op x0 (op x0 (op x0 x1))) x2)).symm : (op (op x0 (op x0 (op x0 x1))) x2) = (d2 (op (op x0 (op (op x0 (op x0 (op x0 x1))) x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e15 x0 x1 x2)) : (d2 (op (op x0 (op (op x0 (op x0 (op x0 x1))) x2)) x0) x0) = (d2 x2 x0)))
  have e281 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (op x0 x0) := fun x0 x1 => ((((e13 x0 (op x0 (op x0 x1))).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 (op x0 x1))) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e262 x0 x1 x0)) : (d2 (op (op x0 (op x0 (op x0 x1))) x0) x0) = (d2 (d2 x0 x0) x0))).trans ((e81 x0) : (d2 (d2 x0 x0) x0) = (op x0 x0)))
  have e304 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((e13 x0 (op x0 x1)).symm : (op x0 x1) = (d2 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 (op h x0) x0)) (e281 x0 x1)) : (d2 (op (op x0 (op x0 x1)) x0) x0) = (d2 (op (op x0 x0) x0) x0))).trans ((e13 x0 x0) : (d2 (op (op x0 x0) x0) x0) = x0))
  have e314 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x0)) (e304 x0 x0).symm) : (d2 x0 x0) = (d2 (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 (op h x0) x0)) (e304 x0 x1).symm) : (d2 (op x0 x0) x0) = (d2 (op (op x0 x1) x0) x0))).trans ((e13 x0 x1) : (d2 (op (op x0 x1) x0) x0) = x1))
  intro ua ub
  exact (e314 ua ua).symm.trans (e314 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 (op x1 (op x2 (op x1 x1))))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
