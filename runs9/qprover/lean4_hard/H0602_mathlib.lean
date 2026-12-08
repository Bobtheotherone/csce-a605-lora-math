import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) (op x0 x0))) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) (op x0 x0))) (op x1 x1)) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (op (op x1 x2) (op x1 x1))) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) (op (op x1 x2) (op x1 x1))) (op x0 x0)) = x1)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d1 x0 x1) := fun x0 x1 => ((e13 x0 x1).symm : (op (op x0 x1) (op x0 x0)) = (d1 x0 x1))
  have e25 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) (d1 x0 x0)) = (d1 (op x0 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) x1) h)) (e14 x0 x0).symm) : (op (op (op x0 x0) x1) (d1 x0 x0)) = (op (op (op x0 x0) x1) (op (op x0 x0) (op x0 x0)))).trans ((e14 (op x0 x0) x1) : (op (op (op x0 x0) x1) (op (op x0 x0) (op x0 x0))) = (d1 (op x0 x0) x1)))
  have e36 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) (d1 x1 x2)) (op x0 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) x0) h) (op x0 x0))) (e14 x1 x2).symm) : (op (op (op (op x0 x0) x0) (d1 x1 x2)) (op x0 x0)) = (op (op (op (op x0 x0) x0) (op (op x1 x2) (op x1 x1))) (op x0 x0))).trans ((e6 x0 x1 x2) : (op (op (op (op x0 x0) x0) (op (op x1 x2) (op x1 x1))) (op x0 x0)) = x1))
  have e37 : ∀ (x0 x2 x3 : M), (op (op (op x0 x0) x0) (d1 (op x3 (op x0 x0)) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 x0) x0) (d1 h x2)), (e36 x0 h x2)⟩) (op (op (op x0 x0) x0) (d1 (op x3 (op x0 x0)) x2)) x3 (e36 x0 (op x3 (op x0 x0)) x2)
  obtain ⟨d2, e38⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x1) x1) (d1 x0 x0)) := ⟨fun x0 x1 => (op (op (op x1 x1) x1) (d1 x0 x0)), fun x0 x1 => rfl⟩
  have e39 : ∀ (x0 x1 : M), (op (op (op x0 x0) x0) (d1 x1 x1)) = (d2 x1 x0) := fun x0 x1 => ((e38 x1 x0).symm : (op (op (op x0 x0) x0) (d1 x1 x1)) = (d2 x1 x0))
  have e40 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e38 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (op x1 x1) x1) (d1 x0 x0)) (op x1 x1))).trans ((e36 x1 x0 x0) : (op (op (op (op x1 x1) x1) (d1 x0 x0)) (op x1 x1)) = x0))
  have e41 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e38 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (op (op x1 x1) x1) (d1 (op x0 (op x1 x1)) (op x0 (op x1 x1))))).trans ((e37 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 x1) x1) (d1 (op x0 (op x1 x1)) (op x0 (op x1 x1)))) = x0))
  have e43 : ∀ (x0 x2 x3 : M), (d1 (op (op (op (op x0 x0) x0) x3) (op x0 x0)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 x0) x0) h) (op x0 x0))) (fun (h : M) => ⟨(d1 h x2), (e36 x0 h x2)⟩) (d1 (op (op (op (op x0 x0) x0) x3) (op x0 x0)) x2) x3 (e36 x0 (op (op (op (op x0 x0) x0) x3) (op x0 x0)) x2)
  have e44 : ∀ (x0 x1 x2 : M), (d1 (op (op (op (op x0 x0) x0) x1) (op x0 x0)) x2) = x1 := fun x0 x1 x2 => ((e43 x0 x2 x1) : (d1 (op (op (op (op x0 x0) x0) x1) (op x0 x0)) x2) = x1)
  have e59 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e14 x0 x1).symm) : (d2 (d1 x0 x1) x0) = (d2 (op (op x0 x1) (op x0 x0)) x0)).trans ((e41 (op x0 x1) x0) : (d2 (op (op x0 x1) (op x0 x0)) x0) = (op x0 x1)))
  have e67 : ∀ (x0 : M), (d1 (op x0 x0) x0) = (d2 x0 x0) := fun x0 => (((e25 x0 x0).symm : (d1 (op x0 x0) x0) = (op (op (op x0 x0) x0) (d1 x0 x0))).trans ((e39 x0 x0) : (op (op (op x0 x0) x0) (d1 x0 x0)) = (d2 x0 x0)))
  have e99 : ∀ (x0 x1 : M), (d1 x0 x0) = (d1 x0 x1) := fun x0 x1 => ((((((e14 x0 x0).symm : (d1 x0 x0) = (op (op x0 x0) (op x0 x0))).trans ((e44 x0 (op (op x0 x0) (op x0 x0)) x1).symm : (op (op x0 x0) (op x0 x0)) = (d1 (op (op (op (op x0 x0) x0) (op (op x0 x0) (op x0 x0))) (op x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d1 (op h (op x0 x0)) x1)) (e14 (op x0 x0) x0)) : (d1 (op (op (op (op x0 x0) x0) (op (op x0 x0) (op x0 x0))) (op x0 x0)) x1) = (d1 (op (d1 (op x0 x0) x0) (op x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d1 (op h (op x0 x0)) x1)) (e67 x0)) : (d1 (op (d1 (op x0 x0) x0) (op x0 x0)) x1) = (d1 (op (d2 x0 x0) (op x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e40 x0 x0)) : (d1 (op (d2 x0 x0) (op x0 x0)) x1) = (d1 x0 x1)))
  have e116 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e59 x0 x0).symm : (op x0 x0) = (d2 (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e99 x0 x1)) : (d2 (d1 x0 x0) x0) = (d2 (d1 x0 x1) x0))).trans ((e59 x0 x1) : (d2 (d1 x0 x1) x0) = (op x0 x1)))
  have e147 : ∀ (x0 x1 : M), (op (op (op (op x0 x0) x0) (op (op x0 x0) x0)) (op x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 x0))) (e116 (op (op x0 x0) x0) (d1 x1 x0))) : (op (op (op (op x0 x0) x0) (op (op x0 x0) x0)) (op x0 x0)) = (op (op (op (op x0 x0) x0) (d1 x1 x0)) (op x0 x0))).trans ((e36 x0 x1 x0) : (op (op (op (op x0 x0) x0) (d1 x1 x0)) (op x0 x0)) = x1))
  intro ua ub
  exact (e147 ua ua).symm.trans (e147 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) (op (op x0 x2) (op x0 x0))) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
