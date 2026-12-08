import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x2 x2)) x0) (op x2 x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x2 x2)) x0) (op x2 x0)) x2) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) (op x1 x1)) x2) (op x1 x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) (op x1 x1)) x2) (op x1 x2)) x1) = x2)
  have e16 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x0) (op x1 x1)) (op x3 x1)) (op x1 (op x3 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (op (op x0 x0) (op x1 x1)) h) (op x1 h)), (e6 x0 x1 h)⟩) (op (op (op (op x0 x0) (op x1 x1)) (op x3 x1)) (op x1 (op x3 x1))) x3 (e6 x0 x1 (op x3 x1))
  obtain ⟨d1, e17⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x0 x0) (op x1 x1)) x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op (op x0 x0) (op x1 x1)) x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op (op (op x0 x0) (op x1 x1)) x0) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e17 x0 x1).symm : (op (op (op (op x0 x0) (op x1 x1)) x0) (op x1 x0)) = (d1 x0 x1))
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x0 x0) (op x1 x1)) x0) (op x1 x0)) x1)).trans ((e6 x0 x1 x0) : (op (op (op (op (op x0 x0) (op x1 x1)) x0) (op x1 x0)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op (op x0 x1) (op x0 x1)) (op x1 x1)) (op x0 x1)) (op x1 (op x0 x1)))).trans ((e16 (op x0 x1) x1 x0) : (op (op (op (op (op x0 x1) (op x0 x1)) (op x1 x1)) (op x0 x1)) (op x1 (op x0 x1))) = x0))
  have e29 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x1 x1)) x2) (op x1 x2)) = (d1 x2 x1) := fun x0 x1 x2 => (((e20 (op (op (op (op x0 x0) (op x1 x1)) x2) (op x1 x2)) x1).symm : (op (op (op (op x0 x0) (op x1 x1)) x2) (op x1 x2)) = (d1 (op (op (op (op (op x0 x0) (op x1 x1)) x2) (op x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e6 x0 x1 x2)) : (d1 (op (op (op (op (op x0 x0) (op x1 x1)) x2) (op x1 x2)) x1) x1) = (d1 x2 x1)))
  have e36 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x1 x1)) x0) = (d1 (d1 x0 x1) (op x1 x0)) := fun x0 x1 => (((e20 (op (op (op x0 x0) (op x1 x1)) x0) (op x1 x0)).symm : (op (op (op x0 x0) (op x1 x1)) x0) = (d1 (op (op (op (op x0 x0) (op x1 x1)) x0) (op x1 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e18 x0 x1)) : (d1 (op (op (op (op x0 x0) (op x1 x1)) x0) (op x1 x0)) (op x1 x0)) = (d1 (d1 x0 x1) (op x1 x0))))
  have e48 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) (op x1 x0)) = (op (op (op x2 x2) (op x1 x1)) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e29 x2 x1 x0).symm) : (d1 (d1 x0 x1) (op x1 x0)) = (d1 (op (op (op (op x2 x2) (op x1 x1)) x0) (op x1 x0)) (op x1 x0))).trans ((e20 (op (op (op x2 x2) (op x1 x1)) x0) (op x1 x0)) : (d1 (op (op (op (op x2 x2) (op x1 x1)) x0) (op x1 x0)) (op x1 x0)) = (op (op (op x2 x2) (op x1 x1)) x0)))
  have e51 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) (op x1 x0)) x0) = (op (op x0 x0) (op x1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e36 x0 x1).symm) : (d1 (d1 (d1 x0 x1) (op x1 x0)) x0) = (d1 (op (op (op x0 x0) (op x1 x1)) x0) x0)).trans ((e20 (op (op x0 x0) (op x1 x1)) x0) : (d1 (op (op (op x0 x0) (op x1 x1)) x0) x0) = (op (op x0 x0) (op x1 x1))))
  have e79 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 x1)) = (op (op x2 x2) (op x1 x1)) := fun x0 x1 x2 => ((((e20 (op (op x0 x0) (op x1 x1)) x2).symm : (op (op x0 x0) (op x1 x1)) = (d1 (op (op (op x0 x0) (op x1 x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e48 x2 x1 x0).symm) : (d1 (op (op (op x0 x0) (op x1 x1)) x2) x2) = (d1 (d1 (d1 x2 x1) (op x1 x2)) x2))).trans ((e51 x2 x1) : (d1 (d1 (d1 x2 x1) (op x1 x2)) x2) = (op (op x2 x2) (op x1 x1))))
  have e83 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e20 (op x0 x0) (op x0 x0)).symm : (op x0 x0) = (d1 (op (op x0 x0) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e79 x1 x0 x0).symm) : (d1 (op (op x0 x0) (op x0 x0)) (op x0 x0)) = (d1 (op (op x1 x1) (op x0 x0)) (op x0 x0)))).trans ((e20 (op x1 x1) (op x0 x0)) : (d1 (op (op x1 x1) (op x0 x0)) (op x0 x0)) = (op x1 x1)))
  have e101 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e83 x1 x0).symm) : (d1 (op x0 x0) x1) = (d1 (op x1 x1) x1)).trans ((e20 x1 x1) : (d1 (op x1 x1) x1) = x1))
  have e114 : ∀ (x0 x1 x2 : M), (op x0 x0) = (op (op x1 x1) (op x2 x2)) := fun x0 x1 x2 => (((e83 (op x2 x2) x0).symm : (op x0 x0) = (op (op x2 x2) (op x2 x2))).trans ((e79 x2 x2 x1) : (op (op x2 x2) (op x2 x2)) = (op (op x1 x1) (op x2 x2))))
  have e128 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op x2 x2))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h (op x1 (op x2 x2)))) (e114 x0 (op x1 x1) x2)) : (op (op x0 x0) (op x1 (op x2 x2))) = (op (op (op (op x1 x1) (op x1 x1)) (op x2 x2)) (op x1 (op x2 x2)))).trans ((e29 x1 x1 (op x2 x2)) : (op (op (op (op x1 x1) (op x1 x1)) (op x2 x2)) (op x1 (op x2 x2))) = (d1 (op x2 x2) x1))).trans ((e101 x2 x1) : (d1 (op x2 x2) x1) = x1))
  have e163 : ∀ (x0 x2 x3 : M), (op (op (op x0 x0) x3) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op h (op x2 x2)), (e128 x0 h x2)⟩) (op (op (op x0 x0) x3) (op x2 x2)) x3 (e128 x0 (op (op x0 x0) x3) x2)
  have e168 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e163 x0 x2 x1) : (op (op (op x0 x0) x1) (op x2 x2)) = x1)
  have e255 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((e29 x0 x0 x0).symm : (d1 x0 x0) = (op (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0))).trans ((e168 (op x0 x0) x0 x0) : (op (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0)) = x0))
  have e295 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e255 x0).symm) : (op x0 x0) = (op (d1 x0 x0) x0)).trans ((e19 x0 x0) : (op (d1 x0 x0) x0) = x0))
  have e307 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e295 x0).symm : x0 = (op x0 x0)).trans ((e83 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e295 x1) : (op x1 x1) = x1))
  intro ua ub
  exact (e307 ua ua).symm.trans (e307 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x2 x2)) x0) (op x2 x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
