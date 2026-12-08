import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x0 (op x2 (op x2 x3)))) x1) x0) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x0 (op x2 (op x2 x3)))) x1) x0) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 (op x2 x3)))) x0) x1) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 (op x1 (op x2 (op x2 x3)))) x0) x1) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op (op x4 x0) (op x2 (op x2 x3)))) x0) (op x4 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op h (op x2 (op x2 x3)))) x0) h), (e2 x0 h x2 x3)⟩) (op (op (op x0 (op (op x4 x0) (op x2 (op x2 x3)))) x0) (op x4 x0)) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 (op x0 (op x0 x0)))) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 (op x0 (op x0 (op x0 x0)))) x1) x0), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x0 (op x0 (op x0 x0)))) x1) x0) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x0 (op x0 x0)))) x1) x0) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) (op x0 x1))))) x1) (op x0 x1))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op x1 (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) (op x0 x1))))) x1) (op x0 x1)) = x0))
  have e13 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op (d1 x2 x3) x2))) x0) x1) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x1 (op (d1 x2 x3) h))) x0) x1) x0)) (e6 x2 x3).symm) : (op (op (op (op x0 (op x1 (op (d1 x2 x3) x2))) x0) x1) x0) = (op (op (op (op x0 (op x1 (op (d1 x2 x3) (op (d1 x2 x3) x3)))) x0) x1) x0)).trans ((e2 x0 x1 (d1 x2 x3) x3) : (op (op (op (op x0 (op x1 (op (d1 x2 x3) (op (d1 x2 x3) x3)))) x0) x1) x0) = x1))
  have e32 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) x0) x1) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x1 h)) x0) x1) x0)) (e6 x2 x2).symm) : (op (op (op (op x0 (op x1 x2)) x0) x1) x0) = (op (op (op (op x0 (op x1 (op (d1 x2 x2) x2))) x0) x1) x0)).trans ((e13 x0 x1 x2 x2) : (op (op (op (op x0 (op x1 (op (d1 x2 x2) x2))) x0) x1) x0) = x1))
  have e41 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x1) = (d1 x1 x0) := fun x0 x1 x2 => (((e7 (op (op (op x0 (op x1 x2)) x0) x1) x0).symm : (op (op (op x0 (op x1 x2)) x0) x1) = (d1 (op (op (op (op x0 (op x1 x2)) x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e32 x0 x1 x2)) : (d1 (op (op (op (op x0 (op x1 x2)) x0) x1) x0) x0) = (d1 x1 x0)))
  have e61 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (op (op x1 (op x0 x2)) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e41 x1 x0 x2).symm) : (d1 (d1 x0 x1) x0) = (d1 (op (op (op x1 (op x0 x2)) x1) x0) x0)).trans ((e7 (op (op x1 (op x0 x2)) x1) x0) : (d1 (op (op (op x1 (op x0 x2)) x1) x0) x0) = (op (op x1 (op x0 x2)) x1)))
  have e66 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d1 (d1 x1 x0) x1) x0) := fun x0 x1 x2 => (((e7 (op x0 (op x1 x2)) x0).symm : (op x0 (op x1 x2)) = (d1 (op (op x0 (op x1 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e61 x1 x0 x2).symm) : (d1 (op (op x0 (op x1 x2)) x0) x0) = (d1 (d1 (d1 x1 x0) x1) x0)))
  have e75 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x2))) (e66 x1 x0 x2).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x0 x2)) = (d1 (op x1 (op x0 x2)) (op x0 x2))).trans ((e7 x1 (op x0 x2)) : (d1 (op x1 (op x0 x2)) (op x0 x2)) = x1))
  have e77 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => ((((e7 (op x0 (op x1 x2)) x0).symm : (op x0 (op x1 x2)) = (d1 (op (op x0 (op x1 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e61 x1 x0 x2).symm) : (d1 (op (op x0 (op x1 x2)) x0) x0) = (d1 (d1 (d1 x1 x0) x1) x0))).trans ((e66 x0 x1 x3).symm : (d1 (d1 (d1 x1 x0) x1) x0) = (op x0 (op x1 x3))))
  have e83 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 (op x1 x2)) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => (((e77 (d1 x0 (op x1 x2)) x1 x2 x3).symm : (op (d1 x0 (op x1 x2)) (op x1 x3)) = (op (d1 x0 (op x1 x2)) (op x1 x2))).trans ((e6 x0 (op x1 x2)) : (op (d1 x0 (op x1 x2)) (op x1 x2)) = x0))
  have e97 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 (op (d1 x1 x2) x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d1 x0 (op (d1 x1 x2) x3)) h)) (e6 x1 x2).symm) : (op (d1 x0 (op (d1 x1 x2) x3)) x1) = (op (d1 x0 (op (d1 x1 x2) x3)) (op (d1 x1 x2) x2))).trans ((e83 x0 (d1 x1 x2) x3 x2) : (op (d1 x0 (op (d1 x1 x2) x3)) (op (d1 x1 x2) x2)) = x0))
  have e131 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (op (d1 x1 x2) x3)) = (d1 x0 x1) := fun x0 x1 x2 x3 => (((e7 (d1 x0 (op (d1 x1 x2) x3)) x1).symm : (d1 x0 (op (d1 x1 x2) x3)) = (d1 (op (d1 x0 (op (d1 x1 x2) x3)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e97 x0 x1 x2 x3)) : (d1 (op (d1 x0 (op (d1 x1 x2) x3)) x1) x1) = (d1 x0 x1)))
  obtain ⟨d2, e166⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 (d1 x1 x0) x1) x0) := ⟨fun x0 x1 => (d1 (d1 (d1 x1 x0) x1) x0), fun x0 x1 => rfl⟩
  have e167 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e166 x1 x0).symm : (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0))
  have e168 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e166 x0 x1)) : (d1 (d2 x0 x1) (op x1 x2)) = (d1 (d1 (d1 (d1 x1 x0) x1) x0) (op x1 x2))).trans ((e75 x1 x0 x2) : (d1 (d1 (d1 (d1 x1 x0) x1) x0) (op x1 x2)) = x0))
  have e184 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((((e75 x0 (op (d1 x0 x1) x2) x0).symm : (op (d1 x0 x1) x2) = (d1 (d1 (d1 (d1 x0 (op (d1 x0 x1) x2)) x0) (op (d1 x0 x1) x2)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e131 (d1 (d1 x0 (op (d1 x0 x1) x2)) x0) x0 x1 x2)) : (d1 (d1 (d1 (d1 x0 (op (d1 x0 x1) x2)) x0) (op (d1 x0 x1) x2)) (op x0 x0)) = (d1 (d1 (d1 (d1 x0 (op (d1 x0 x1) x2)) x0) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 h x0) x0) (op x0 x0))) (e131 x0 x0 x1 x2)) : (d1 (d1 (d1 (d1 x0 (op (d1 x0 x1) x2)) x0) x0) (op x0 x0)) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 x0)))).trans ((e75 x0 x0 x0) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 x0)) = x0))
  have e189 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e168 x0 x1 x2).symm) : (op x0 (op x1 x2)) = (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2))).trans ((e6 (d2 x0 x1) (op x1 x2)) : (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2)) = (d2 x0 x1)))
  have e207 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = (d1 (d1 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e167 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d1 (d1 (d1 x1 x0) x1) x0) x0)).trans ((e6 (d1 (d1 x1 x0) x1) x0) : (op (d1 (d1 (d1 x1 x0) x1) x0) x0) = (d1 (d1 x1 x0) x1)))
  have e223 : ∀ (x1 x2 x3 : M), (d1 (op x3 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(d1 h x1), (e184 h x1 x2)⟩) (d1 (op x3 x2) x1) x3 (e184 (op x3 x2) x1 x2)
  have e224 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => ((e223 x2 x1 x0) : (d1 (op x0 x1) x2) = x0)
  have e226 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e184 x0 x2 x1).symm) : (d1 x0 x1) = (d1 (op (d1 x0 x2) x1) x1)).trans ((e7 (d1 x0 x2) x1) : (d1 (op (d1 x0 x2) x1) x1) = (d1 x0 x2)))
  have e244 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e226 (d2 x0 x1) (op x1 x0) x2).symm : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x1) (op x1 x0))).trans ((e168 x0 x1 x0) : (d1 (d2 x0 x1) (op x1 x0)) = x0))
  have e265 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e189 x0 (d1 x1 x2) x0).symm : (d2 x0 (d1 x1 x2)) = (op x0 (op (d1 x1 x2) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e184 x1 x2 x0)) : (op x0 (op (d1 x1 x2) x0)) = (op x0 x1)))
  have e294 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((((e265 x0 x0 x1).symm : (op x0 x0) = (d2 x0 (d1 x0 x1))).trans ((e167 (d1 x0 x1) x0).symm : (d2 x0 (d1 x0 x1)) = (d1 (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 (d1 h (d1 x0 x1)) x0)) (e207 x1 x0).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) (d1 x0 x1)) x0) = (d1 (d1 (op (d2 x1 x0) x1) (d1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e224 (d2 x1 x0) x1 (d1 x0 x1))) : (d1 (d1 (op (d2 x1 x0) x1) (d1 x0 x1)) x0) = (d1 (d2 x1 x0) x0))).trans ((e244 x1 x0 x0) : (d1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e294 ua ua).symm.trans (e294 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x0 (op x2 (op x2 x3)))) x1) x0) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
