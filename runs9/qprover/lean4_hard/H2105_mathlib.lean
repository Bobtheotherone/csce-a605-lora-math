import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 x1) (op x1 (op x2 x1))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 x1) (op x1 (op x2 x1)))))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x2 x0) (op x0 (op x2 x0)))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op x2 x0) (op x0 (op x2 x0)))))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 x3) (op (op x2 x0) (op x0 (op x2 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h (op (op x2 x0) (op x0 (op x2 x0))))), (e2 x0 h x2)⟩) (op x0 (op (op x0 x3) (op (op x2 x0) (op x0 (op x2 x0))))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x0 (op (op x0 x1) (op x1 (op x0 x1))))) := ⟨fun x0 x1 => (op x1 (op x0 (op (op x0 x1) (op x1 (op x0 x1))))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x1 (op (op x1 x0) (op x0 (op x1 x0))))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op x1 (op (op x1 x0) (op x0 (op x1 x0)))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op x0 x1) (op (op (op x0 x1) x0) (op x0 (op (op x0 x1) x0)))))).trans ((e3 x0 (op x0 x1) x1) : (op x0 (op (op x0 x1) (op (op (op x0 x1) x0) (op x0 (op (op x0 x1) x0))))) = x1))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op (op x2 x0) (op x0 (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (op x0 (op (op x0 x1) (op (op x2 x0) (op x0 (op x2 x0))))) = x1)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 x1) (op x1 (op x0 x1)))) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) (op x1 (op x0 x1)))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) (op x1 (op x0 x1)))) = (d2 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op x0 (op (op x0 x1) (op x1 (op x0 x1)))) = (d2 x0 x1))
  have e12 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op x1 (op (op x1 x0) (op x0 (op x1 x0))))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op x1 (op (op x1 x0) (op x0 (op x1 x0)))))) = x1))
  have e23 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e7 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e12 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e42 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e23 x1 x0).symm) : (d1 (d1 x0 x1) x1) = (d1 (op x1 (d2 x0 x1)) x1)).trans ((e7 x1 (d2 x0 x1)) : (d1 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e51 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = (op x1 x0) := fun x0 x1 => (((e11 x0 (op x1 x0)).symm : (d2 x0 (op x1 x0)) = (op x0 (op (op x0 (op x1 x0)) (op (op x1 x0) (op x0 (op x1 x0)))))).trans ((e8 x0 (op x1 x0) x1) : (op x0 (op (op x0 (op x1 x0)) (op (op x1 x0) (op x0 (op x1 x0))))) = (op x1 x0)))
  have e60 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 (d1 x0 x1) h)) (e6 x1 x0).symm) : (d2 (d1 x0 x1) x0) = (d2 (d1 x0 x1) (op x1 (d1 x0 x1)))).trans ((e51 (d1 x0 x1) x1) : (d2 (d1 x0 x1) (op x1 (d1 x0 x1))) = (op x1 (d1 x0 x1)))).trans ((e6 x1 x0) : (op x1 (d1 x0 x1)) = x0))
  have e66 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x0) = (op x0 x0) := fun x0 x1 => (((e23 x0 (d1 x0 x1)).symm : (d1 (d1 x0 x1) x0) = (op x0 (d2 (d1 x0 x1) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e60 x0 x1)) : (op x0 (d2 (d1 x0 x1) x0)) = (op x0 x0)))
  have e69 : ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x0 x0)) := fun x0 x1 => (((e6 x0 (d1 x0 x1)).symm : (d1 x0 x1) = (op x0 (d1 (d1 x0 x1) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e66 x0 x1)) : (op x0 (d1 (d1 x0 x1) x0)) = (op x0 (op x0 x0))))
  have e70 : ∀ (x0 : M), (op x0 x0) = (d2 x0 x0) := fun x0 => (((e66 x0 x0).symm : (op x0 x0) = (d1 (d1 x0 x0) x0)).trans ((e42 x0 x0) : (d1 (d1 x0 x0) x0) = (d2 x0 x0)))
  have e82 : ∀ (x0 x1 : M), (d1 x0 x0) = (d1 x0 x1) := fun x0 x1 => ((((e23 x0 x0).symm : (d1 x0 x0) = (op x0 (d2 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e70 x0).symm) : (op x0 (d2 x0 x0)) = (op x0 (op x0 x0)))).trans ((e69 x0 x1).symm : (op x0 (op x0 x0)) = (d1 x0 x1)))
  have e84 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e82 x1 x0)) : (op x0 (d1 x1 x1)) = (op x0 (d1 x1 x0))).trans ((e6 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  have e92 : ∀ (x0 x2 : M), (d1 (op x0 x2) (op x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h h), (e84 x0 h)⟩) (d1 (op x0 x2) (op x0 x2)) x2 (e84 x0 (op x0 x2))
  have e93 : ∀ (x0 x1 : M), (d1 (op x0 x1) (op x0 x1)) = x1 := fun x0 x1 => ((e92 x0 x1) : (d1 (op x0 x1) (op x0 x1)) = x1)
  have e106 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e93 x2 x1).symm) : (op x0 x1) = (op x0 (d1 (op x2 x1) (op x2 x1)))).trans ((e84 x0 (op x2 x1)) : (op x0 (d1 (op x2 x1) (op x2 x1))) = (op x2 x1)))
  have e124 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e2 x0 x0 x0).symm : x0 = (op x0 (op x0 (op x0 (op (op x0 x0) (op x0 (op x0 x0))))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e106 x1 (op (op x0 x0) (op x0 (op x0 x0))) x0).symm) : (op x0 (op x0 (op x0 (op (op x0 x0) (op x0 (op x0 x0)))))) = (op x0 (op x0 (op x1 (op (op x0 x0) (op x0 (op x0 x0)))))))).trans ((e2 x0 x1 x0) : (op x0 (op x0 (op x1 (op (op x0 x0) (op x0 (op x0 x0)))))) = x1))
  intro ua ub
  exact (e124 ua ua).symm.trans (e124 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 x1) (op x1 (op x2 x1))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
