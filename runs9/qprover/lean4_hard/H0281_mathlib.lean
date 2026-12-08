import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x1 x0))) x0) (op x2 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x1 x0))) x0) (op x2 x2)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x0 x1))) x1) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op x0 (op x0 x1))) x1) (op x2 x2)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x1 (op x1 x0))) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x1 x0))) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op x0 (op x0 x1))) x1) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op x0 (op x0 (op x0 x1))) x1) = (d1 x1 x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x2 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x2))) (e9 x1 x0).symm) : (op (d1 x0 x1) (op x2 x2)) = (op (op (op x1 (op x1 (op x1 x0))) x0) (op x2 x2))).trans ((e4 x1 x0 x2) : (op (op (op x1 (op x1 (op x1 x0))) x0) (op x2 x2)) = x0))
  have e16 : ∀ (x1 x2 x3 : M), (d1 (op x3 (op x2 x2)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x2 x2))) (fun (h : M) => ⟨(d1 h x1), (e15 h x1 x2)⟩) (d1 (op x3 (op x2 x2)) x1) x3 (e15 (op x3 (op x2 x2)) x1 x2)
  have e17 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x1)) x2) = x0 := fun x0 x1 x2 => ((e16 x2 x1 x0) : (d1 (op x0 (op x1 x1)) x2) = x0)
  obtain ⟨d2, e22⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e23 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d2 x0) := fun x0 => ((e22 x0).symm : (op x0 (op x0 x0)) = (d2 x0))
  have e24 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e22 x0)) : (d1 (d2 x0) x1) = (d1 (op x0 (op x0 x0)) x1)).trans ((e17 x0 x0 x1) : (d1 (op x0 (op x0 x0)) x1) = x0))
  have e31 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e24 x0 x0).symm) : (op x0 (op x1 x1)) = (op (d1 (d2 x0) x0) (op x1 x1))).trans ((e15 (d2 x0) x0 x1) : (op (d1 (d2 x0) x0) (op x1 x1)) = (d2 x0)))
  have e33 : ∀ (x0 : M), (op (op x0 (d2 x0)) x0) = (d1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e23 x0).symm) : (op (op x0 (d2 x0)) x0) = (op (op x0 (op x0 (op x0 x0))) x0)).trans ((e9 x0 x0) : (op (op x0 (op x0 (op x0 x0))) x0) = (d1 x0 x0)))
  have e36 : ∀ (x0 x1 : M), (op x0 (d2 (op x1 x1))) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e31 (op x1 x1) x1).symm) : (op x0 (d2 (op x1 x1))) = (op x0 (op (op x1 x1) (op x1 x1)))).trans ((e31 x0 (op x1 x1)) : (op x0 (op (op x1 x1) (op x1 x1))) = (d2 x0)))
  have e37 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (op x1 (op x1 (d2 x1)))) := fun x0 x1 => (((((e24 (op x0 x0) x1).symm : (op x0 x0) = (d1 (d2 (op x0 x0)) x1)).trans ((e9 x1 (d2 (op x0 x0))).symm : (d1 (d2 (op x0 x0)) x1) = (op (op x1 (op x1 (op x1 (d2 (op x0 x0))))) (d2 (op x0 x0))))).trans ((e36 (op x1 (op x1 (op x1 (d2 (op x0 x0))))) x0) : (op (op x1 (op x1 (op x1 (d2 (op x0 x0))))) (d2 (op x0 x0))) = (d2 (op x1 (op x1 (op x1 (d2 (op x0 x0)))))))).trans ((congrArg (fun (h : M) => (d2 (op x1 (op x1 h)))) (e36 x1 x0)) : (d2 (op x1 (op x1 (op x1 (d2 (op x0 x0)))))) = (d2 (op x1 (op x1 (d2 x1))))))
  have e38 : ∀ (x0 x1 : M), (op x0 (d2 (d2 (op x1 x1)))) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d2 h))) (e31 (op x1 x1) x1).symm) : (op x0 (d2 (d2 (op x1 x1)))) = (op x0 (d2 (op (op x1 x1) (op x1 x1))))).trans ((e36 x0 (op x1 x1)) : (op x0 (d2 (op (op x1 x1) (op x1 x1)))) = (d2 x0)))
  have e46 : ∀ (x0 : M), (d2 (d2 (d2 (op x0 x0)))) = (op x0 x0) := fun x0 => (((((e36 (d2 (d2 (op x0 x0))) x0).symm : (d2 (d2 (d2 (op x0 x0)))) = (op (d2 (d2 (op x0 x0))) (d2 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op h (d2 (op x0 x0)))) (e38 (d2 (op x0 x0)) x0).symm) : (op (d2 (d2 (op x0 x0))) (d2 (op x0 x0))) = (op (op (d2 (op x0 x0)) (d2 (d2 (op x0 x0)))) (d2 (op x0 x0))))).trans ((e33 (d2 (op x0 x0))) : (op (op (d2 (op x0 x0)) (d2 (d2 (op x0 x0)))) (d2 (op x0 x0))) = (d1 (d2 (op x0 x0)) (d2 (op x0 x0))))).trans ((e24 (op x0 x0) (d2 (op x0 x0))) : (d1 (d2 (op x0 x0)) (d2 (op x0 x0))) = (op x0 x0)))
  have e59 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (op x1 x1)) := fun x0 x1 => (((((((e37 x0 (d2 (d2 (op x1 x1)))) : (op x0 x0) = (d2 (op (d2 (d2 (op x1 x1))) (op (d2 (d2 (op x1 x1))) (d2 (d2 (d2 (op x1 x1)))))))).trans ((congrArg (fun (h : M) => (d2 (op (d2 (d2 (op x1 x1))) (op (d2 (d2 (op x1 x1))) h)))) (e46 x1)) : (d2 (op (d2 (d2 (op x1 x1))) (op (d2 (d2 (op x1 x1))) (d2 (d2 (d2 (op x1 x1))))))) = (d2 (op (d2 (d2 (op x1 x1))) (op (d2 (d2 (op x1 x1))) (op x1 x1)))))).trans ((congrArg (fun (h : M) => (d2 (op (d2 (d2 (op x1 x1))) h))) (e31 (d2 (d2 (op x1 x1))) x1)) : (d2 (op (d2 (d2 (op x1 x1))) (op (d2 (d2 (op x1 x1))) (op x1 x1)))) = (d2 (op (d2 (d2 (op x1 x1))) (d2 (d2 (d2 (op x1 x1)))))))).trans ((congrArg (fun (h : M) => (d2 (op (d2 (d2 (op x1 x1))) h))) (e46 x1)) : (d2 (op (d2 (d2 (op x1 x1))) (d2 (d2 (d2 (op x1 x1)))))) = (d2 (op (d2 (d2 (op x1 x1))) (op x1 x1))))).trans ((congrArg (fun (h : M) => (d2 h)) (e31 (d2 (d2 (op x1 x1))) x1)) : (d2 (op (d2 (d2 (op x1 x1))) (op x1 x1))) = (d2 (d2 (d2 (d2 (op x1 x1))))))).trans ((congrArg (fun (h : M) => (d2 h)) (e46 x1)) : (d2 (d2 (d2 (d2 (op x1 x1))))) = (d2 (op x1 x1))))
  have e62 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (op x1 x1) x2) := fun x0 x1 x2 => (((e24 (op x0 x0) x2).symm : (op x0 x0) = (d1 (d2 (op x0 x0)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e59 x1 x0).symm) : (d1 (d2 (op x0 x0)) x2) = (d1 (op x1 x1) x2)))
  have e73 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 (op x1 (d2 x1))) := fun x0 x1 => ((((e62 x0 x0 x0) : (op x0 x0) = (d1 (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e37 x0 x1)) : (d1 (op x0 x0) x0) = (d1 (d2 (op x1 (op x1 (d2 x1)))) x0))).trans ((e24 (op x1 (op x1 (d2 x1))) x0) : (d1 (d2 (op x1 (op x1 (d2 x1)))) x0) = (op x1 (op x1 (d2 x1)))))
  have e88 : ∀ (x0 : M), (op (d2 x0) (d2 x0)) = x0 := fun x0 => (((((congrArg (fun (h : M) => (op h (d2 x0))) (e31 x0 x0).symm) : (op (d2 x0) (d2 x0)) = (op (op x0 (op x0 x0)) (d2 x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) (d2 x0))) (e73 x0 x0)) : (op (op x0 (op x0 x0)) (d2 x0)) = (op (op x0 (op x0 (op x0 (d2 x0)))) (d2 x0)))).trans ((e9 x0 (d2 x0)) : (op (op x0 (op x0 (op x0 (d2 x0)))) (d2 x0)) = (d1 (d2 x0) x0))).trans ((e24 x0 x0) : (d1 (d2 x0) x0) = x0))
  have e106 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 (d2 x0)))) = x1 := fun x0 x1 => (((e37 (d2 x1) x0).symm : (d2 (op x0 (op x0 (d2 x0)))) = (op (d2 x1) (d2 x1))).trans ((e88 x1) : (op (d2 x1) (d2 x1)) = x1))
  intro ua ub
  exact (e106 ua ua).symm.trans (e106 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x1 x0))) x0) (op x2 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
