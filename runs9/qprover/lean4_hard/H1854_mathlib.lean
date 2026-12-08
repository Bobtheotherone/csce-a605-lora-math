import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x2) x0)) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x2) x0)) (op (op x1 x1) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x1 x2) x1)) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x1 x2) x1)) (op (op x0 x0) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x0)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op (op x0 x1) x0)) = (d1 x0 x1))
  have e16 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (e9 x1 x2).symm) : (op x0 (op (d1 x1 x2) (op (op x0 x0) x0))) = (op x0 (op (op x1 (op (op x1 x2) x1)) (op (op x0 x0) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op (op x1 (op (op x1 x2) x1)) (op (op x0 x0) x0))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x2) (op (op x0 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2) (op (op x0 x0) x0)), (e16 x0 h x2)⟩) (op (d1 (op x0 x3) x2) (op (op x0 x0) x0)) x3 (e16 x0 (op x0 x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0) (op (op x1 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x0) (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1) (op (op x0 x0) x0)))).trans ((e16 x0 x1 x1) : (op x0 (op (d1 x1 x1) (op (op x0 x0) x0))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1)) (op (op x0 x0) x0))).trans ((e17 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1)) (op (op x0 x0) x0)) = x1))
  have e23 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op (op x0 x0) x0))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (fun (h : M) => ⟨(d1 h x2), (e16 x0 h x2)⟩) (d1 (op x0 (op x3 (op (op x0 x0) x0))) x2) x3 (e16 x0 (op x0 (op x3 (op (op x0 x0) x0))) x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op (op x0 x0) x0))) x2) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (d1 (op x0 (op x1 (op (op x0 x0) x0))) x2) = x1)
  have e29 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 x0 (d2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e20 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x0 (d2 x1 x0)) x0))).trans ((e9 x0 (d2 x1 x0)) : (op x0 (op (op x0 (d2 x1 x0)) x0)) = (d1 x0 (d2 x1 x0))))
  have e46 : ∀ (x0 x1 : M), (d1 (op x0 (d1 x0 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) x1)) (e9 x0 x0).symm) : (d1 (op x0 (d1 x0 x0)) x1) = (d1 (op x0 (op x0 (op (op x0 x0) x0))) x1)).trans ((e24 x0 x0 x1) : (d1 (op x0 (op x0 (op (op x0 x0) x0))) x1) = x0))
  have e64 : ∀ (x1 x2 : M), (op (d1 x2 x1) (d1 (d1 x2 x1) (d1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h (d1 h h)), (e46 h x1)⟩) (op (d1 x2 x1) (d1 (d1 x2 x1) (d1 x2 x1))) x2 (e46 (d1 x2 x1) x1)
  obtain ⟨d3, e65⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (d1 x0 x0)) := ⟨fun x0 => (op x0 (d1 x0 x0)), fun x0 => rfl⟩
  have e66 : ∀ (x0 : M), (op x0 (d1 x0 x0)) = (d3 x0) := fun x0 => ((e65 x0).symm : (op x0 (d1 x0 x0)) = (d3 x0))
  have e67 : ∀ (x0 x1 : M), (d1 (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e65 x0)) : (d1 (d3 x0) x1) = (d1 (op x0 (d1 x0 x0)) x1)).trans ((e46 x0 x1) : (d1 (op x0 (d1 x0 x0)) x1) = x0))
  have e68 : ∀ (x0 x1 : M), (d3 (d1 x0 x1)) = x0 := fun x0 x1 => (((e65 (d1 x0 x1)) : (d3 (d1 x0 x1)) = (op (d1 x0 x1) (d1 (d1 x0 x1) (d1 x0 x1)))).trans ((e64 x1 x0) : (op (d1 x0 x1) (d1 (d1 x0 x1) (d1 x0 x1))) = x0))
  have e79 : ∀ (x0 x1 : M), (op x0 (op x1 (op (op x0 x0) x0))) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (e67 x1 x0).symm) : (op x0 (op x1 (op (op x0 x0) x0))) = (op x0 (op (d1 (d3 x1) x0) (op (op x0 x0) x0)))).trans ((e16 x0 (d3 x1) x0) : (op x0 (op (d1 (d3 x1) x0) (op (op x0 x0) x0))) = (d3 x1)))
  have e89 : ∀ (x0 : M), (op (d3 x0) x0) = (d3 (d3 x0)) := fun x0 => (((congrArg (fun (h : M) => (op (d3 x0) h)) (e67 x0 (d3 x0)).symm) : (op (d3 x0) x0) = (op (d3 x0) (d1 (d3 x0) (d3 x0)))).trans ((e66 (d3 x0)) : (op (d3 x0) (d1 (d3 x0) (d3 x0))) = (d3 (d3 x0))))
  have e91 : ∀ (x0 : M), (op (d3 x0) (d3 (d3 (d3 x0)))) = x0 := fun x0 => (((((congrArg (fun (h : M) => (op (d3 x0) h)) (e89 (d3 x0)).symm) : (op (d3 x0) (d3 (d3 (d3 x0)))) = (op (d3 x0) (op (d3 (d3 x0)) (d3 x0)))).trans ((congrArg (fun (h : M) => (op (d3 x0) (op h (d3 x0)))) (e89 x0).symm) : (op (d3 x0) (op (d3 (d3 x0)) (d3 x0))) = (op (d3 x0) (op (op (d3 x0) x0) (d3 x0))))).trans ((e9 (d3 x0) x0) : (op (d3 x0) (op (op (d3 x0) x0) (d3 x0))) = (d1 (d3 x0) x0))).trans ((e67 x0 x0) : (d1 (d3 x0) x0) = x0))
  have e95 : ∀ (x0 : M), (d2 x0 (d3 x0)) = (d3 (d3 (d3 x0))) := fun x0 => (((congrArg (fun (h : M) => (d2 h (d3 x0))) (e91 x0).symm) : (d2 x0 (d3 x0)) = (d2 (op (d3 x0) (d3 (d3 (d3 x0)))) (d3 x0))).trans ((e21 (d3 x0) (d3 (d3 (d3 x0)))) : (d2 (op (d3 x0) (d3 (d3 (d3 x0)))) (d3 x0)) = (d3 (d3 (d3 x0)))))
  have e97 : ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (d3 (d3 x0))) := fun x0 x1 => ((((e91 (d1 x0 x1)).symm : (d1 x0 x1) = (op (d3 (d1 x0 x1)) (d3 (d3 (d3 (d1 x0 x1)))))).trans ((congrArg (fun (h : M) => (op h (d3 (d3 (d3 (d1 x0 x1)))))) (e68 x0 x1)) : (op (d3 (d1 x0 x1)) (d3 (d3 (d3 (d1 x0 x1))))) = (op x0 (d3 (d3 (d3 (d1 x0 x1))))))).trans ((congrArg (fun (h : M) => (op x0 (d3 (d3 h)))) (e68 x0 x1)) : (op x0 (d3 (d3 (d3 (d1 x0 x1))))) = (op x0 (d3 (d3 x0)))))
  have e109 : ∀ (x0 : M), (d3 (op x0 (d3 (d3 x0)))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e97 x0 x0).symm) : (d3 (op x0 (d3 (d3 x0)))) = (d3 (d1 x0 x0))).trans ((e68 x0 x0) : (d3 (d1 x0 x0)) = x0))
  have e111 : ∀ (x1 : M), (op (d3 x1) (d3 (d3 (d3 x1)))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(op h (d3 (d3 h))), (e109 h)⟩) (op (d3 x1) (d3 (d3 (d3 x1)))) x1 (e109 (d3 x1))
  obtain ⟨d4, e112⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (d3 (d3 x0))) := ⟨fun x0 => (op x0 (d3 (d3 x0))), fun x0 => rfl⟩
  have e114 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e112 x0)) : (d3 (d4 x0)) = (d3 (op x0 (d3 (d3 x0))))).trans ((e109 x0) : (d3 (op x0 (d3 (d3 x0)))) = x0))
  have e115 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e112 (d3 x0)) : (d4 (d3 x0)) = (op (d3 x0) (d3 (d3 (d3 x0))))).trans ((e111 x0) : (op (d3 x0) (d3 (d3 (d3 x0)))) = x0))
  have e122 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e114 x0).symm) : (d1 x0 x1) = (d1 (d3 (d4 x0)) x1)).trans ((e67 (d4 x0) x1) : (d1 (d3 (d4 x0)) x1) = (d4 x0)))
  have e126 : ∀ (x0 : M), (d2 (d4 x0) x0) = (d3 (d3 x0)) := fun x0 => ((((congrArg (fun (h : M) => (d2 (d4 x0) h)) (e114 x0).symm) : (d2 (d4 x0) x0) = (d2 (d4 x0) (d3 (d4 x0)))).trans ((e95 (d4 x0)) : (d2 (d4 x0) (d3 (d4 x0))) = (d3 (d3 (d3 (d4 x0)))))).trans ((congrArg (fun (h : M) => (d3 (d3 h))) (e114 x0)) : (d3 (d3 (d3 (d4 x0)))) = (d3 (d3 x0))))
  have e158 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d4 x0) := fun x0 x1 => (((e29 x0 x1) : (op x0 (op x1 x0)) = (d1 x0 (d2 x1 x0))).trans ((e122 x0 (d2 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d4 x0)))
  have e160 : ∀ (x0 x1 : M), (op x0 x1) = (d3 (d3 x1)) := fun x0 x1 => ((((e21 x1 (op x0 x1)).symm : (op x0 x1) = (d2 (op x1 (op x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e158 x1 x0)) : (d2 (op x1 (op x0 x1)) x1) = (d2 (d4 x1) x1))).trans ((e126 x1) : (d2 (d4 x1) x1) = (d3 (d3 x1))))
  have e165 : ∀ (x0 x1 : M), (d3 (d3 (d2 x0 x1))) = x0 := fun x0 x1 => (((e160 x1 (d2 x0 x1)).symm : (d3 (d3 (d2 x0 x1))) = (op x1 (d2 x0 x1))).trans ((e20 x1 x0) : (op x1 (d2 x0 x1)) = x0))
  have e173 : ∀ (x0 x1 : M), (d3 (d2 x0 x1)) = (d4 x0) := fun x0 x1 => (((e115 (d3 (d2 x0 x1))).symm : (d3 (d2 x0 x1)) = (d4 (d3 (d3 (d2 x0 x1))))).trans ((congrArg (fun (h : M) => (d4 h)) (e165 x0 x1)) : (d4 (d3 (d3 (d2 x0 x1)))) = (d4 x0)))
  have e192 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = (d4 (d4 x0)) := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e126 x0).symm) : (d3 (d3 (d3 x0))) = (d3 (d2 (d4 x0) x0))).trans ((e173 (d4 x0) x0) : (d3 (d2 (d4 x0) x0)) = (d4 (d4 x0))))
  have e199 : ∀ (x0 x1 : M), (d3 x0) = (d3 x1) := fun x0 x1 => (((((((((congrArg (fun (h : M) => (d3 h)) (e114 x0).symm) : (d3 x0) = (d3 (d3 (d4 x0)))).trans ((e160 x0 (d4 x0)).symm : (d3 (d3 (d4 x0))) = (op x0 (d4 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e114 (d4 x0)).symm) : (op x0 (d4 x0)) = (op x0 (d3 (d4 (d4 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (d3 h))) (e192 x0).symm) : (op x0 (d3 (d4 (d4 x0)))) = (op x0 (d3 (d3 (d3 (d3 x0))))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e160 x1 (d3 (d3 x0))).symm) : (op x0 (d3 (d3 (d3 (d3 x0))))) = (op x0 (op x1 (d3 (d3 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op x1 h))) (e160 (d3 (d3 x0)) x0).symm) : (op x0 (op x1 (d3 (d3 x0)))) = (op x0 (op x1 (op (d3 (d3 x0)) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x1 (op h x0)))) (e160 x0 x0).symm) : (op x0 (op x1 (op (d3 (d3 x0)) x0))) = (op x0 (op x1 (op (op x0 x0) x0))))).trans ((e79 x0 x1) : (op x0 (op x1 (op (op x0 x0) x0))) = (d3 x1)))
  have e200 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => (((e199 (d4 x1) x0).symm : (d3 x0) = (d3 (d4 x1))).trans ((e114 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e200 ua ua).symm.trans (e200 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x2) x0)) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
