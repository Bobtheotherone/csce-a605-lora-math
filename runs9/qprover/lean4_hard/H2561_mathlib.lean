import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x3)) (op (op x0 x0) x3)) x1) x0) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x3)) (op (op x0 x0) x3)) x1) x0) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) (op (op x3 x3) x2)) x0) x3) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op x1 x2)) (op (op x3 x3) x2)) x0) x3) x0) = x3)
  have e3 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 (op x1 x2)) (op (op (op x4 x0) (op x4 x0)) x2)) x0) (op x4 x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op x1 x2)) (op (op h h) x2)) x0) h), (e2 x0 x1 x2 h)⟩) (op (op (op (op x0 (op x1 x2)) (op (op (op x4 x0) (op x4 x0)) x2)) x0) (op x4 x0)) x4 (e2 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op x0 x0)) (op (op x0 x0) x0)) x1) x0) := ⟨fun x0 x1 => (op (op (op (op x1 (op x0 x0)) (op (op x0 x0) x0)) x1) x0), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 (op x0 x0)) (op (op x0 x0) x0)) x1) x0) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op (op (op x1 (op x0 x0)) (op (op x0 x0) x0)) x1) x0) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op (op x0 x1) (op x0 x1))) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1) (op x0 x1))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op x1 (op (op x0 x1) (op x0 x1))) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1) (op x0 x1)) = x0))
  have e9 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2) x0) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) (op (op x2 x2) x3)) x0) x2) x0)) (e2 x3 x0 x0 x1).symm) : (op (op (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2) x0) = (op (op (op (op (op x0 (op (op (op (op (op x3 (op x0 x0)) (op (op x1 x1) x0)) x3) x1) x3)) (op (op x2 x2) x3)) x0) x2) x0)).trans ((e2 x0 (op (op (op (op x3 (op x0 x0)) (op (op x1 x1) x0)) x3) x1) x3 x2) : (op (op (op (op (op x0 (op (op (op (op (op x3 (op x0 x0)) (op (op x1 x1) x0)) x3) x1) x3)) (op (op x2 x2) x3)) x0) x2) x0) = x2))
  have e20 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2) = (d1 x2 x0) := fun x0 x1 x2 x3 => (((e7 (op (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2) x0).symm : (op (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2) = (d1 (op (op (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e9 x0 x1 x2 x3)) : (d1 (op (op (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2) x0) x0) = (d1 x2 x0)))
  have e33 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (op x2 x2) x3)) x0) = (d1 (d1 x2 x0) x2) := fun x0 x1 x2 x3 => (((e7 (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2).symm : (op (op (op x0 x1) (op (op x2 x2) x3)) x0) = (d1 (op (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e20 x0 x1 x2 x3)) : (d1 (op (op (op (op x0 x1) (op (op x2 x2) x3)) x0) x2) x2) = (d1 (d1 x2 x0) x2)))
  have e37 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (d1 x0 x1) x0) x1) = (op (op x1 x2) (op (op x0 x0) x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1)) (e33 x1 x2 x0 x3).symm) : (d1 (d1 (d1 x0 x1) x0) x1) = (d1 (op (op (op x1 x2) (op (op x0 x0) x3)) x1) x1)).trans ((e7 (op (op x1 x2) (op (op x0 x0) x3)) x1) : (d1 (op (op (op x1 x2) (op (op x0 x0) x3)) x1) x1) = (op (op x1 x2) (op (op x0 x0) x3))))
  have e43 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d1 (d1 (d1 (d1 x2 x0) x2) x0) (op (op x2 x2) x3)) := fun x0 x1 x2 x3 => (((e7 (op x0 x1) (op (op x2 x2) x3)).symm : (op x0 x1) = (d1 (op (op x0 x1) (op (op x2 x2) x3)) (op (op x2 x2) x3))).trans ((congrArg (fun (h : M) => (d1 h (op (op x2 x2) x3))) (e37 x2 x0 x1 x3).symm) : (d1 (op (op x0 x1) (op (op x2 x2) x3)) (op (op x2 x2) x3)) = (d1 (d1 (d1 (d1 x2 x0) x2) x0) (op (op x2 x2) x3))))
  have e55 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op (op x0 x0) x2)) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x3)) (e43 x1 x3 x0 x2).symm) : (d1 (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op (op x0 x0) x2)) x3) = (d1 (op x1 x3) x3)).trans ((e7 x1 x3) : (d1 (op x1 x3) x3) = x1))
  have e70 : ∀ (x0 x2 x3 x4 : M), (d1 (d1 (d1 (d1 x0 (d1 x4 x3)) x0) (d1 x4 x3)) (op (op x0 x0) x2)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d1 h x3)) (fun (h : M) => ⟨(d1 (d1 (d1 (d1 x0 h) x0) h) (op (op x0 x0) x2)), (e55 x0 h x2 x3)⟩) (d1 (d1 (d1 (d1 x0 (d1 x4 x3)) x0) (d1 x4 x3)) (op (op x0 x0) x2)) x4 (e55 x0 (d1 x4 x3) x2 x3)
  obtain ⟨d2, e71⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (op x0 x0) x0)) := ⟨fun x0 => (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (op x0 x0) x0)), fun x0 => rfl⟩
  have e72 : ∀ (x0 : M), (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (op x0 x0) x0)) = (d2 x0) := fun x0 => ((e71 x0).symm : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (op x0 x0) x0)) = (d2 x0))
  have e73 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e71 x0)) : (d1 (d2 x0) x1) = (d1 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (op x0 x0) x0)) x1)).trans ((e55 x0 x0 x0 x1) : (d1 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (op x0 x0) x0)) x1) = x0))
  have e74 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = x0 := fun x0 x1 => (((e71 (d1 x0 x1)) : (d2 (d1 x0 x1)) = (d1 (d1 (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) (op (op (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)))).trans ((e70 (d1 x0 x1) (d1 x0 x1) x1 x0) : (d1 (d1 (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) (op (op (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1))) = x0))
  have e91 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e73 x0 x1).symm) : (op x0 x1) = (op (d1 (d2 x0) x1) x1)).trans ((e6 (d2 x0) x1) : (op (d1 (d2 x0) x1) x1) = (d2 x0)))
  have e97 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1)) = (d1 (d1 (d1 x2 x0) x2) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h)) (e43 x0 x1 x2 x0)) : (d2 (op x0 x1)) = (d2 (d1 (d1 (d1 (d1 x2 x0) x2) x0) (op (op x2 x2) x0)))).trans ((e74 (d1 (d1 (d1 x2 x0) x2) x0) (op (op x2 x2) x0)) : (d2 (d1 (d1 (d1 (d1 x2 x0) x2) x0) (op (op x2 x2) x0))) = (d1 (d1 (d1 x2 x0) x2) x0)))
  have e100 : ∀ (x0 : M), (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))) = (d2 x0) := fun x0 => ((((congrArg (fun (h : M) => (d1 (d1 (d1 (d1 x0 x0) x0) x0) h)) (e91 (d2 x0) x0).symm) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (d2 x0) x0))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op h x0))) (e91 x0 x0).symm) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (d2 x0) x0)) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (op x0 x0) x0)))).trans ((e72 x0) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op (op x0 x0) x0)) = (d2 x0)))
  have e103 : ∀ (x0 : M), (d1 (d1 (d1 x0 x0) x0) x0) = (d2 (d2 x0)) := fun x0 => (((e74 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))).symm : (d1 (d1 (d1 x0 x0) x0) x0) = (d2 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e100 x0)) : (d2 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0)))) = (d2 (d2 x0))))
  have e109 : ∀ (x0 : M), (d1 (d1 x0 x0) x0) = (d2 (d2 (d2 x0))) := fun x0 => (((e74 (d1 (d1 x0 x0) x0) x0).symm : (d1 (d1 x0 x0) x0) = (d2 (d1 (d1 (d1 x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h)) (e103 x0)) : (d2 (d1 (d1 (d1 x0 x0) x0) x0)) = (d2 (d2 (d2 x0)))))
  have e114 : ∀ (x0 : M), (d1 x0 x0) = (d2 (d2 (d2 (d2 x0)))) := fun x0 => (((e74 (d1 x0 x0) x0).symm : (d1 x0 x0) = (d2 (d1 (d1 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h)) (e109 x0)) : (d2 (d1 (d1 x0 x0) x0)) = (d2 (d2 (d2 (d2 x0))))))
  have e117 : ∀ (x0 : M), (d2 (d2 (d2 (d2 (d2 x0))))) = x0 := fun x0 => (((e114 (d2 x0)).symm : (d2 (d2 (d2 (d2 (d2 x0))))) = (d1 (d2 x0) (d2 x0))).trans ((e73 x0 (d2 x0)) : (d1 (d2 x0) (d2 x0)) = x0))
  have e119 : ∀ (x1 : M), (d2 (d2 (d2 (d2 (d2 x1))))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(d2 (d2 (d2 (d2 h)))), (e117 h)⟩) (d2 (d2 (d2 (d2 (d2 x1))))) x1 (e117 (d2 x1))
  obtain ⟨d3, e120⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d2 (d2 (d2 x0)))) := ⟨fun x0 => (d2 (d2 (d2 (d2 x0)))), fun x0 => rfl⟩
  have e121 : ∀ (x0 : M), (d2 (d2 (d2 (d2 x0)))) = (d3 x0) := fun x0 => ((e120 x0).symm : (d2 (d2 (d2 (d2 x0)))) = (d3 x0))
  have e122 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e120 x0)) : (d2 (d3 x0)) = (d2 (d2 (d2 (d2 (d2 x0)))))).trans ((e117 x0) : (d2 (d2 (d2 (d2 (d2 x0))))) = x0))
  have e123 : ∀ (x0 : M), (d3 (d2 x0)) = x0 := fun x0 => (((e120 (d2 x0)) : (d3 (d2 x0)) = (d2 (d2 (d2 (d2 (d2 x0)))))).trans ((e119 x0) : (d2 (d2 (d2 (d2 (d2 x0))))) = x0))
  have e125 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e122 x0).symm) : (d1 x0 x1) = (d1 (d2 (d3 x0)) x1)).trans ((e73 (d3 x0) x1) : (d1 (d2 (d3 x0)) x1) = (d3 x0)))
  have e131 : ∀ (x0 : M), (d2 (d2 (d2 x0))) = (d3 (d3 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 (d2 (d2 h)))) (e122 x0).symm) : (d2 (d2 (d2 x0))) = (d2 (d2 (d2 (d2 (d3 x0)))))).trans ((e121 (d3 x0)) : (d2 (d2 (d2 (d2 (d3 x0))))) = (d3 (d3 x0))))
  have e132 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = (d2 (d2 x0)) := fun x0 => (((e131 (d3 x0)).symm : (d3 (d3 (d3 x0))) = (d2 (d2 (d2 (d3 x0))))).trans ((congrArg (fun (h : M) => (d2 (d2 h))) (e122 x0)) : (d2 (d2 (d2 (d3 x0)))) = (d2 (d2 x0))))
  have e133 : ∀ (x0 x1 : M), (d2 (d2 x0)) = (d2 (d2 x1)) := fun x0 x1 => (((((((congrArg (fun (h : M) => (d2 h)) (e91 x0 x0).symm) : (d2 (d2 x0)) = (d2 (op x0 x0))).trans ((e97 x0 x0 x1) : (d2 (op x0 x0)) = (d1 (d1 (d1 x1 x0) x1) x0))).trans ((congrArg (fun (h : M) => (d1 (d1 h x1) x0)) (e125 x1 x0)) : (d1 (d1 (d1 x1 x0) x1) x0) = (d1 (d1 (d3 x1) x1) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e125 (d3 x1) x1)) : (d1 (d1 (d3 x1) x1) x0) = (d1 (d3 (d3 x1)) x0))).trans ((e125 (d3 (d3 x1)) x0) : (d1 (d3 (d3 x1)) x0) = (d3 (d3 (d3 x1))))).trans ((e132 x1) : (d3 (d3 (d3 x1))) = (d2 (d2 x1))))
  have e135 : ∀ (x0 x1 : M), (d2 x0) = (d2 x1) := fun x0 x1 => ((((e123 (d2 x0)).symm : (d2 x0) = (d3 (d2 (d2 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e133 x1 x0).symm) : (d3 (d2 (d2 x0))) = (d3 (d2 (d2 x1))))).trans ((e123 (d2 x1)) : (d3 (d2 (d2 x1))) = (d2 x1)))
  have e140 : ∀ (x0 x1 : M), (d2 x0) = x1 := fun x0 x1 => (((e135 (d3 x1) x0).symm : (d2 x0) = (d2 (d3 x1))).trans ((e122 x1) : (d2 (d3 x1)) = x1))
  intro ua ub
  exact (e140 ua ua).symm.trans (e140 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x3)) (op (op x0 x0) x3)) x1) x0) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
