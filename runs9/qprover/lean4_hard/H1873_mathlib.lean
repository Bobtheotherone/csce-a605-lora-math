import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x1 x2) (op x1 x0)) (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x1 x2) (op x1 x0)) (op x3 x1))))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op (op x0 x2) (op x0 x1)) (op x3 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x1 (op x0 (op (op (op x0 x2) (op x0 x1)) (op x3 x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 x4) (op x0 (op (op (op x0 x2) (op x0 (op x0 x4))) (op x3 x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op (op (op x0 x2) (op x0 h)) (op x3 x0)))), (e2 x0 h x2 x3)⟩) (op (op x0 x4) (op x0 (op (op (op x0 x2) (op x0 (op x0 x4))) (op x3 x0)))) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op (op x1 x0) (op x1 x0)) (op x0 x1)))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op (op x1 x0) (op x1 x0)) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op (op (op x0 x1) (op x0 x1)) (op x1 x0)))))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x1 (op x0 (op (op (op x0 x1) (op x0 x1)) (op x1 x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) (op (op x0 x1) x0))))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 x1) (op x0 (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) (op (op x0 x1) x0)))) = x1))
  have e9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op x2 (op x0 x1)) (op x3 x0))))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op (op h (op x0 x1)) (op x3 x0)))))) (e2 x0 x2 x0 x0).symm) : (op x0 (op x1 (op x0 (op (op x2 (op x0 x1)) (op x3 x0))))) = (op x0 (op x1 (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) (op x0 x2)) (op x0 x0))))) (op x0 x1)) (op x3 x0)))))).trans ((e2 x0 x1 (op x2 (op x0 (op (op (op x0 x0) (op x0 x2)) (op x0 x0)))) x3) : (op x0 (op x1 (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) (op x0 x2)) (op x0 x0))))) (op x0 x1)) (op x3 x0))))) = x1))
  have e35 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op (op x2 (op x1 x0)) (op x3 x1)))) = (d1 x0 x1) := fun x0 x1 x2 x3 => (((e7 x1 (op x0 (op x1 (op (op x2 (op x1 x0)) (op x3 x1))))).symm : (op x0 (op x1 (op (op x2 (op x1 x0)) (op x3 x1)))) = (d1 (op x1 (op x0 (op x1 (op (op x2 (op x1 x0)) (op x3 x1))))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e9 x1 x0 x2 x3)) : (d1 (op x1 (op x0 (op x1 (op (op x2 (op x1 x0)) (op x3 x1))))) x1) = (d1 x0 x1)))
  have e44 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 x0 x1) x0) = (op x1 (op (op x2 (op x1 x0)) (op x3 x1))) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0)) (e35 x0 x1 x2 x3).symm) : (d1 (d1 x0 x1) x0) = (d1 (op x0 (op x1 (op (op x2 (op x1 x0)) (op x3 x1)))) x0)).trans ((e7 x0 (op x1 (op (op x2 (op x1 x0)) (op x3 x1)))) : (d1 (op x0 (op x1 (op (op x2 (op x1 x0)) (op x3 x1)))) x0) = (op x1 (op (op x2 (op x1 x0)) (op x3 x1)))))
  have e50 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (d1 x0 x1) x0) x1) = (op (op x2 (op x1 x0)) (op x3 x1)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1)) (e44 x0 x1 x2 x3)) : (d1 (d1 (d1 x0 x1) x0) x1) = (d1 (op x1 (op (op x2 (op x1 x0)) (op x3 x1))) x1)).trans ((e7 x1 (op (op x2 (op x1 x0)) (op x3 x1))) : (d1 (op x1 (op (op x2 (op x1 x0)) (op x3 x1))) x1) = (op (op x2 (op x1 x0)) (op x3 x1))))
  have e63 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d1 (d1 (d1 (d1 x2 x1) x2) x1) (op x3 (op x1 x2))) := fun x0 x1 x2 x3 => (((e7 (op x3 (op x1 x2)) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x3 (op x1 x2)) (op x0 x1)) (op x3 (op x1 x2)))).trans ((congrArg (fun (h : M) => (d1 h (op x3 (op x1 x2)))) (e50 x2 x1 x3 x0).symm) : (d1 (op (op x3 (op x1 x2)) (op x0 x1)) (op x3 (op x1 x2))) = (d1 (d1 (d1 (d1 x2 x1) x2) x1) (op x3 (op x1 x2)))))
  have e84 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 (op x1 x0))) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x3)) (e63 x3 x1 x0 x2).symm) : (d1 (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 (op x1 x0))) x3) = (d1 (op x3 x1) x3)).trans ((e7 x3 x1) : (d1 (op x3 x1) x3) = x1))
  have e110 : ∀ (x0 x2 x3 x4 : M), (d1 (d1 (d1 (d1 x0 (d1 x4 x3)) x0) (d1 x4 x3)) (op x2 (op (d1 x4 x3) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d1 h x3)) (fun (h : M) => ⟨(d1 (d1 (d1 (d1 x0 h) x0) h) (op x2 (op h x0))), (e84 x0 h x2 x3)⟩) (d1 (d1 (d1 (d1 x0 (d1 x4 x3)) x0) (d1 x4 x3)) (op x2 (op (d1 x4 x3) x0))) x4 (e84 x0 (d1 x4 x3) x2 x3)
  obtain ⟨d2, e111⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) := ⟨fun x0 => (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))), fun x0 => rfl⟩
  have e112 : ∀ (x0 : M), (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) = (d2 x0) := fun x0 => ((e111 x0).symm : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) = (d2 x0))
  have e113 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e111 x0)) : (d1 (d2 x0) x1) = (d1 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) x1)).trans ((e84 x0 x0 x0 x1) : (d1 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) x1) = x0))
  have e114 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = x0 := fun x0 x1 => (((e111 (d1 x0 x1)) : (d2 (d1 x0 x1)) = (d1 (d1 (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) (op (d1 x0 x1) (op (d1 x0 x1) (d1 x0 x1))))).trans ((e110 (d1 x0 x1) (d1 x0 x1) x1 x0) : (d1 (d1 (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) (op (d1 x0 x1) (op (d1 x0 x1) (d1 x0 x1)))) = x0))
  have e139 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e113 x1 x0).symm) : (op x0 x1) = (op x0 (d1 (d2 x1) x0))).trans ((e6 x0 (d2 x1)) : (op x0 (d1 (d2 x1) x0)) = (d2 x1)))
  have e147 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1)) = (d1 (d1 (d1 x2 x1) x2) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h)) (e63 x0 x1 x2 x0)) : (d2 (op x0 x1)) = (d2 (d1 (d1 (d1 (d1 x2 x1) x2) x1) (op x0 (op x1 x2))))).trans ((e114 (d1 (d1 (d1 x2 x1) x2) x1) (op x0 (op x1 x2))) : (d2 (d1 (d1 (d1 (d1 x2 x1) x2) x1) (op x0 (op x1 x2)))) = (d1 (d1 (d1 x2 x1) x2) x1)))
  have e150 : ∀ (x0 : M), (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))) = (d2 x0) := fun x0 => ((((congrArg (fun (h : M) => (d1 (d1 (d1 (d1 x0 x0) x0) x0) h)) (e139 x0 (d2 x0)).symm) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (d2 x0)))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 h))) (e139 x0 x0).symm) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (d2 x0))) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))))).trans ((e112 x0) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) = (d2 x0)))
  have e153 : ∀ (x0 : M), (d1 (d1 (d1 x0 x0) x0) x0) = (d2 (d2 x0)) := fun x0 => (((e114 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))).symm : (d1 (d1 (d1 x0 x0) x0) x0) = (d2 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e150 x0)) : (d2 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0)))) = (d2 (d2 x0))))
  have e159 : ∀ (x0 : M), (d1 (d1 x0 x0) x0) = (d2 (d2 (d2 x0))) := fun x0 => (((e114 (d1 (d1 x0 x0) x0) x0).symm : (d1 (d1 x0 x0) x0) = (d2 (d1 (d1 (d1 x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h)) (e153 x0)) : (d2 (d1 (d1 (d1 x0 x0) x0) x0)) = (d2 (d2 (d2 x0)))))
  have e164 : ∀ (x0 : M), (d1 x0 x0) = (d2 (d2 (d2 (d2 x0)))) := fun x0 => (((e114 (d1 x0 x0) x0).symm : (d1 x0 x0) = (d2 (d1 (d1 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h)) (e159 x0)) : (d2 (d1 (d1 x0 x0) x0)) = (d2 (d2 (d2 (d2 x0))))))
  have e167 : ∀ (x0 : M), (d2 (d2 (d2 (d2 (d2 x0))))) = x0 := fun x0 => (((e164 (d2 x0)).symm : (d2 (d2 (d2 (d2 (d2 x0))))) = (d1 (d2 x0) (d2 x0))).trans ((e113 x0 (d2 x0)) : (d1 (d2 x0) (d2 x0)) = x0))
  have e169 : ∀ (x1 : M), (d2 (d2 (d2 (d2 (d2 x1))))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(d2 (d2 (d2 (d2 h)))), (e167 h)⟩) (d2 (d2 (d2 (d2 (d2 x1))))) x1 (e167 (d2 x1))
  obtain ⟨d3, e170⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d2 (d2 (d2 x0)))) := ⟨fun x0 => (d2 (d2 (d2 (d2 x0)))), fun x0 => rfl⟩
  have e171 : ∀ (x0 : M), (d2 (d2 (d2 (d2 x0)))) = (d3 x0) := fun x0 => ((e170 x0).symm : (d2 (d2 (d2 (d2 x0)))) = (d3 x0))
  have e172 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e170 x0)) : (d2 (d3 x0)) = (d2 (d2 (d2 (d2 (d2 x0)))))).trans ((e167 x0) : (d2 (d2 (d2 (d2 (d2 x0))))) = x0))
  have e173 : ∀ (x0 : M), (d3 (d2 x0)) = x0 := fun x0 => (((e170 (d2 x0)) : (d3 (d2 x0)) = (d2 (d2 (d2 (d2 (d2 x0)))))).trans ((e169 x0) : (d2 (d2 (d2 (d2 (d2 x0))))) = x0))
  have e175 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e172 x0).symm) : (d1 x0 x1) = (d1 (d2 (d3 x0)) x1)).trans ((e113 (d3 x0) x1) : (d1 (d2 (d3 x0)) x1) = (d3 x0)))
  have e181 : ∀ (x0 : M), (d2 (d2 (d2 x0))) = (d3 (d3 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 (d2 (d2 h)))) (e172 x0).symm) : (d2 (d2 (d2 x0))) = (d2 (d2 (d2 (d2 (d3 x0)))))).trans ((e171 (d3 x0)) : (d2 (d2 (d2 (d2 (d3 x0))))) = (d3 (d3 x0))))
  have e182 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = (d2 (d2 x0)) := fun x0 => (((e181 (d3 x0)).symm : (d3 (d3 (d3 x0))) = (d2 (d2 (d2 (d3 x0))))).trans ((congrArg (fun (h : M) => (d2 (d2 h))) (e172 x0)) : (d2 (d2 (d2 (d3 x0)))) = (d2 (d2 x0))))
  have e183 : ∀ (x0 x1 : M), (d2 (d2 x0)) = (d2 (d2 x1)) := fun x0 x1 => (((((((congrArg (fun (h : M) => (d2 h)) (e139 x0 x0).symm) : (d2 (d2 x0)) = (d2 (op x0 x0))).trans ((e147 x0 x0 x1) : (d2 (op x0 x0)) = (d1 (d1 (d1 x1 x0) x1) x0))).trans ((congrArg (fun (h : M) => (d1 (d1 h x1) x0)) (e175 x1 x0)) : (d1 (d1 (d1 x1 x0) x1) x0) = (d1 (d1 (d3 x1) x1) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e175 (d3 x1) x1)) : (d1 (d1 (d3 x1) x1) x0) = (d1 (d3 (d3 x1)) x0))).trans ((e175 (d3 (d3 x1)) x0) : (d1 (d3 (d3 x1)) x0) = (d3 (d3 (d3 x1))))).trans ((e182 x1) : (d3 (d3 (d3 x1))) = (d2 (d2 x1))))
  have e185 : ∀ (x0 x1 : M), (d2 x0) = (d2 x1) := fun x0 x1 => ((((e173 (d2 x0)).symm : (d2 x0) = (d3 (d2 (d2 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e183 x1 x0).symm) : (d3 (d2 (d2 x0))) = (d3 (d2 (d2 x1))))).trans ((e173 (d2 x1)) : (d3 (d2 (d2 x1))) = (d2 x1)))
  have e190 : ∀ (x0 x1 : M), (d2 x0) = x1 := fun x0 x1 => (((e185 (d3 x1) x0).symm : (d2 x0) = (d2 (d3 x1))).trans ((e172 x1) : (d2 (d3 x1)) = x1))
  intro ua ub
  exact (e190 ua ua).symm.trans (e190 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x1 x2) (op x1 x0)) (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
