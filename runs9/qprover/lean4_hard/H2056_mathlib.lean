import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) x2) (op x0 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) x2) (op x0 x2))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) x2) (op x1 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 x1) x2) (op x1 x2))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x0 x3)) x2) (op (op x0 x3) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op x0 h) x2) (op h x2)), (e4 x0 h x2)⟩) (op (op (op x0 (op x0 x3)) x2) (op (op x0 x3) x2)) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x0) x0) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op (op x0 x1) x1) (op x1 x1)))).trans ((e4 x0 x1 x1) : (op x0 (op (op (op x0 x1) x1) (op x1 x1))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 (op x0 x1)) (op x0 x1)) (op (op x0 x1) (op x0 x1)))).trans ((e7 x0 (op x0 x1) x1) : (op (op (op x0 (op x0 x1)) (op x0 x1)) (op (op x0 x1) (op x0 x1))) = x1))
  have e12 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x2) (op (op x0 x1) x2)) = x1 := fun x0 x1 x2 => ((e7 x0 x2 x1) : (op (op (op x0 (op x0 x1)) x2) (op (op x0 x1) x2)) = x1)
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 (d1 x1 (op x0 x2))))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 (d1 x1 (op x0 x2)))))) (e10 (op x0 x2) x1).symm) : (op x0 (op x1 (op x2 (d1 x1 (op x0 x2))))) = (op x0 (op (op (op x0 x2) (d1 x1 (op x0 x2))) (op x2 (d1 x1 (op x0 x2)))))).trans ((e4 x0 x2 (d1 x1 (op x0 x2))) : (op x0 (op (op (op x0 x2) (d1 x1 (op x0 x2))) (op x2 (d1 x1 (op x0 x2))))) = x2))
  have e44 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 x3)) (d1 x1 (op x0 (op x0 (op x1 x3))))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op x1 h))) (fun (h : M) => ⟨(op h (d1 x1 (op x0 h))), (e17 x0 x1 h)⟩) (op (op x0 (op x1 x3)) (d1 x1 (op x0 (op x0 (op x1 x3))))) x3 (e17 x0 x1 (op x0 (op x1 x3)))
  obtain ⟨d2, e45⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op x0 (d1 x2 (op x1 x0))) := ⟨fun x0 x1 x2 => (op x0 (d1 x2 (op x1 x0))), fun x0 x1 x2 => rfl⟩
  have e46 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (op x2 x0))) = (d2 x0 x2 x1) := fun x0 x1 x2 => ((e45 x0 x2 x1).symm : (op x0 (d1 x1 (op x2 x0))) = (d2 x0 x2 x1))
  have e47 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d2 x2 x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e45 x2 x0 x1)) : (op x0 (op x1 (d2 x2 x0 x1))) = (op x0 (op x1 (op x2 (d1 x1 (op x0 x2)))))).trans ((e17 x0 x1 x2) : (op x0 (op x1 (op x2 (d1 x1 (op x0 x2))))) = x2))
  have e48 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x2)) x0 x1) = x2 := fun x0 x1 x2 => (((e45 (op x0 (op x1 x2)) x0 x1) : (d2 (op x0 (op x1 x2)) x0 x1) = (op (op x0 (op x1 x2)) (d1 x1 (op x0 (op x0 (op x1 x2)))))).trans ((e44 x0 x1 x2) : (op (op x0 (op x1 x2)) (d1 x1 (op x0 (op x0 (op x1 x2))))) = x2))
  have e69 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2 x0)) = (d1 x1 x2) := fun x0 x1 x2 => (((e11 x2 (op x0 (d2 x1 x2 x0))).symm : (op x0 (d2 x1 x2 x0)) = (d1 (op x2 (op x0 (d2 x1 x2 x0))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e47 x2 x0 x1)) : (d1 (op x2 (op x0 (d2 x1 x2 x0))) x2) = (d1 x1 x2)))
  have e77 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (op (op x1 x0) x2)) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 (op (op x1 x0) x2))) (e4 x1 x0 x2).symm) : (d2 x0 x1 (op (op x1 x0) x2)) = (d2 (op x1 (op (op (op x1 x0) x2) (op x0 x2))) x1 (op (op x1 x0) x2))).trans ((e48 x1 (op (op x1 x0) x2) (op x0 x2)) : (d2 (op x1 (op (op (op x1 x0) x2) (op x0 x2))) x1 (op (op x1 x0) x2)) = (op x0 x2)))
  have e79 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x0 x2) = (d1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0 x2)) (e10 x2 x1).symm) : (d2 (op x0 x1) x0 x2) = (d2 (op x0 (op x2 (d1 x1 x2))) x0 x2)).trans ((e48 x0 x2 (d1 x1 x2)) : (d2 (op x0 (op x2 (d1 x1 x2))) x0 x2) = (d1 x1 x2)))
  have e82 : ∀ (x0 x1 x2 : M), (d2 x0 (op (op x1 (op x1 x0)) x2) (op x1 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op (op x1 (op x1 x0)) x2) (op x1 x0))) (e12 x1 x0 x2).symm) : (d2 x0 (op (op x1 (op x1 x0)) x2) (op x1 x0)) = (d2 (op (op (op x1 (op x1 x0)) x2) (op (op x1 x0) x2)) (op (op x1 (op x1 x0)) x2) (op x1 x0))).trans ((e48 (op (op x1 (op x1 x0)) x2) (op x1 x0) x2) : (d2 (op (op (op x1 (op x1 x0)) x2) (op (op x1 x0) x2)) (op (op x1 (op x1 x0)) x2) (op x1 x0)) = x2))
  have e91 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1 x2) x0) = (d1 x2 (op x1 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e46 x0 x2 x1).symm) : (d1 (d2 x0 x1 x2) x0) = (d1 (op x0 (d1 x2 (op x1 x0))) x0)).trans ((e11 x0 (d1 x2 (op x1 x0))) : (d1 (op x0 (d1 x2 (op x1 x0))) x0) = (d1 x2 (op x1 x0))))
  have e127 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 x0 x1 x2) x3) = (d2 (d1 x0 x1) x2 x3) := fun x0 x1 x2 x3 => (((e79 x2 (d2 x0 x1 x2) x3).symm : (d1 (d2 x0 x1 x2) x3) = (d2 (op x2 (d2 x0 x1 x2)) x2 x3)).trans ((congrArg (fun (h : M) => (d2 h x2 x3)) (e69 x2 x0 x1)) : (d2 (op x2 (d2 x0 x1 x2)) x2 x3) = (d2 (d1 x0 x1) x2 x3)))
  have e193 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1) x2 x0) = (d1 x2 (op x1 x0)) := fun x0 x1 x2 => (((e127 x0 x1 x2 x0).symm : (d2 (d1 x0 x1) x2 x0) = (d1 (d2 x0 x1 x2) x0)).trans ((e91 x0 x1 x2) : (d1 (d2 x0 x1 x2) x0) = (d1 x2 (op x1 x0))))
  have e240 : ∀ (x0 x1 x3 : M), (op (op x1 (op x1 x0)) (d2 x0 x3 (op x1 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 x0 h (op x1 x0))) (fun (h : M) => ⟨(op (op x1 (op x1 x0)) h), (e82 x0 x1 h)⟩) (op (op x1 (op x1 x0)) (d2 x0 x3 (op x1 x0))) x3 (e82 x0 x1 (d2 x0 x3 (op x1 x0)))
  obtain ⟨d3, e241⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op x2 (op x2 x1)) x0) := ⟨fun x0 x1 x2 => (op (op x2 (op x2 x1)) x0), fun x0 x1 x2 => rfl⟩
  have e244 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1 (op x2 x0)) x0 x2) = x1 := fun x0 x1 x2 => (((e241 (d2 x0 x1 (op x2 x0)) x0 x2) : (d3 (d2 x0 x1 (op x2 x0)) x0 x2) = (op (op x2 (op x2 x0)) (d2 x0 x1 (op x2 x0)))).trans ((e240 x0 x2 x1) : (op (op x2 (op x2 x0)) (d2 x0 x1 (op x2 x0))) = x1))
  have e268 : ∀ (x0 x1 : M), (d3 (op x0 x0) x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0 (op x1 x0))) (e77 x0 x1 x0).symm) : (d3 (op x0 x0) x0 (op x1 x0)) = (d3 (d2 x0 x1 (op (op x1 x0) x0)) x0 (op x1 x0))).trans ((e244 x0 x1 (op x1 x0)) : (d3 (d2 x0 x1 (op (op x1 x0) x0)) x0 (op x1 x0)) = x1))
  have e293 : ∀ (x0 x2 : M), (op (d3 (op x0 x0) x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 (op x0 x0) x0 h)) (fun (h : M) => ⟨(op h x0), (e268 x0 h)⟩) (op (d3 (op x0 x0) x0 x2) x0) x2 (e268 x0 (d3 (op x0 x0) x0 x2))
  have e294 : ∀ (x0 x1 : M), (op (d3 (op x0 x0) x0 x1) x0) = x1 := fun x0 x1 => ((e293 x0 x1) : (op (d3 (op x0 x0) x0 x1) x0) = x1)
  have e303 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 x1) x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 x1) x1 x0))) (e294 x1 x0).symm) : (d1 x0 (d3 (op x1 x1) x1 x0)) = (d1 (op (d3 (op x1 x1) x1 x0) x1) (d3 (op x1 x1) x1 x0))).trans ((e11 (d3 (op x1 x1) x1 x0) x1) : (d1 (op (d3 (op x1 x1) x1 x0) x1) (d3 (op x1 x1) x1 x0)) = x1))
  obtain ⟨d4, e315⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d3 (op x0 x0) x0 x1) := ⟨fun x0 x1 => (d3 (op x0 x0) x0 x1), fun x0 x1 => rfl⟩
  have e317 : ∀ (x0 x1 : M), (d1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e315 x1 x0)) : (d1 x0 (d4 x1 x0)) = (d1 x0 (d3 (op x1 x1) x1 x0))).trans ((e303 x0 x1) : (d1 x0 (d3 (op x1 x1) x1 x0)) = x1))
  have e324 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e317 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (d1 x1 (d4 x0 x1)))).trans ((e10 (d4 x0 x1) x1) : (op (d4 x0 x1) (d1 x1 (d4 x0 x1))) = x1))
  have e328 : ∀ (x0 x1 x2 : M), (d1 x0 (op (d4 x1 x2) x2)) = (d2 x1 x0 x2) := fun x0 x1 x2 => (((e193 x2 (d4 x1 x2) x0).symm : (d1 x0 (op (d4 x1 x2) x2)) = (d2 (d1 x2 (d4 x1 x2)) x0 x2)).trans ((congrArg (fun (h : M) => (d2 h x0 x2)) (e317 x2 x1)) : (d2 (d1 x2 (d4 x1 x2)) x0 x2) = (d2 x1 x0 x2)))
  have e582 : ∀ (x0 x1 : M), (d2 x0 x1 x0) = (d1 x1 x0) := fun x0 x1 => (((e328 x1 x0 x0).symm : (d2 x0 x1 x0) = (d1 x1 (op (d4 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e324 x0 x0)) : (d1 x1 (op (d4 x0 x0) x0)) = (d1 x1 x0)))
  have e587 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => ((((e69 x0 x0 x1).symm : (d1 x0 x1) = (op x0 (d2 x0 x1 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e582 x0 x1)) : (op x0 (d2 x0 x1 x0)) = (op x0 (d1 x1 x0)))).trans ((e10 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  have e596 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e587 x1 x0).symm) : (op x0 x0) = (op x0 (d1 x1 x0))).trans ((e10 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e596 ua ua).symm.trans (e596 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) x2) (op x0 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
