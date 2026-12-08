import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op (op x1 x0) x2) x1) (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op (op x1 x0) x2) x1) (op x1 x1))))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op (op (op x0 x1) x2) x0) (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op (op (op x0 x1) x2) x0) (op x0 x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 x3) (op (op (op (op x0 (op x0 x3)) x2) x0) (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h (op (op (op (op x0 h) x2) x0) (op x0 x0)))), (e2 x0 h x2)⟩) (op x0 (op (op x0 x3) (op (op (op (op x0 (op x0 x3)) x2) x0) (op x0 x0)))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x0 (op (op (op (op x1 x0) x0) x1) (op x1 x1)))) := ⟨fun x0 x1 => (op x1 (op x0 (op (op (op (op x1 x0) x0) x1) (op x1 x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x1 (op (op (op (op x0 x1) x1) x0) (op x0 x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op x1 (op (op (op (op x0 x1) x1) x0) (op x0 x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op x0 x1) (op (op (op (op x0 (op x0 x1)) (op x0 x1)) x0) (op x0 x0))))).trans ((e3 x0 (op x0 x1) x1) : (op x0 (op (op x0 x1) (op (op (op (op x0 (op x0 x1)) (op x0 x1)) x0) (op x0 x0)))) = x1))
  have e9 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 x3)) (op (op (op (op x0 (op x0 (op x0 x3))) x2) x0) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op h (op (op (op (op x0 h) x2) x0) (op x0 x0))), (e2 x0 h x2)⟩) (op (op x0 (op x0 x3)) (op (op (op (op x0 (op x0 (op x0 x3))) x2) x0) (op x0 x0))) x3 (e2 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op (op (op x1 x0) x0) x1) (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op (op (op (op x1 x0) x0) x1) (op x1 x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op x1 (op (op (op (op x0 x1) x1) x0) (op x0 x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op x1 (op (op (op (op x0 x1) x1) x0) (op x0 x0))))) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e10 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) (op (op (op (op x0 (op x0 (op x0 x1))) (op x0 (op x0 x1))) x0) (op x0 x0)))).trans ((e9 x0 (op x0 (op x0 x1)) x1) : (op (op x0 (op x0 x1)) (op (op (op (op x0 (op x0 (op x0 x1))) (op x0 (op x0 x1))) x0) (op x0 x0))) = x1))
  have e15 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x2 x0) (op x0 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x1 (op (op h x0) (op x0 x0)))))) (e2 (op x0 x1) x2 x0).symm) : (op x0 (op x0 (op x1 (op (op x2 x0) (op x0 x0))))) = (op x0 (op x0 (op x1 (op (op (op (op x0 x1) (op (op x0 x1) (op x2 (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) (op (op x0 x1) (op x0 x1)))))) x0) (op x0 x0)))))).trans ((e2 x0 x1 (op (op x0 x1) (op x2 (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) (op (op x0 x1) (op x0 x1)))))) : (op x0 (op x0 (op x1 (op (op (op (op x0 x1) (op (op x0 x1) (op x2 (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) (op (op x0 x1) (op x0 x1)))))) x0) (op x0 x0))))) = x1))
  have e24 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e7 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e12 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e28 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e6 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e13 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e34 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e24 x1 x0).symm) : (d1 (d1 x0 x1) x1) = (d1 (op x1 (d2 x0 x1)) x1)).trans ((e7 x1 (d2 x0 x1)) : (d1 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e42 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 x3) (op (op x2 x0) (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h (op (op x2 x0) (op x0 x0)))), (e15 x0 h x2)⟩) (op x0 (op (op x0 x3) (op (op x2 x0) (op x0 x0)))) x3 (e15 x0 (op x0 x3) x2)
  have e43 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op (op x2 x0) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e42 x0 x2 x1) : (op x0 (op (op x0 x1) (op (op x2 x0) (op x0 x0)))) = x1)
  have e49 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op x2 x2))) = (d2 x0 x2) := fun x0 x1 x2 => ((((e7 x2 (op x0 (op (op x1 x2) (op x2 x2)))).symm : (op x0 (op (op x1 x2) (op x2 x2))) = (d1 (op x2 (op x0 (op (op x1 x2) (op x2 x2)))) x2)).trans ((e28 x2 (op x2 (op x0 (op (op x1 x2) (op x2 x2))))).symm : (d1 (op x2 (op x0 (op (op x1 x2) (op x2 x2)))) x2) = (d2 (op x2 (op x2 (op x0 (op (op x1 x2) (op x2 x2))))) x2))).trans ((congrArg (fun (h : M) => (d2 h x2)) (e15 x2 x0 x1)) : (d2 (op x2 (op x2 (op x0 (op (op x1 x2) (op x2 x2))))) x2) = (d2 x0 x2)))
  have e60 : ∀ (x0 : M), (op (op x0 x0) (op (op x0 x0) (op x0 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) h))) (e43 x0 (op x0 x0) x0).symm) : (op (op x0 x0) (op (op x0 x0) (op x0 x0))) = (op (op x0 x0) (op (op x0 x0) (op x0 (op (op x0 (op x0 x0)) (op (op x0 x0) (op x0 x0))))))).trans ((e15 (op x0 x0) x0 x0) : (op (op x0 x0) (op (op x0 x0) (op x0 (op (op x0 (op x0 x0)) (op (op x0 x0) (op x0 x0)))))) = x0))
  have e83 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => ((((e28 x0 x0).symm : (d1 x0 x0) = (d2 (op x0 x0) x0)).trans ((e49 (op x0 x0) x0 x0).symm : (d2 (op x0 x0) x0) = (op (op x0 x0) (op (op x0 x0) (op x0 x0))))).trans ((e60 x0) : (op (op x0 x0) (op (op x0 x0) (op x0 x0))) = x0))
  have e84 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e83 x0).symm) : (op x0 x0) = (op x0 (d1 x0 x0))).trans ((e6 x0 x0) : (op x0 (d1 x0 x0)) = x0))
  have e86 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x2) h))) (e84 x2).symm) : (op x0 (op (op x1 x2) x2)) = (op x0 (op (op x1 x2) (op x2 x2)))).trans ((e49 x0 x1 x2) : (op x0 (op (op x1 x2) (op x2 x2))) = (d2 x0 x2)))
  have e92 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e84 x1).symm) : (op x0 x1) = (op x0 (op x1 x1))).trans ((congrArg (fun (h : M) => (op x0 (op h x1))) (e84 x1).symm) : (op x0 (op x1 x1)) = (op x0 (op (op x1 x1) x1)))).trans ((e86 x0 x1 x1) : (op x0 (op (op x1 x1) x1)) = (d2 x0 x1)))
  have e94 : ∀ (x0 x1 : M), (d2 x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((e92 x0 (d1 x1 x0)).symm : (d2 x0 (d1 x1 x0)) = (op x0 (d1 x1 x0))).trans ((e6 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  have e95 : ∀ (x0 x2 : M), (d1 (d2 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 h x0), (e94 x0 h)⟩) (d1 (d2 x0 x2) x0) x2 (e94 x0 (d2 x0 x2))
  have e96 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x0) = x1 := fun x0 x1 => ((e95 x0 x1) : (d1 (d2 x0 x1) x0) = x1)
  have e101 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((e34 (d2 x0 x1) x0).symm : (d2 (d2 x0 x1) x0) = (d1 (d1 (d2 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e96 x0 x1)) : (d1 (d1 (d2 x0 x1) x0) x0) = (d1 x1 x0)))
  have e105 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 x1 x0))) (e101 x1 x0).symm) : (d1 (d1 x0 x1) (d2 x1 x0)) = (d1 (d2 (d2 x1 x0) x1) (d2 x1 x0))).trans ((e96 (d2 x1 x0) x1) : (d1 (d2 (d2 x1 x0) x1) (d2 x1 x0)) = x1))
  have e107 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 x1 (d2 x1 x0)))) (e96 x1 x0).symm) : (d1 x0 (d2 x1 (d2 x1 x0))) = (d1 (d1 (d2 x1 x0) x1) (d2 x1 (d2 x1 x0)))).trans ((e105 (d2 x1 x0) x1) : (d1 (d1 (d2 x1 x0) x1) (d2 x1 (d2 x1 x0))) = x1))
  have e119 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 (d2 x1 x2) x2)) = (d2 x0 x2) := fun x0 x1 x2 => (((((e92 x0 (d2 (d2 x1 x2) x2)).symm : (d2 x0 (d2 (d2 x1 x2) x2)) = (op x0 (d2 (d2 x1 x2) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e92 (d2 x1 x2) x2).symm) : (op x0 (d2 (d2 x1 x2) x2)) = (op x0 (op (d2 x1 x2) x2)))).trans ((congrArg (fun (h : M) => (op x0 (op h x2))) (e92 x1 x2).symm) : (op x0 (op (d2 x1 x2) x2)) = (op x0 (op (op x1 x2) x2)))).trans ((e86 x0 x1 x2) : (op x0 (op (op x1 x2) x2)) = (d2 x0 x2)))
  have e123 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = x1 := fun x0 x1 => ((((e96 x0 (d2 (d2 x0 x1) x1)).symm : (d2 (d2 x0 x1) x1) = (d1 (d2 x0 (d2 (d2 x0 x1) x1)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e119 x0 x0 x1)) : (d1 (d2 x0 (d2 (d2 x0 x1) x1)) x0) = (d1 (d2 x0 x1) x0))).trans ((e96 x0 x1) : (d1 (d2 x0 x1) x0) = x1))
  have e140 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((((e107 x1 (d2 x0 x1)).symm : (d2 x0 x1) = (d1 x1 (d2 (d2 x0 x1) (d2 (d2 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d1 x1 (d2 (d2 x0 x1) h))) (e123 x0 x1)) : (d1 x1 (d2 (d2 x0 x1) (d2 (d2 x0 x1) x1))) = (d1 x1 (d2 (d2 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e123 x0 x1)) : (d1 x1 (d2 (d2 x0 x1) x1)) = (d1 x1 x1))).trans ((e83 x1) : (d1 x1 x1) = x1))
  have e142 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((e140 x1 (d1 x0 x1)).symm : (d1 x0 x1) = (d2 x1 (d1 x0 x1))).trans ((e94 x1 x0) : (d2 x1 (d1 x0 x1)) = x0))
  have e143 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e142 x0 x1).symm : x0 = (d1 x0 x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e142 x0 x1).symm) : (d1 x0 x1) = (d1 (d1 x0 x1) x1))).trans ((e34 x0 x1) : (d1 (d1 x0 x1) x1) = (d2 x0 x1))).trans ((e140 x0 x1) : (d2 x0 x1) = x1))
  intro ua ub
  exact (e143 ua ua).symm.trans (e143 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op (op x1 x0) x2) x1) (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
