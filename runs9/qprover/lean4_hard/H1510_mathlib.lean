import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x1 x1)) x1) x0) (op x1 (op x1 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x1 x1)) x1) x0) (op x1 (op x1 x2))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) (op x0 x0)) x0) x1) (op x0 (op x0 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x0) (op x0 x0)) x0) x1) (op x0 (op x0 x2))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) (op x0 x0)) x0) (op x3 (op x0 (op x0 x2)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 (op x0 x2)))) (fun (h : M) => ⟨(op (op (op (op x0 x0) (op x0 x0)) x0) h), (e2 x0 h x2)⟩) (op (op (op (op x0 x0) (op x0 x0)) x0) (op x3 (op x0 (op x0 x2)))) x3 (e2 x0 (op x3 (op x0 (op x0 x2))) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x1) (op x1 x1)) x1) x0) := ⟨fun x0 x1 => (op (op (op (op x1 x1) (op x1 x1)) x1) x0), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op (op (op x0 x0) (op x0 x0)) x0) x1) = (d1 x1 x0) := fun x0 x1 => ((e4 x1 x0).symm : (op (op (op (op x0 x0) (op x0 x0)) x0) x1) = (d1 x1 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x1 (op x1 x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 x2)))) (e4 x0 x1)) : (op (d1 x0 x1) (op x1 (op x1 x2))) = (op (op (op (op (op x1 x1) (op x1 x1)) x1) x0) (op x1 (op x1 x2)))).trans ((e2 x1 x0 x2) : (op (op (op (op (op x1 x1) (op x1 x1)) x1) x0) (op x1 (op x1 x2))) = x0))
  have e7 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op x1 x2))) x1) = x0 := fun x0 x1 x2 => (((e4 (op x0 (op x1 (op x1 x2))) x1) : (d1 (op x0 (op x1 (op x1 x2))) x1) = (op (op (op (op x1 x1) (op x1 x1)) x1) (op x0 (op x1 (op x1 x2))))).trans ((e3 x1 x2 x0) : (op (op (op (op x1 x1) (op x1 x1)) x1) (op x0 (op x1 (op x1 x2)))) = x0))
  have e13 : ∀ (x1 x2 x3 : M), (op (d1 x3 x1) (op x1 (op x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h (op x1 (op x1 x2))), (e7 h x1 x2)⟩) (op (d1 x3 x1) (op x1 (op x1 x2))) x3 (e7 (d1 x3 x1) x1 x2)
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d2 x0 x1) := fun x0 x1 => ((e14 x0 x1).symm : (op x0 (op x1 (op x1 x0))) = (d2 x0 x1))
  have e16 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e14 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (op x1 (op x1 x0))) x1)).trans ((e7 x0 x1 x0) : (d1 (op x0 (op x1 (op x1 x0))) x1) = x0))
  have e17 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e14 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (d1 x0 x1) (op x1 (op x1 (d1 x0 x1))))).trans ((e13 x1 (d1 x0 x1) x0) : (op (d1 x0 x1) (op x1 (op x1 (d1 x0 x1)))) = x0))
  have e19 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 (op (d1 x1 x2) h)) (d1 x1 x2))) (e6 x1 x2 x0).symm) : (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2)) = (d1 (op x0 (op (d1 x1 x2) (op (d1 x1 x2) (op x2 (op x2 x0))))) (d1 x1 x2))).trans ((e7 x0 (d1 x1 x2) (op x2 (op x2 x0))) : (d1 (op x0 (op (d1 x1 x2) (op (d1 x1 x2) (op x2 (op x2 x0))))) (d1 x1 x2)) = x0))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x1 x2))) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 x2)))) (e16 x0 x1).symm) : (op x0 (op x1 (op x1 x2))) = (op (d1 (d2 x0 x1) x1) (op x1 (op x1 x2)))).trans ((e6 (d2 x0 x1) x1 x2) : (op (d1 (d2 x0 x1) x1) (op x1 (op x1 x2))) = (d2 x0 x1)))
  have e30 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d2 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e15 x1 x1).symm) : (op (d1 x0 x1) (d2 x1 x1)) = (op (d1 x0 x1) (op x1 (op x1 (op x1 x1))))).trans ((e6 x0 x1 (op x1 x1)) : (op (d1 x0 x1) (op x1 (op x1 (op x1 x1)))) = x0))
  have e32 : ∀ (x0 x1 : M), (d1 (op x0 (d2 x1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) x1)) (e15 x1 x1).symm) : (d1 (op x0 (d2 x1 x1)) x1) = (d1 (op x0 (op x1 (op x1 (op x1 x1)))) x1)).trans ((e7 x0 x1 (op x1 x1)) : (d1 (op x0 (op x1 (op x1 (op x1 x1)))) x1) = x0))
  have e43 : ∀ (x0 x1 : M), (op x0 (d2 x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1 x1))) (e16 x0 x1).symm) : (op x0 (d2 x1 x1)) = (op (d1 (d2 x0 x1) x1) (d2 x1 x1))).trans ((e30 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (d2 x1 x1)) = (d2 x0 x1)))
  have e46 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x0) x1) x0) = (op (op (op x1 x1) (op x1 x1)) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e5 x1 (d2 x0 x0)).symm) : (d1 (d1 (d2 x0 x0) x1) x0) = (d1 (op (op (op (op x1 x1) (op x1 x1)) x1) (d2 x0 x0)) x0)).trans ((e32 (op (op (op x1 x1) (op x1 x1)) x1) x0) : (d1 (op (op (op (op x1 x1) (op x1 x1)) x1) (d2 x0 x0)) x0) = (op (op (op x1 x1) (op x1 x1)) x1)))
  obtain ⟨d3, e71⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op x0 (op (d1 x1 x2) x1)) := ⟨fun x0 x1 x2 => (op x0 (op (d1 x1 x2) x1)), fun x0 x1 x2 => rfl⟩
  have e73 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1 x2) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d1 x1 x2))) (e71 x0 x1 x2)) : (d1 (d3 x0 x1 x2) (d1 x1 x2)) = (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2))).trans ((e19 x0 x1 x2) : (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2)) = x0))
  have e82 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (d3 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x1 x2))) (e73 x0 x1 x2).symm) : (d2 x0 (d1 x1 x2)) = (d2 (d1 (d3 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2))).trans ((e17 (d3 x0 x1 x2) (d1 x1 x2)) : (d2 (d1 (d3 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2)) = (d3 x0 x1 x2)))
  have e144 : ∀ (x0 x1 x2 : M), (op (d1 (d1 (d2 x0 x0) x1) x0) x2) = (d1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e46 x0 x1)) : (op (d1 (d1 (d2 x0 x0) x1) x0) x2) = (op (op (op (op x1 x1) (op x1 x1)) x1) x2)).trans ((e5 x1 x2) : (op (op (op (op x1 x1) (op x1 x1)) x1) x2) = (d1 x2 x1)))
  have e159 : ∀ (x0 x1 : M), (op (d1 x0 x0) x1) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 h x0) x1)) (e16 x0 x0).symm) : (op (d1 x0 x0) x1) = (op (d1 (d1 (d2 x0 x0) x0) x0) x1)).trans ((e144 x0 x0 x1) : (op (d1 (d1 (d2 x0 x0) x0) x0) x1) = (d1 x1 x0)))
  have e174 : ∀ (x0 x1 : M), (d1 (d2 x0 x0) x1) = (d2 (d1 x1 x1) x0) := fun x0 x1 => (((e159 x1 (d2 x0 x0)).symm : (d1 (d2 x0 x0) x1) = (op (d1 x1 x1) (d2 x0 x0))).trans ((e43 (d1 x1 x1) x0) : (op (d1 x1 x1) (d2 x0 x0)) = (d2 (d1 x1 x1) x0)))
  have e176 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d1 x1 x2) x2)) = (d3 x0 x2 x2) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 (d1 h x2))) (e159 x2 x1).symm) : (op x0 (d1 (d1 x1 x2) x2)) = (op x0 (d1 (op (d1 x2 x2) x1) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e159 x2 (op (d1 x2 x2) x1)).symm) : (op x0 (d1 (op (d1 x2 x2) x1) x2)) = (op x0 (op (d1 x2 x2) (op (d1 x2 x2) x1))))).trans ((e22 x0 (d1 x2 x2) x1) : (op x0 (op (d1 x2 x2) (op (d1 x2 x2) x1))) = (d2 x0 (d1 x2 x2)))).trans ((e82 x0 x2 x2) : (d2 x0 (d1 x2 x2)) = (d3 x0 x2 x2)))
  have e197 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 (d2 (d1 x1 x1) x0) x1) := fun x0 x1 => (((e17 (d2 x0 x0) x1).symm : (d2 x0 x0) = (d2 (d1 (d2 x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e174 x0 x1)) : (d2 (d1 (d2 x0 x0) x1) x1) = (d2 (d2 (d1 x1 x1) x0) x1)))
  have e223 : ∀ (x0 x1 : M), (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e197 x1 x0).symm) : (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1) = (d1 (d2 x1 x1) x1)).trans ((e16 x1 x1) : (d1 (d2 x1 x1) x1) = x1))
  have e249 : ∀ (x0 x1 x2 : M), (d3 x0 x1 x1) = (op x0 (d1 x2 x1)) := fun x0 x1 x2 => (((e176 x0 (d2 x2 x1) x1).symm : (d3 x0 x1 x1) = (op x0 (d1 (d1 (d2 x2 x1) x1) x1))).trans ((congrArg (fun (h : M) => (op x0 (d1 h x1))) (e16 x2 x1)) : (op x0 (d1 (d1 (d2 x2 x1) x1) x1)) = (op x0 (d1 x2 x1))))
  have e260 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x0 x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x2).symm) : (op x0 x1) = (op x0 (d1 (d2 x1 x2) x2))).trans ((e249 x0 x2 (d2 x1 x2)).symm : (op x0 (d1 (d2 x1 x2) x2)) = (d3 x0 x2 x2)))
  have e278 : ∀ (x0 x1 : M), (d3 x0 x1 x1) = (op x0 x1) := fun x0 x1 => (((e249 x0 x1 (d2 (d2 (d1 x0 x0) x1) x0)) : (d3 x0 x1 x1) = (op x0 (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e223 x0 x1)) : (op x0 (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1)) = (op x0 x1)))
  have e302 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((e260 x0 x1 x2) : (op x0 x1) = (d3 x0 x2 x2)).trans ((e278 x0 x2) : (d3 x0 x2 x2) = (op x0 x2)))
  have e303 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e5 x1 x0).symm : (d1 x0 x1) = (op (op (op (op x1 x1) (op x1 x1)) x1) x0)).trans ((e302 (op (op (op x1 x1) (op x1 x1)) x1) x0 x2) : (op (op (op (op x1 x1) (op x1 x1)) x1) x0) = (op (op (op (op x1 x1) (op x1 x1)) x1) x2))).trans ((e5 x1 x2) : (op (op (op (op x1 x1) (op x1 x1)) x1) x2) = (d1 x2 x1)))
  have e317 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = x2 := fun x0 x1 x2 => (((e303 (d2 x2 x1) x1 x0).symm : (d1 x0 x1) = (d1 (d2 x2 x1) x1)).trans ((e16 x2 x1) : (d1 (d2 x2 x1) x1) = x2))
  intro ua ub
  exact (e317 ua ua ua).symm.trans (e317 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x1 x1)) x1) x0) (op x1 (op x1 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
