import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 x0) (op x1 (op x0 (op (op x2 x3) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 x0) (op x1 (op x0 (op (op x2 x3) x1))))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 x1) (op x0 (op x1 (op (op x2 x3) x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x0 x1) (op x0 (op x1 (op (op x2 x3) x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x0 x4)) (op x0 (op (op x0 x4) (op (op x2 x3) x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 h) (op x0 (op h (op (op x2 x3) x0)))), (e2 x0 h x2 x3)⟩) (op (op x0 (op x0 x4)) (op x0 (op (op x0 x4) (op (op x2 x3) x0)))) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op x1 (op x0 (op (op x0 x0) x1)))) := ⟨fun x0 x1 => (op (op x1 x0) (op x1 (op x0 (op (op x0 x0) x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x0 x1) (op x0 (op x1 (op (op x1 x1) x0)))))).trans ((e2 x0 x1 x1 x1) : (op x0 (op (op x0 x1) (op x0 (op x1 (op (op x1 x1) x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 (op x0 x1)) (op x0 (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) x0))))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 (op x0 x1)) (op x0 (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) x0)))) = x1))
  have e11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x1) (op x0 (op x1 (op h x0)))))) (e2 x0 x2 x0 x0).symm) : (op x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))) = (op x0 (op (op x0 x1) (op x0 (op x1 (op (op x0 (op (op x0 x2) (op x0 (op x2 (op (op x0 x0) x0))))) x0)))))).trans ((e2 x0 x1 x0 (op (op x0 x2) (op x0 (op x2 (op (op x0 x0) x0))))) : (op x0 (op (op x0 x1) (op x0 (op x1 (op (op x0 (op (op x0 x2) (op x0 (op x2 (op (op x0 x0) x0))))) x0))))) = x1))
  have e35 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (op x1 (op x2 x0)))) = (d1 x1 x0) := fun x0 x1 x2 => (((e7 x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))).symm : (op (op x0 x1) (op x0 (op x1 (op x2 x0)))) = (d1 (op x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e11 x0 x1 x2)) : (d1 (op x0 (op (op x0 x1) (op x0 (op x1 (op x2 x0))))) x0) = (d1 x1 x0)))
  have e44 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (d1 (d1 x1 x0) (op x0 x1)) := fun x0 x1 x2 => (((e7 (op x0 x1) (op x0 (op x1 (op x2 x0)))).symm : (op x0 (op x1 (op x2 x0))) = (d1 (op (op x0 x1) (op x0 (op x1 (op x2 x0)))) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e35 x0 x1 x2)) : (d1 (op (op x0 x1) (op x0 (op x1 (op x2 x0)))) (op x0 x1)) = (d1 (d1 x1 x0) (op x0 x1))))
  have e46 : ∀ (x0 : M), (op (op (op x0 x0) x0) (d1 x0 x0)) = (d1 x0 (op x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (op (op (op x0 x0) x0) h)) (e35 x0 x0 x0).symm) : (op (op (op x0 x0) x0) (d1 x0 x0)) = (op (op (op x0 x0) x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0)))))).trans ((e35 (op x0 x0) x0 x0) : (op (op (op x0 x0) x0) (op (op x0 x0) (op x0 (op x0 (op x0 x0))))) = (d1 x0 (op x0 x0))))
  have e52 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d1 (d1 x0 x2) (op x2 x0)) x2) := fun x0 x1 x2 => (((e7 x2 (op x0 (op x1 x2))).symm : (op x0 (op x1 x2)) = (d1 (op x2 (op x0 (op x1 x2))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e44 x2 x0 x1)) : (d1 (op x2 (op x0 (op x1 x2))) x2) = (d1 (d1 (d1 x0 x2) (op x2 x0)) x2)))
  have e76 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x3 x2)) := fun x0 x1 x2 x3 => ((((e7 x2 (op x0 (op x1 x2))).symm : (op x0 (op x1 x2)) = (d1 (op x2 (op x0 (op x1 x2))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e44 x2 x0 x1)) : (d1 (op x2 (op x0 (op x1 x2))) x2) = (d1 (d1 (d1 x0 x2) (op x2 x0)) x2))).trans ((e52 x0 x3 x2).symm : (d1 (d1 (d1 x0 x2) (op x2 x0)) x2) = (op x0 (op x3 x2))))
  have e86 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e7 x0 (op x0 x1)).symm : (op x0 x1) = (d1 (op x0 (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e76 x0 x2 x1 x0).symm) : (d1 (op x0 (op x0 x1)) x0) = (d1 (op x0 (op x2 x1)) x0))).trans ((e7 x0 (op x2 x1)) : (d1 (op x0 (op x2 x1)) x0) = (op x2 x1)))
  have e103 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => (((e86 x2 (d1 x1 x2) x0).symm : (op x0 (d1 x1 x2)) = (op x2 (d1 x1 x2))).trans ((e6 x2 x1) : (op x2 (d1 x1 x2)) = x1))
  have e104 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e86 x2 x1 x0).symm) : (d1 (op x0 x1) x2) = (d1 (op x2 x1) x2)).trans ((e7 x2 x1) : (d1 (op x2 x1) x2) = x1))
  have e105 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x2 (op x3 x1)))) = (d1 x2 x1) := fun x0 x1 x2 x3 => (((e86 (op x1 x2) (op x1 (op x2 (op x3 x1))) x0).symm : (op x0 (op x1 (op x2 (op x3 x1)))) = (op (op x1 x2) (op x1 (op x2 (op x3 x1))))).trans ((e35 x1 x2 x3) : (op (op x1 x2) (op x1 (op x2 (op x3 x1)))) = (d1 x2 x1)))
  have e109 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1)) = (d1 x1 (op x1 x1)) := fun x0 x1 => (((e86 (op (op x1 x1) x1) (d1 x1 x1) x0).symm : (op x0 (d1 x1 x1)) = (op (op (op x1 x1) x1) (d1 x1 x1))).trans ((e46 x1) : (op (op (op x1 x1) x1) (d1 x1 x1)) = (d1 x1 (op x1 x1))))
  have e116 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e103 x1 x0 x2).symm) : (d1 x0 x1) = (d1 (op x1 (d1 x0 x2)) x1)).trans ((e7 x1 (d1 x0 x2)) : (d1 (op x1 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e130 : ∀ (x0 : M), (d1 x0 (op x0 x0)) = x0 := fun x0 => (((e109 x0 x0).symm : (d1 x0 (op x0 x0)) = (op x0 (d1 x0 x0))).trans ((e103 x0 x0 x0) : (op x0 (d1 x0 x0)) = x0))
  have e133 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => ((((e130 (op x0 x1)).symm : (op x0 x1) = (d1 (op x0 x1) (op (op x0 x1) (op x0 x1)))).trans ((congrArg (fun (h : M) => (d1 (op x0 x1) h)) (e76 (op x0 x1) x0 x1 x0)) : (d1 (op x0 x1) (op (op x0 x1) (op x0 x1))) = (d1 (op x0 x1) (op (op x0 x1) (op x0 x1))))).trans ((e104 x0 x1 (op (op x0 x1) (op x0 x1))) : (d1 (op x0 x1) (op (op x0 x1) (op x0 x1))) = x1))
  have e136 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((e116 x0 (op x0 x0) x1).symm : (d1 x0 x1) = (d1 x0 (op x0 x0))).trans ((e130 x0) : (d1 x0 (op x0 x0)) = x0))
  have e137 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((e133 x0 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op x0 h)) (e133 x0 x0).symm) : (op x0 x0) = (op x0 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e133 x1 x0).symm) : (op x0 (op x0 x0)) = (op x0 (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op x1 h)))) (e133 x0 x0).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op x1 (op x0 x0)))))).trans ((e105 x0 x0 x1 x0) : (op x0 (op x0 (op x1 (op x0 x0)))) = (d1 x1 x0))).trans ((e136 x1 x0) : (d1 x1 x0) = x1))
  intro ua ub
  exact (e137 ua ua).symm.trans (e137 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 x0) (op x1 (op x0 (op (op x2 x3) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
