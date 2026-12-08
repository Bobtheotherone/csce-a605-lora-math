import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op (op x2 x0) (op x3 x1)) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op (op x2 x0) (op x3 x1)) x1)))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x3 x0)) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 x0) (op (op (op x2 x1) (op x3 x0)) x0)))) = x1)
  have e7 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op x0 x4) x0) (op (op (op x2 (op x0 x4)) (op x3 x0)) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op h x0) (op (op (op x2 h) (op x3 x0)) x0))), (e4 x0 h x2 x3)⟩) (op x0 (op (op (op x0 x4) x0) (op (op (op x2 (op x0 x4)) (op x3 x0)) x0))) x4 (e4 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) (op (op (op x0 x0) (op x0 x1)) x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op (op (op x0 x0) (op x0 x1)) x1))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op x1 x0) (op (op (op x1 x1) (op x1 x0)) x0))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 x0) (op (op (op x1 x1) (op x1 x0)) x0)))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op x0 x1) x0) (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x0)) x0)))).trans ((e7 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op x0 x1) x0) (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x0)) x0))) = x1))
  have e13 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op x0 x4)) x0) (op (op (op x2 (op x0 (op x0 x4))) (op x3 x0)) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op h x0) (op (op (op x2 h) (op x3 x0)) x0)), (e4 x0 h x2 x3)⟩) (op (op (op x0 (op x0 x4)) x0) (op (op (op x2 (op x0 (op x0 x4))) (op x3 x0)) x0)) x4 (e4 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op (op (op x0 x0) (op x0 x1)) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op (op x0 x0) (op x0 x1)) x1)), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op (op x0 x0) (op x0 x1)) x1)) = (d2 x0 x1) := fun x0 x1 => ((e14 x0 x1).symm : (op (op x0 x1) (op (op (op x0 x0) (op x0 x1)) x1)) = (d2 x0 x1))
  have e16 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e14 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op (op x1 x0) (op (op (op x1 x1) (op x1 x0)) x0))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 x0) (op (op (op x1 x1) (op x1 x0)) x0)))) = x1))
  have e17 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e14 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op (op x0 (op x0 x1)) x0) (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) (op (op x0 (op x0 x1)) x0)) x0))).trans ((e13 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (op (op x0 (op x0 x1)) x0) (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) (op (op x0 (op x0 x1)) x0)) x0)) = x1))
  have e32 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e11 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e16 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e36 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e10 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e17 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e45 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e32 x1 x0).symm) : (d1 (d1 x0 x1) x1) = (d1 (op x1 (d2 x0 x1)) x1)).trans ((e11 x1 (d2 x0 x1)) : (d1 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e48 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op x0 x0) (op (d2 x1 x0) x0)))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x0 x0) (op h x0))))) (e15 x1 x0).symm) : (op x0 (op x0 (op (op x0 x0) (op (d2 x1 x0) x0)))) = (op x0 (op x0 (op (op x0 x0) (op (op (op x1 x0) (op (op (op x1 x1) (op x1 x0)) x0)) x0))))).trans ((e4 x0 x0 x1 (op (op x1 x1) (op x1 x0))) : (op x0 (op x0 (op (op x0 x0) (op (op (op x1 x0) (op (op (op x1 x1) (op x1 x0)) x0)) x0)))) = x0))
  have e58 : ∀ (x0 x1 : M), (op (op x0 x0) (op (d2 x1 x0) x0)) = (d2 x0 x0) := fun x0 x1 => ((((e11 x0 (op (op x0 x0) (op (d2 x1 x0) x0))).symm : (op (op x0 x0) (op (d2 x1 x0) x0)) = (d1 (op x0 (op (op x0 x0) (op (d2 x1 x0) x0))) x0)).trans ((e36 x0 (op x0 (op (op x0 x0) (op (d2 x1 x0) x0)))).symm : (d1 (op x0 (op (op x0 x0) (op (d2 x1 x0) x0))) x0) = (d2 (op x0 (op x0 (op (op x0 x0) (op (d2 x1 x0) x0)))) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e48 x0 x1)) : (d2 (op x0 (op x0 (op (op x0 x0) (op (d2 x1 x0) x0)))) x0) = (d2 x0 x0)))
  have e63 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 (d2 x1 x1) (op x1 x1)) := fun x0 x1 => (((e11 (op x1 x1) (op (d2 x0 x1) x1)).symm : (op (d2 x0 x1) x1) = (d1 (op (op x1 x1) (op (d2 x0 x1) x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e58 x1 x0)) : (d1 (op (op x1 x1) (op (d2 x0 x1) x1)) (op x1 x1)) = (d1 (d2 x1 x1) (op x1 x1))))
  have e64 : ∀ (x0 x1 : M), (op (op x0 x0) (op (d1 x1 x0) x0)) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x0))) (e36 x0 x1).symm) : (op (op x0 x0) (op (d1 x1 x0) x0)) = (op (op x0 x0) (op (d2 (op x0 x1) x0) x0))).trans ((e58 x0 (op x0 x1)) : (op (op x0 x0) (op (d2 (op x0 x1) x0) x0)) = (d2 x0 x0)))
  have e78 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x0))) (e11 x0 x1).symm) : (op (op x0 x0) (op x1 x0)) = (op (op x0 x0) (op (d1 (op x0 x1) x0) x0))).trans ((e64 x0 (op x0 x1)) : (op (op x0 x0) (op (d1 (op x0 x1) x0) x0)) = (d2 x0 x0)))
  have e86 : ∀ (x0 x1 : M), (op x0 x1) = (d1 (d2 x1 x1) (op x1 x1)) := fun x0 x1 => (((e11 (op x1 x1) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x1 x1) (op x0 x1)) (op x1 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e78 x1 x0)) : (d1 (op (op x1 x1) (op x0 x1)) (op x1 x1)) = (d1 (d2 x1 x1) (op x1 x1))))
  have e101 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op (d2 x2 x1) x1) := fun x0 x1 x2 => (((e86 x0 x1) : (op x0 x1) = (d1 (d2 x1 x1) (op x1 x1))).trans ((e63 x2 x1).symm : (d1 (d2 x1 x1) (op x1 x1)) = (op (d2 x2 x1) x1)))
  have e107 : ∀ (x0 x1 x2 : M), (d1 (op (d2 x0 x1) x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e101 x2 x1 x0).symm) : (d1 (op (d2 x0 x1) x1) x2) = (d1 (op x2 x1) x2)).trans ((e11 x2 x1) : (d1 (op x2 x1) x2) = x1))
  have e113 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (d2 x2 x1) x1)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e101 (op (op x0 x0) (op x0 x1)) x1 x2).symm) : (op (op x0 x1) (op (d2 x2 x1) x1)) = (op (op x0 x1) (op (op (op x0 x0) (op x0 x1)) x1))).trans ((e15 x0 x1) : (op (op x0 x1) (op (op (op x0 x0) (op x0 x1)) x1)) = (d2 x0 x1)))
  have e119 : ∀ (x0 x2 x3 : M), (op (d2 x0 (d1 x3 x2)) (d1 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op (d2 x0 h) h), (e107 x0 h x2)⟩) (op (d2 x0 (d1 x3 x2)) (d1 x3 x2)) x3 (e107 x0 (d1 x3 x2) x2)
  obtain ⟨d3, e120⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (d2 x0 x0) x0) := ⟨fun x0 => (op (d2 x0 x0) x0), fun x0 => rfl⟩
  have e122 : ∀ (x0 x1 : M), (d1 (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e120 x0)) : (d1 (d3 x0) x1) = (d1 (op (d2 x0 x0) x0) x1)).trans ((e107 x0 x0 x1) : (d1 (op (d2 x0 x0) x0) x1) = x0))
  have e123 : ∀ (x0 x1 : M), (d3 (d1 x0 x1)) = x0 := fun x0 x1 => (((e120 (d1 x0 x1)) : (d3 (d1 x0 x1)) = (op (d2 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1))).trans ((e119 (d1 x0 x1) x1 x0) : (op (d2 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) = x0))
  have e128 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e122 x1 x0).symm) : (op x0 x1) = (op x0 (d1 (d3 x1) x0))).trans ((e10 x0 (d3 x1)) : (op x0 (d1 (d3 x1) x0)) = (d3 x1)))
  have e129 : ∀ (x0 x1 : M), (d2 (d3 x0) x1) = (d1 x0 x1) := fun x0 x1 => (((e45 (d3 x0) x1).symm : (d2 (d3 x0) x1) = (d1 (d1 (d3 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e122 x0 x1)) : (d1 (d1 (d3 x0) x1) x1) = (d1 x0 x1)))
  have e131 : ∀ (x0 x1 : M), (d3 (d2 x0 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h)) (e45 x0 x1).symm) : (d3 (d2 x0 x1)) = (d3 (d1 (d1 x0 x1) x1))).trans ((e123 (d1 x0 x1) x1) : (d3 (d1 (d1 x0 x1) x1)) = (d1 x0 x1)))
  have e134 : ∀ (x0 x1 : M), (d2 x0 x0) = (d3 (op x1 x0)) := fun x0 x1 => (((e123 (d2 x0 x0) (op x0 x0)).symm : (d2 x0 x0) = (d3 (d1 (d2 x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e86 x1 x0).symm) : (d3 (d1 (d2 x0 x0) (op x0 x0))) = (d3 (op x1 x0))))
  have e147 : ∀ (x0 : M), (d2 x0 x0) = (d3 (d3 x0)) := fun x0 => (((e134 x0 x0) : (d2 x0 x0) = (d3 (op x0 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e128 x0 x0)) : (d3 (op x0 x0)) = (d3 (d3 x0))))
  have e150 : ∀ (x0 : M), (d1 x0 x0) = (d3 (d3 (d3 x0))) := fun x0 => (((e131 x0 x0).symm : (d1 x0 x0) = (d3 (d2 x0 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e147 x0)) : (d3 (d2 x0 x0)) = (d3 (d3 (d3 x0)))))
  have e153 : ∀ (x0 : M), (d3 (d3 (d3 (d3 x0)))) = x0 := fun x0 => (((e150 (d3 x0)).symm : (d3 (d3 (d3 (d3 x0)))) = (d1 (d3 x0) (d3 x0))).trans ((e122 x0 (d3 x0)) : (d1 (d3 x0) (d3 x0)) = x0))
  have e158 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 (d3 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e153 x0).symm) : (d2 x0 x1) = (d2 (d3 (d3 (d3 (d3 x0)))) x1)).trans ((e129 (d3 (d3 (d3 x0))) x1) : (d2 (d3 (d3 (d3 (d3 x0)))) x1) = (d1 (d3 (d3 (d3 x0))) x1))).trans ((e122 (d3 (d3 x0)) x1) : (d1 (d3 (d3 (d3 x0))) x1) = (d3 (d3 x0))))
  have e162 : ∀ (x0 x1 : M), (d3 (d3 x0)) = (d3 (d3 x1)) := fun x0 x1 => (((((((e128 (d3 x0) (d3 x0)).symm : (d3 (d3 x0)) = (op (d3 x0) (d3 x0))).trans ((congrArg (fun (h : M) => (op (d3 x0) h)) (e128 (d3 (d3 x0)) x0).symm) : (op (d3 x0) (d3 x0)) = (op (d3 x0) (op (d3 (d3 x0)) x0)))).trans ((congrArg (fun (h : M) => (op (d3 x0) (op h x0))) (e158 x0 x0).symm) : (op (d3 x0) (op (d3 (d3 x0)) x0)) = (op (d3 x0) (op (d2 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op h (op (d2 x0 x0) x0))) (e128 x1 x0).symm) : (op (d3 x0) (op (d2 x0 x0) x0)) = (op (op x1 x0) (op (d2 x0 x0) x0)))).trans ((e113 x1 x0 x0) : (op (op x1 x0) (op (d2 x0 x0) x0)) = (d2 x1 x0))).trans ((e158 x1 x0) : (d2 x1 x0) = (d3 (d3 x1))))
  have e166 : ∀ (x0 x1 : M), (d3 (d3 x0)) = x1 := fun x0 x1 => ((((e162 (d3 (d3 x1)) x0).symm : (d3 (d3 x0)) = (d3 (d3 (d3 (d3 x1))))).trans ((congrArg (fun (h : M) => (d3 h)) (e150 x1).symm) : (d3 (d3 (d3 (d3 x1)))) = (d3 (d1 x1 x1)))).trans ((e123 x1 x1) : (d3 (d1 x1 x1)) = x1))
  intro ua ub
  exact (e166 ua ua).symm.trans (e166 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op (op x2 x0) (op x3 x1)) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
