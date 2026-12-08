import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op x2 x3) x0)) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op x2 x3) x0)) (op (op x1 x1) x1))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op x2 x3) x1)) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op x2 x3) x1)) (op (op x0 x0) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d1 x1 x2 x3) (op (op x0 x0) x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (e9 x1 x2 x3).symm) : (op x0 (op (d1 x1 x2 x3) (op (op x0 x0) x0))) = (op x0 (op (op x1 (op (op x2 x3) x1)) (op (op x0 x0) x0)))).trans ((e4 x0 x1 x2 x3) : (op x0 (op (op x1 (op (op x2 x3) x1)) (op (op x0 x0) x0))) = x1))
  have e17 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op x0 x4) x2 x3) (op (op x0 x0) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2 x3) (op (op x0 x0) x0)), (e16 x0 h x2 x3)⟩) (op (d1 (op x0 x4) x2 x3) (op (op x0 x0) x0)) x4 (e16 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x0) (op (op x1 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x0 x0) (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1 x1) (op (op x0 x0) x0)))).trans ((e16 x0 x1 x1 x1) : (op x0 (op (d1 x1 x1 x1) (op (op x0 x0) x0))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1) (op x0 x1)) (op (op x0 x0) x0))).trans ((e17 x0 (op x0 x1) (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1) (op x0 x1)) (op (op x0 x0) x0)) = x1))
  have e23 : ∀ (x0 x2 x3 x4 : M), (d1 (op x0 (op x4 (op (op x0 x0) x0))) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (fun (h : M) => ⟨(d1 h x2 x3), (e16 x0 h x2 x3)⟩) (d1 (op x0 (op x4 (op (op x0 x0) x0))) x2 x3) x4 (e16 x0 (op x0 (op x4 (op (op x0 x0) x0))) x2 x3)
  have e24 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x1 (op (op x0 x0) x0))) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e23 x0 x2 x3 x1) : (d1 (op x0 (op x1 (op (op x0 x0) x0))) x2 x3) = x1)
  have e31 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = (d1 x0 x2 (d2 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e20 x2 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x2 (d2 x1 x2)) x0))).trans ((e9 x0 x2 (d2 x1 x2)) : (op x0 (op (op x2 (d2 x1 x2)) x0)) = (d1 x0 x2 (d2 x1 x2))))
  have e45 : ∀ (x0 x1 x2 : M), (d1 (op x0 (d1 x0 x0 x0)) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x1 x2)) (e9 x0 x0 x0).symm) : (d1 (op x0 (d1 x0 x0 x0)) x1 x2) = (d1 (op x0 (op x0 (op (op x0 x0) x0))) x1 x2)).trans ((e24 x0 x0 x1 x2) : (d1 (op x0 (op x0 (op (op x0 x0) x0))) x1 x2) = x0))
  have e59 : ∀ (x1 x2 x3 : M), (op (d1 x3 x1 x2) (d1 (d1 x3 x1 x2) (d1 x3 x1 x2) (d1 x3 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x1 x2)) (fun (h : M) => ⟨(op h (d1 h h h)), (e45 h x1 x2)⟩) (op (d1 x3 x1 x2) (d1 (d1 x3 x1 x2) (d1 x3 x1 x2) (d1 x3 x1 x2))) x3 (e45 (d1 x3 x1 x2) x1 x2)
  obtain ⟨d3, e60⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (d1 x0 x0 x0)) := ⟨fun x0 => (op x0 (d1 x0 x0 x0)), fun x0 => rfl⟩
  have e61 : ∀ (x0 : M), (op x0 (d1 x0 x0 x0)) = (d3 x0) := fun x0 => ((e60 x0).symm : (op x0 (d1 x0 x0 x0)) = (d3 x0))
  have e62 : ∀ (x0 x1 x2 : M), (d1 (d3 x0) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e60 x0)) : (d1 (d3 x0) x1 x2) = (d1 (op x0 (d1 x0 x0 x0)) x1 x2)).trans ((e45 x0 x1 x2) : (d1 (op x0 (d1 x0 x0 x0)) x1 x2) = x0))
  have e63 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2)) = x0 := fun x0 x1 x2 => (((e60 (d1 x0 x1 x2)) : (d3 (d1 x0 x1 x2)) = (op (d1 x0 x1 x2) (d1 (d1 x0 x1 x2) (d1 x0 x1 x2) (d1 x0 x1 x2)))).trans ((e59 x1 x2 x0) : (op (d1 x0 x1 x2) (d1 (d1 x0 x1 x2) (d1 x0 x1 x2) (d1 x0 x1 x2))) = x0))
  have e72 : ∀ (x0 x1 : M), (op x0 (op x1 (op (op x0 x0) x0))) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) x0)))) (e62 x1 x0 x0).symm) : (op x0 (op x1 (op (op x0 x0) x0))) = (op x0 (op (d1 (d3 x1) x0 x0) (op (op x0 x0) x0)))).trans ((e16 x0 (d3 x1) x0 x0) : (op x0 (op (d1 (d3 x1) x0 x0) (op (op x0 x0) x0))) = (d3 x1)))
  have e83 : ∀ (x0 : M), (op (d3 x0) x0) = (d3 (d3 x0)) := fun x0 => (((congrArg (fun (h : M) => (op (d3 x0) h)) (e62 x0 (d3 x0) (d3 x0)).symm) : (op (d3 x0) x0) = (op (d3 x0) (d1 (d3 x0) (d3 x0) (d3 x0)))).trans ((e61 (d3 x0)) : (op (d3 x0) (d1 (d3 x0) (d3 x0) (d3 x0))) = (d3 (d3 x0))))
  have e113 : ∀ (x0 x1 : M), (d3 (op x0 (op x1 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h)) (e31 x0 x1 x0)) : (d3 (op x0 (op x1 x0))) = (d3 (d1 x0 x0 (d2 x1 x0)))).trans ((e63 x0 x0 (d2 x1 x0)) : (d3 (d1 x0 x0 (d2 x1 x0))) = x0))
  have e119 : ∀ (x1 x2 : M), (op (d3 x2) (op x1 (d3 x2))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(op h (op x1 h)), (e113 h x1)⟩) (op (d3 x2) (op x1 (d3 x2))) x2 (e113 (d3 x2) x1)
  obtain ⟨d4, e120⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e121 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d4 x0) := fun x0 => ((e120 x0).symm : (op x0 (op x0 x0)) = (d4 x0))
  have e122 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e120 x0)) : (d3 (d4 x0)) = (d3 (op x0 (op x0 x0)))).trans ((e113 x0 x0) : (d3 (op x0 (op x0 x0))) = x0))
  have e123 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e120 (d3 x0)) : (d4 (d3 x0)) = (op (d3 x0) (op (d3 x0) (d3 x0)))).trans ((e119 (d3 x0) x0) : (op (d3 x0) (op (d3 x0) (d3 x0))) = x0))
  have e128 : ∀ (x0 : M), (d3 (op x0 (d3 (d3 x0)))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 (op x0 h))) (e83 x0).symm) : (d3 (op x0 (d3 (d3 x0)))) = (d3 (op x0 (op (d3 x0) x0)))).trans ((e113 x0 (d3 x0)) : (d3 (op x0 (op (d3 x0) x0))) = x0))
  have e140 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d4 x0) := fun x0 x1 => (((e123 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d4 (d3 (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (d4 h)) (e113 x0 x1)) : (d4 (d3 (op x0 (op x1 x0)))) = (d4 x0)))
  have e144 : ∀ (x0 : M), (d2 (d4 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e121 x0).symm) : (d2 (d4 x0) x0) = (d2 (op x0 (op x0 x0)) x0)).trans ((e21 x0 (op x0 x0)) : (d2 (op x0 (op x0 x0)) x0) = (op x0 x0)))
  have e157 : ∀ (x0 : M), (op x0 (d3 (d3 x0))) = (d4 x0) := fun x0 => (((e123 (op x0 (d3 (d3 x0)))).symm : (op x0 (d3 (d3 x0))) = (d4 (d3 (op x0 (d3 (d3 x0)))))).trans ((congrArg (fun (h : M) => (d4 h)) (e128 x0)) : (d4 (d3 (op x0 (d3 (d3 x0))))) = (d4 x0)))
  have e167 : ∀ (x0 x1 : M), (op x0 x1) = (d2 (d4 x1) x1) := fun x0 x1 => (((e21 x1 (op x0 x1)).symm : (op x0 x1) = (d2 (op x1 (op x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e140 x1 x0)) : (d2 (op x1 (op x0 x1)) x1) = (d2 (d4 x1) x1)))
  have e172 : ∀ (x0 : M), (op x0 x0) = (d3 (d3 x0)) := fun x0 => ((((e144 x0).symm : (op x0 x0) = (d2 (d4 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e157 x0).symm) : (d2 (d4 x0) x0) = (d2 (op x0 (d3 (d3 x0))) x0))).trans ((e21 x0 (d3 (d3 x0))) : (d2 (op x0 (d3 (d3 x0))) x0) = (d3 (d3 x0))))
  have e176 : ∀ (x0 x1 : M), (op x0 x1) = (d3 (d3 x1)) := fun x0 x1 => ((((e167 x0 x1) : (op x0 x1) = (d2 (d4 x1) x1)).trans ((e144 x1) : (d2 (d4 x1) x1) = (op x1 x1))).trans ((e172 x1) : (op x1 x1) = (d3 (d3 x1))))
  have e177 : ∀ (x0 x1 : M), (d3 (d3 (d2 x0 x1))) = x0 := fun x0 x1 => (((e176 x1 (d2 x0 x1)).symm : (d3 (d3 (d2 x0 x1))) = (op x1 (d2 x0 x1))).trans ((e20 x1 x0) : (op x1 (d2 x0 x1)) = x0))
  have e182 : ∀ (x0 x1 : M), (d3 (d2 x0 x1)) = (d4 x0) := fun x0 x1 => (((e123 (d3 (d2 x0 x1))).symm : (d3 (d2 x0 x1)) = (d4 (d3 (d3 (d2 x0 x1))))).trans ((congrArg (fun (h : M) => (d4 h)) (e177 x0 x1)) : (d4 (d3 (d3 (d2 x0 x1)))) = (d4 x0)))
  have e197 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = (d4 (d4 x0)) := fun x0 => ((((congrArg (fun (h : M) => (d3 h)) (e176 x0 x0).symm) : (d3 (d3 (d3 x0))) = (d3 (op x0 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e144 x0).symm) : (d3 (op x0 x0)) = (d3 (d2 (d4 x0) x0)))).trans ((e182 (d4 x0) x0) : (d3 (d2 (d4 x0) x0)) = (d4 (d4 x0))))
  have e201 : ∀ (x0 x1 : M), (d3 x0) = (d3 x1) := fun x0 x1 => (((((((((congrArg (fun (h : M) => (d3 h)) (e122 x0).symm) : (d3 x0) = (d3 (d3 (d4 x0)))).trans ((e176 x0 (d4 x0)).symm : (d3 (d3 (d4 x0))) = (op x0 (d4 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e122 (d4 x0)).symm) : (op x0 (d4 x0)) = (op x0 (d3 (d4 (d4 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (d3 h))) (e197 x0).symm) : (op x0 (d3 (d4 (d4 x0)))) = (op x0 (d3 (d3 (d3 (d3 x0))))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e176 x1 (d3 (d3 x0))).symm) : (op x0 (d3 (d3 (d3 (d3 x0))))) = (op x0 (op x1 (d3 (d3 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op x1 h))) (e176 (d3 (d3 x0)) x0).symm) : (op x0 (op x1 (d3 (d3 x0)))) = (op x0 (op x1 (op (d3 (d3 x0)) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x1 (op h x0)))) (e176 x0 x0).symm) : (op x0 (op x1 (op (d3 (d3 x0)) x0))) = (op x0 (op x1 (op (op x0 x0) x0))))).trans ((e72 x0 x1) : (op x0 (op x1 (op (op x0 x0) x0))) = (d3 x1)))
  have e202 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => (((e201 (d4 x1) x0).symm : (d3 x0) = (d3 (d4 x1))).trans ((e122 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e202 ua ua).symm.trans (e202 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op x2 x3) x0)) (op (op x1 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
