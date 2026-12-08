import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x0)) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x0)) x0) (op x1 x3)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x2)) x2) (op x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) (op x0 x2)) x2) (op x0 x3)) x0) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) (op x1 x0)) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) (op x1 x0)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 x2)) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op x0 x1) (op x0 x2)) x2) = (d1 x2 x0 x1))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x3)) x1)) (e9 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) (op x1 x3)) x1) = (op (op (op (op (op x1 x2) (op x1 x0)) x0) (op x1 x3)) x1)).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 x2) (op x1 x0)) x0) (op x1 x3)) x1) = x0))
  have e18 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 x1) x1 x2) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 x3)), (e17 h x1 x2 x3)⟩) (op (d1 (op x4 x1) x1 x2) (op x1 x3)) x4 (e17 (op x4 x1) x1 x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) (op x1 x0)) = (d2 x0 x1) := fun x0 x1 => ((e19 x0 x1).symm : (op (d1 x0 x1 x0) (op x1 x0)) = (d2 x0 x1))
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) (op x1 x0)) x1)).trans ((e17 x0 x1 x0 x0) : (op (op (d1 x0 x1 x0) (op x1 x0)) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) (op x1 (op x0 x1)))).trans ((e18 x1 (op x0 x1) (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) (op x1 (op x0 x1))) = x0))
  have e24 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 (op x1 x3)) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x3)) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e17 h x1 x2 x3)⟩) (d1 (op (op x4 (op x1 x3)) x1) x1 x2) x4 (e17 (op (op x4 (op x1 x3)) x1) x1 x2 x3)
  have e25 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 x2)) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e24 x1 x3 x2 x0) : (d1 (op (op x0 (op x1 x2)) x1) x1 x3) = x0)
  have e61 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e9 x0 x1 x0).symm) : (d1 (d1 x0 x0 x1) x0 x2) = (d1 (op (op (op x0 x1) (op x0 x0)) x0) x0 x2)).trans ((e25 (op x0 x1) x0 x0 x2) : (d1 (op (op (op x0 x1) (op x0 x0)) x0) x0 x2) = (op x0 x1)))
  have e64 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1 x2)).trans ((e25 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e85 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e61 x0 x1 x0).symm : (op x0 x1) = (d1 (d1 x0 x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e64 x0 x0 x2 x1).symm) : (d1 (d1 x0 x0 x1) x0 x0) = (d1 (d1 x0 x0 x2) x0 x0))).trans ((e61 x0 x2 x0) : (d1 (d1 x0 x0 x2) x0 x0) = (op x0 x2)))
  have e93 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e85 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) x1)).trans ((e21 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e94 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e85 x0 x2 x1).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 x2) x2)).trans ((e22 x0 x2) : (d2 (op x0 x2) x2) = x0))
  have e95 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x0) x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e85 (d1 x0 x1 x0) (op x1 x0) x2).symm : (op (d1 x0 x1 x0) x2) = (op (d1 x0 x1 x0) (op x1 x0))).trans ((e20 x0 x1) : (op (d1 x0 x1 x0) (op x1 x0)) = (d2 x0 x1)))
  have e100 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 x1) x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 (op h x2) x2 x3)) (e85 x0 (op x2 x0) x1).symm) : (d1 (op (op x0 x1) x2) x2 x3) = (d1 (op (op x0 (op x2 x0)) x2) x2 x3)).trans ((e25 x0 x2 x0 x3) : (d1 (op (op x0 (op x2 x0)) x2) x2 x3) = x0))
  have e123 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x2) := fun x0 x1 x2 => (((e94 (d1 x0 x1 x0) (op x1 x0) x2).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) (op x1 x0)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e20 x0 x1)) : (d2 (op (d1 x0 x1 x0) (op x1 x0)) x2) = (d2 (d2 x0 x1) x2)))
  have e147 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1 x2) x3) = (d2 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x3)) (e64 x0 x1 x0 x2).symm) : (op (d1 x0 x1 x2) x3) = (op (d1 x0 x1 x0) x3)).trans ((e95 x0 x1 x3) : (op (d1 x0 x1 x0) x3) = (d2 x0 x1)))
  have e373 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op (op x0 x1) x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x3 x4)) (e85 (op x0 x1) x3 x2).symm) : (d1 (op (op x0 x1) x2) x3 x4) = (d1 (op (op x0 x1) x3) x3 x4)).trans ((e100 x0 x1 x3 x4) : (d1 (op (op x0 x1) x3) x3 x4) = x0))
  have e586 : ∀ (x1 x2 x3 x4 x5 : M), (op (op (d1 x5 x3 x4) x1) x2) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (d1 h x3 x4)) (fun (h : M) => ⟨(op (op h x1) x2), (e373 h x1 x2 x3 x4)⟩) (op (op (d1 x5 x3 x4) x1) x2) x5 (e373 (d1 x5 x3 x4) x1 x2 x3 x4)
  obtain ⟨d3, e587⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e589 : ∀ (x0 x1 x2 : M), (d1 (d3 x0) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e587 x0)) : (d1 (d3 x0) x1 x2) = (d1 (op (op x0 x0) x0) x1 x2)).trans ((e373 x0 x0 x0 x1 x2) : (d1 (op (op x0 x0) x0) x1 x2) = x0))
  have e590 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2)) = x0 := fun x0 x1 x2 => (((e587 (d1 x0 x1 x2)) : (d3 (d1 x0 x1 x2)) = (op (op (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e586 (d1 x0 x1 x2) (d1 x0 x1 x2) x1 x2 x0) : (op (op (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x0))
  have e598 : ∀ (x0 x1 x2 : M), (d2 (d2 (d3 x0) x1) x2) = x0 := fun x0 x1 x2 => (((e123 (d3 x0) x1 x2).symm : (d2 (d2 (d3 x0) x1) x2) = (d1 (d3 x0) x1 (d3 x0))).trans ((e589 x0 x1 (d3 x0)) : (d1 (d3 x0) x1 (d3 x0)) = x0))
  have e599 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 (d3 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e589 x0 x2 x0).symm) : (op x0 x1) = (op (d1 (d3 x0) x2 x0) x1)).trans ((e147 (d3 x0) x2 x0 x1) : (op (d1 (d3 x0) x2 x0) x1) = (d2 (d3 x0) x2)))
  have e601 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d3 (op x0 x1)) := fun x0 x1 => (((e590 (d1 x0 x0 x1) x0 x0).symm : (d1 x0 x0 x1) = (d3 (d1 (d1 x0 x0 x1) x0 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e61 x0 x1 x0)) : (d3 (d1 (d1 x0 x0 x1) x0 x0)) = (d3 (op x0 x1))))
  have e604 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x0) := fun x0 x1 x2 => (((e590 (op (op x0 x1) x2) x0 x0).symm : (op (op x0 x1) x2) = (d3 (d1 (op (op x0 x1) x2) x0 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e373 x0 x1 x2 x0 x0)) : (d3 (d1 (op (op x0 x1) x2) x0 x0)) = (d3 x0)))
  have e647 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d3 (op x1 x2)) := fun x0 x1 x2 => ((((e9 x1 x2 x0).symm : (d1 x0 x1 x2) = (op (op (op x1 x2) (op x1 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e599 (op x1 x2) (op x1 x0) x0)) : (op (op (op x1 x2) (op x1 x0)) x0) = (op (d2 (d3 (op x1 x2)) x0) x0))).trans ((e93 (d3 (op x1 x2)) x0 x0) : (op (d2 (d3 (op x1 x2)) x0) x0) = (d3 (op x1 x2))))
  have e735 : ∀ (x0 x1 : M), (d3 (op (d3 x0) x1)) = x0 := fun x0 x1 => (((e601 (d3 x0) x1).symm : (d3 (op (d3 x0) x1)) = (d1 (d3 x0) (d3 x0) x1)).trans ((e589 x0 (d3 x0) x1) : (d1 (d3 x0) (d3 x0) x1) = x0))
  have e743 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 (d3 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e735 x0 x0).symm) : (d2 x0 x1) = (d2 (d3 (op (d3 x0) x0)) x1)).trans ((e599 (op (d3 x0) x0) x0 x1).symm : (d2 (d3 (op (d3 x0) x0)) x1) = (op (op (d3 x0) x0) x0))).trans ((e604 (d3 x0) x0 x0) : (op (op (d3 x0) x0) x0) = (d3 (d3 x0))))
  have e755 : ∀ (x0 : M), (d3 (d3 (d3 (d3 (d3 x0))))) = x0 := fun x0 => ((((e743 (d3 (d3 (d3 x0))) x0).symm : (d3 (d3 (d3 (d3 (d3 x0))))) = (d2 (d3 (d3 (d3 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e743 (d3 x0) x0).symm) : (d2 (d3 (d3 (d3 x0))) x0) = (d2 (d2 (d3 x0) x0) x0))).trans ((e598 x0 x0 x0) : (d2 (d2 (d3 x0) x0) x0) = x0))
  have e756 : ∀ (x1 : M), (d3 (d3 (d3 (d3 (d3 x1))))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d3 (d3 (d3 (d3 h)))), (e755 h)⟩) (d3 (d3 (d3 (d3 (d3 x1))))) x1 (e755 (d3 x1))
  obtain ⟨d4, e757⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d3 (d3 (d3 (d3 x0)))) := ⟨fun x0 => (d3 (d3 (d3 (d3 x0)))), fun x0 => rfl⟩
  have e759 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e757 x0)) : (d3 (d4 x0)) = (d3 (d3 (d3 (d3 (d3 x0)))))).trans ((e755 x0) : (d3 (d3 (d3 (d3 (d3 x0))))) = x0))
  have e760 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e757 (d3 x0)) : (d4 (d3 x0)) = (d3 (d3 (d3 (d3 (d3 x0)))))).trans ((e756 x0) : (d3 (d3 (d3 (d3 (d3 x0))))) = x0))
  have e765 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e759 x0).symm) : (d1 x0 x1 x2) = (d1 (d3 (d4 x0)) x1 x2)).trans ((e589 (d4 x0) x1 x2) : (d1 (d3 (d4 x0)) x1 x2) = (d4 x0)))
  have e766 : ∀ (x0 x1 : M), (d3 (op x0 x1)) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1))) (e759 x0).symm) : (d3 (op x0 x1)) = (d3 (op (d3 (d4 x0)) x1))).trans ((e735 (d4 x0) x1) : (d3 (op (d3 (d4 x0)) x1)) = (d4 x0)))
  have e778 : ∀ (x0 x1 : M), (op x0 x1) = (d4 (d4 x0)) := fun x0 x1 => (((e760 (op x0 x1)).symm : (op x0 x1) = (d4 (d3 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d4 h)) (e766 x0 x1)) : (d4 (d3 (op x0 x1))) = (d4 (d4 x0))))
  have e782 : ∀ (x0 x1 : M), (d4 x0) = (d4 x1) := fun x0 x1 => (((((e765 x0 x1 x0).symm : (d4 x0) = (d1 x0 x1 x0)).trans ((e647 x0 x1 x0) : (d1 x0 x1 x0) = (d3 (op x1 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e778 x1 x0)) : (d3 (op x1 x0)) = (d3 (d4 (d4 x1))))).trans ((e759 (d4 x1)) : (d3 (d4 (d4 x1))) = (d4 x1)))
  have e783 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e759 x0).symm : x0 = (d3 (d4 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e782 x1 x0).symm) : (d3 (d4 x0)) = (d3 (d4 x1)))).trans ((e759 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e783 ua ua).symm.trans (e783 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x0)) x0) (op x1 x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
