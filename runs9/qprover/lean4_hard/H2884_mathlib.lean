import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op (op (op x1 x0) x1) (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op (op (op x1 x0) x1) (op x3 x1))))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op x2 (op (op (op x0 x2) x0) (op x3 x0))))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op (op x1 x0) (op x2 (op (op (op x0 x2) x0) (op x3 x0))))) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op (op x1 x0) x1) (op x2 x1))) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x1 x0) x1) (op x2 x1))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x1) (op x2 x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op (op x1 x0) x1) (op x2 x1))) = (d1 x0 x1 x2))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (d1 x2 x0 x3))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e9 x2 x0 x3).symm) : (op x0 (op (op x1 x0) (d1 x2 x0 x3))) = (op x0 (op (op x1 x0) (op x2 (op (op (op x0 x2) x0) (op x3 x0)))))).trans ((e4 x0 x1 x2 x3) : (op x0 (op (op x1 x0) (op x2 (op (op (op x0 x2) x0) (op x3 x0))))) = x2))
  have e18 : ∀ (x0 x1 x3 x4 : M), (op (op x1 x0) (d1 (op x0 x4) x0 x3)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x1 x0) (d1 h x0 x3)), (e17 x0 x1 h x3)⟩) (op (op x1 x0) (d1 (op x0 x4) x0 x3)) x4 (e17 x0 x1 (op x0 x4) x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 x0 x1 x0)) = (d2 x0 x1) := fun x0 x1 => ((e19 x0 x1).symm : (op (op x0 x1) (d1 x0 x1 x0)) = (d2 x0 x1))
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x1 x0) (d1 x1 x0 x1)))).trans ((e17 x0 x1 x1 x1) : (op x0 (op (op x1 x0) (d1 x1 x0 x1))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op x0 x1) x0) (d1 (op x0 x1) x0 (op x0 x1)))).trans ((e18 x0 (op x0 x1) (op x0 x1) x1) : (op (op (op x0 x1) x0) (d1 (op x0 x1) x0 (op x0 x1))) = x1))
  have e24 : ∀ (x0 x1 x3 x4 : M), (d1 (op x0 (op (op x1 x0) x4)) x0 x3) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 (op (op x1 x0) h))) (fun (h : M) => ⟨(d1 h x0 x3), (e17 x0 x1 h x3)⟩) (d1 (op x0 (op (op x1 x0) x4)) x0 x3) x4 (e17 x0 x1 (op x0 (op (op x1 x0) x4)) x3)
  have e25 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op (op x1 x0) x2)) x0 x3) = x2 := fun x0 x1 x2 x3 => ((e24 x0 x1 x3 x2) : (d1 (op x0 (op (op x1 x0) x2)) x0 x3) = x2)
  have e62 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) x0 x2) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e9 x0 x0 x1).symm) : (d1 (d1 x0 x0 x1) x0 x2) = (d1 (op x0 (op (op (op x0 x0) x0) (op x1 x0))) x0 x2)).trans ((e25 x0 (op x0 x0) (op x1 x0) x2) : (d1 (op x0 (op (op (op x0 x0) x0) (op x1 x0))) x0 x2) = (op x1 x0)))
  have e65 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x1 x0 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op (op x0 x1) (d1 x0 x1 x3))) x1 x2)).trans ((e25 x1 x0 (d1 x0 x1 x3) x2) : (d1 (op x1 (op (op x0 x1) (d1 x0 x1 x3))) x1 x2) = (d1 x0 x1 x3)))
  have e86 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e62 x1 x0 x0).symm : (op x0 x1) = (d1 (d1 x1 x1 x0) x1 x0)).trans ((congrArg (fun (h : M) => (d1 h x1 x0)) (e65 x1 x1 x2 x0).symm) : (d1 (d1 x1 x1 x0) x1 x0) = (d1 (d1 x1 x1 x2) x1 x0))).trans ((e62 x1 x2 x0) : (d1 (d1 x1 x1 x2) x1 x0) = (op x2 x1)))
  have e95 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = x1 := fun x0 x1 x2 => (((e86 x2 (d2 x1 x2) x0).symm : (op x0 (d2 x1 x2)) = (op x2 (d2 x1 x2))).trans ((e21 x2 x1) : (op x2 (d2 x1 x2)) = x1))
  have e96 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e86 x2 x1 x0).symm) : (d2 (op x0 x1) x2) = (d2 (op x2 x1) x2)).trans ((e22 x2 x1) : (d2 (op x2 x1) x2) = x1))
  have e97 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2 x1)) = (d2 x1 x2) := fun x0 x1 x2 => (((e86 (op x1 x2) (d1 x1 x2 x1) x0).symm : (op x0 (d1 x1 x2 x1)) = (op (op x1 x2) (d1 x1 x2 x1))).trans ((e20 x1 x2) : (op (op x1 x2) (d1 x1 x2 x1)) = (d2 x1 x2)))
  have e102 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x1 x2)) x0 x3) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 (op x0 h) x0 x3)) (e86 (op x0 x0) x2 x1).symm) : (d1 (op x0 (op x1 x2)) x0 x3) = (d1 (op x0 (op (op x0 x0) x2)) x0 x3)).trans ((e25 x0 x0 x2 x3) : (d1 (op x0 (op (op x0 x0) x2)) x0 x3) = x2))
  have e129 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x2) := fun x0 x1 x2 => (((e96 (op x0 x1) (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d2 (op (op x0 x1) (d1 x0 x1 x0)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e20 x0 x1)) : (d2 (op (op x0 x1) (d1 x0 x1 x0)) x2) = (d2 (d2 x0 x1) x2)))
  have e149 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 x2 x3)) = (d2 x1 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 h)) (e65 x1 x2 x1 x3).symm) : (op x0 (d1 x1 x2 x3)) = (op x0 (d1 x1 x2 x1))).trans ((e97 x0 x1 x2) : (op x0 (d1 x1 x2 x1)) = (d2 x1 x2)))
  have e310 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op x0 (op x1 x2)) x3 x4) = x2 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x3 x4)) (e86 x3 (op x1 x2) x0).symm) : (d1 (op x0 (op x1 x2)) x3 x4) = (d1 (op x3 (op x1 x2)) x3 x4)).trans ((e102 x3 x1 x2 x4) : (d1 (op x3 (op x1 x2)) x3 x4) = x2))
  have e489 : ∀ (x0 x1 x3 x4 x5 : M), (op x0 (op x1 (d1 x5 x3 x4))) = x5 := by
    intro x0 x1 x3 x4 x5
    exact hfin (fun (h : M) => (d1 h x3 x4)) (fun (h : M) => ⟨(op x0 (op x1 h)), (e310 x0 x1 h x3 x4)⟩) (op x0 (op x1 (d1 x5 x3 x4))) x5 (e310 x0 x1 (d1 x5 x3 x4) x3 x4)
  obtain ⟨d3, e490⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e492 : ∀ (x0 x1 x2 : M), (d1 (d3 x0) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e490 x0)) : (d1 (d3 x0) x1 x2) = (d1 (op x0 (op x0 x0)) x1 x2)).trans ((e310 x0 x0 x0 x1 x2) : (d1 (op x0 (op x0 x0)) x1 x2) = x0))
  have e493 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2)) = x0 := fun x0 x1 x2 => (((e490 (d1 x0 x1 x2)) : (d3 (d1 x0 x1 x2)) = (op (d1 x0 x1 x2) (op (d1 x0 x1 x2) (d1 x0 x1 x2)))).trans ((e489 (d1 x0 x1 x2) (d1 x0 x1 x2) x1 x2 x0) : (op (d1 x0 x1 x2) (op (d1 x0 x1 x2) (d1 x0 x1 x2))) = x0))
  have e501 : ∀ (x0 x1 x2 : M), (d2 (d2 (d3 x0) x1) x2) = x0 := fun x0 x1 x2 => (((e129 (d3 x0) x1 x2).symm : (d2 (d2 (d3 x0) x1) x2) = (d1 (d3 x0) x1 (d3 x0))).trans ((e492 x0 x1 (d3 x0)) : (d1 (d3 x0) x1 (d3 x0)) = x0))
  have e502 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 (d3 x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e492 x1 x2 x0).symm) : (op x0 x1) = (op x0 (d1 (d3 x1) x2 x0))).trans ((e149 x0 (d3 x1) x2 x0) : (op x0 (d1 (d3 x1) x2 x0)) = (d2 (d3 x1) x2)))
  have e504 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d3 (op x1 x0)) := fun x0 x1 => (((e493 (d1 x0 x0 x1) x0 x0).symm : (d1 x0 x0 x1) = (d3 (d1 (d1 x0 x0 x1) x0 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e62 x0 x1 x0)) : (d3 (d1 (d1 x0 x0 x1) x0 x0)) = (d3 (op x1 x0))))
  have e507 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 x2) := fun x0 x1 x2 => (((e493 (op x0 (op x1 x2)) x0 x0).symm : (op x0 (op x1 x2)) = (d3 (d1 (op x0 (op x1 x2)) x0 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e310 x0 x1 x2 x0 x0)) : (d3 (d1 (op x0 (op x1 x2)) x0 x0)) = (d3 x2)))
  have e546 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d3 (op x2 x1)) := fun x0 x1 x2 => ((((e9 x0 x1 x2).symm : (d1 x0 x1 x2) = (op x0 (op (op (op x1 x0) x1) (op x2 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e502 (op (op x1 x0) x1) (op x2 x1) x0)) : (op x0 (op (op (op x1 x0) x1) (op x2 x1))) = (op x0 (d2 (d3 (op x2 x1)) x0)))).trans ((e95 x0 (d3 (op x2 x1)) x0) : (op x0 (d2 (d3 (op x2 x1)) x0)) = (d3 (op x2 x1))))
  have e628 : ∀ (x0 x1 : M), (d3 (op x0 (d3 x1))) = x1 := fun x0 x1 => (((e504 (d3 x1) x0).symm : (d3 (op x0 (d3 x1))) = (d1 (d3 x1) (d3 x1) x0)).trans ((e492 x1 (d3 x1) x0) : (d1 (d3 x1) (d3 x1) x0) = x1))
  have e636 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 (d3 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e628 x0 x0).symm) : (d2 x0 x1) = (d2 (d3 (op x0 (d3 x0))) x1)).trans ((e502 x0 (op x0 (d3 x0)) x1).symm : (d2 (d3 (op x0 (d3 x0))) x1) = (op x0 (op x0 (d3 x0))))).trans ((e507 x0 x0 (d3 x0)) : (op x0 (op x0 (d3 x0))) = (d3 (d3 x0))))
  have e648 : ∀ (x0 : M), (d3 (d3 (d3 (d3 (d3 x0))))) = x0 := fun x0 => ((((e636 (d3 (d3 (d3 x0))) x0).symm : (d3 (d3 (d3 (d3 (d3 x0))))) = (d2 (d3 (d3 (d3 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e636 (d3 x0) x0).symm) : (d2 (d3 (d3 (d3 x0))) x0) = (d2 (d2 (d3 x0) x0) x0))).trans ((e501 x0 x0 x0) : (d2 (d2 (d3 x0) x0) x0) = x0))
  have e649 : ∀ (x1 : M), (d3 (d3 (d3 (d3 (d3 x1))))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d3 (d3 (d3 (d3 h)))), (e648 h)⟩) (d3 (d3 (d3 (d3 (d3 x1))))) x1 (e648 (d3 x1))
  obtain ⟨d4, e650⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d3 (d3 (d3 (d3 x0)))) := ⟨fun x0 => (d3 (d3 (d3 (d3 x0)))), fun x0 => rfl⟩
  have e652 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e650 x0)) : (d3 (d4 x0)) = (d3 (d3 (d3 (d3 (d3 x0)))))).trans ((e648 x0) : (d3 (d3 (d3 (d3 (d3 x0))))) = x0))
  have e653 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e650 (d3 x0)) : (d4 (d3 x0)) = (d3 (d3 (d3 (d3 (d3 x0)))))).trans ((e649 x0) : (d3 (d3 (d3 (d3 (d3 x0))))) = x0))
  have e658 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e652 x0).symm) : (d1 x0 x1 x2) = (d1 (d3 (d4 x0)) x1 x2)).trans ((e492 (d4 x0) x1 x2) : (d1 (d3 (d4 x0)) x1 x2) = (d4 x0)))
  have e659 : ∀ (x0 x1 : M), (d3 (op x0 x1)) = (d4 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 h))) (e652 x1).symm) : (d3 (op x0 x1)) = (d3 (op x0 (d3 (d4 x1))))).trans ((e628 x0 (d4 x1)) : (d3 (op x0 (d3 (d4 x1)))) = (d4 x1)))
  have e671 : ∀ (x0 x1 : M), (op x0 x1) = (d4 (d4 x1)) := fun x0 x1 => (((e653 (op x0 x1)).symm : (op x0 x1) = (d4 (d3 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d4 h)) (e659 x0 x1)) : (d4 (d3 (op x0 x1))) = (d4 (d4 x1))))
  have e675 : ∀ (x0 x1 : M), (d4 x0) = (d4 x1) := fun x0 x1 => (((((e658 x0 x1 x0).symm : (d4 x0) = (d1 x0 x1 x0)).trans ((e546 x0 x1 x0) : (d1 x0 x1 x0) = (d3 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d3 h)) (e671 x0 x1)) : (d3 (op x0 x1)) = (d3 (d4 (d4 x1))))).trans ((e652 (d4 x1)) : (d3 (d4 (d4 x1))) = (d4 x1)))
  have e676 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e652 x0).symm : x0 = (d3 (d4 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e675 x1 x0).symm) : (d3 (d4 x0)) = (d3 (d4 x1)))).trans ((e652 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e676 ua ua).symm.trans (e676 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op (op (op x1 x0) x1) (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
