import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x1) x1) (op (op x2 x0) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x1) x1) (op (op x2 x0) x1)))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op (op x1 x0) x0) (op (op x2 x1) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op (op x1 x0) x0) (op (op x2 x1) x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op (op x0 x0) x3) x0) x0) (op (op x2 (op (op x0 x0) x3)) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (op (op h x0) x0) (op (op x2 h) x0))), (e2 x0 h x2)⟩) (op x0 (op (op (op (op (op x0 x0) x3) x0) x0) (op (op x2 (op (op x0 x0) x3)) x0))) x3 (e2 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x0 x1) x1) (op (op x0 x0) x1))) := ⟨fun x0 x1 => (op x1 (op (op (op x0 x1) x1) (op (op x0 x0) x1))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e4 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op x0 (op (op (op x1 x0) x0) (op (op x1 x1) x0))))).trans ((e2 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op (op x1 x0) x0) (op (op x1 x1) x0)))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e4 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op x0 (op (op (op (op (op x0 x0) x1) x0) x0) (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0)))).trans ((e3 x0 (op (op x0 x0) x1) x1) : (op x0 (op (op (op (op (op x0 x0) x1) x0) x0) (op (op (op (op x0 x0) x1) (op (op x0 x0) x1)) x0))) = x1))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x0) (op x0 x3)) x0) x0) (op (op x2 (op (op x0 x0) (op x0 x3))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op x0 h))) (fun (h : M) => ⟨(op (op (op h x0) x0) (op (op x2 h) x0)), (e2 x0 h x2)⟩) (op (op (op (op (op x0 x0) (op x0 x3)) x0) x0) (op (op x2 (op (op x0 x0) (op x0 x3))) x0)) x3 (e2 x0 (op (op x0 x0) (op x0 x3)) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) x1) (op (op x0 x0) x1)) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) (op (op x0 x0) x1)), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) (op (op x0 x0) x1)) = (d2 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op (op (op x0 x1) x1) (op (op x0 x0) x1)) = (d2 x0 x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) (op x0 x1)) x0) : (d2 (op (op x0 x0) (op x0 x1)) x0) = (op (op (op (op (op x0 x0) (op x0 x1)) x0) x0) (op (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1))) x0))).trans ((e9 x0 (op (op x0 x0) (op x0 x1)) x1) : (op (op (op (op (op x0 x0) (op x0 x1)) x0) x0) (op (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1))) x0)) = x1))
  have e29 : ∀ (x0 x2 : M), (op (op x0 x0) (op x0 (d2 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op x0 h)), (e13 x0 h)⟩) (op (op x0 x0) (op x0 (d2 x2 x0))) x2 (e13 x0 (d2 x2 x0))
  obtain ⟨d3, e30⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e31 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => ((e30 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d3 x1 x0))
  have e32 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e30 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e13 x1 x0) : (d2 (op (op x1 x1) (op x1 x0)) x1) = x0))
  have e33 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e30 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op x1 x1) (op x1 (d2 x0 x1)))).trans ((e29 x1 x0) : (op (op x1 x1) (op x1 (d2 x0 x1))) = x0))
  have e34 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op (op x2 x0) x1)) = (d2 x0 x1) := fun x0 x1 x2 => (((e13 x1 (op (op (op x0 x1) x1) (op (op x2 x0) x1))).symm : (op (op (op x0 x1) x1) (op (op x2 x0) x1)) = (d2 (op (op x1 x1) (op x1 (op (op (op x0 x1) x1) (op (op x2 x0) x1)))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e2 x1 x0 x2)) : (d2 (op (op x1 x1) (op x1 (op (op (op x0 x1) x1) (op (op x2 x0) x1)))) x1) = (d2 x0 x1)))
  have e56 : ∀ (x0 x1 : M), (op (d2 x0 x0) (op (op (op x0 x0) x0) x1)) = (d3 x1 (op (op x0 x0) x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op (op x0 x0) x0) x1))) (e11 x0 x0).symm) : (op (d2 x0 x0) (op (op (op x0 x0) x0) x1)) = (op (op (op (op x0 x0) x0) (op (op x0 x0) x0)) (op (op (op x0 x0) x0) x1))).trans ((e31 (op (op x0 x0) x0) x1) : (op (op (op (op x0 x0) x0) (op (op x0 x0) x0)) (op (op (op x0 x0) x0) x1)) = (d3 x1 (op (op x0 x0) x0))))
  have e102 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1) x2) x2) (op x0 x2)) = (d2 (d1 x0 x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (d1 x0 x1) x2) x2) (op h x2))) (e6 x1 x0).symm) : (op (op (op (d1 x0 x1) x2) x2) (op x0 x2)) = (op (op (op (d1 x0 x1) x2) x2) (op (op (op x1 x1) (d1 x0 x1)) x2))).trans ((e34 (d1 x0 x1) x2 (op x1 x1)) : (op (op (op (d1 x0 x1) x2) x2) (op (op (op x1 x1) (d1 x0 x1)) x2)) = (d2 (d1 x0 x1) x2)))
  obtain ⟨d5, e136⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d3 (op x1 x1) (op x1 x1)) x0) := ⟨fun x0 x1 => (op (d3 (op x1 x1) (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e137 : ∀ (x0 x1 : M), (op (d3 (op x0 x0) (op x0 x0)) x1) = (d5 x1 x0) := fun x0 x1 => ((e136 x1 x0).symm : (op (d3 (op x0 x0) (op x0 x0)) x1) = (d5 x1 x0))
  have e160 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op (d5 x0 x2) x1)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x1) (op h x1))) (e137 x2 x0).symm) : (op (op (op x0 x1) x1) (op (d5 x0 x2) x1)) = (op (op (op x0 x1) x1) (op (op (d3 (op x2 x2) (op x2 x2)) x0) x1))).trans ((e34 x0 x1 (d3 (op x2 x2) (op x2 x2))) : (op (op (op x0 x1) x1) (op (op (d3 (op x2 x2) (op x2 x2)) x0) x1)) = (d2 x0 x1)))
  have e927 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) (op (op x1 x1) x1)) = (op (d2 x1 x1) (d2 x1 x1)) := fun x0 x1 => (((e56 x1 (op (op x0 x1) x1)).symm : (d3 (op (op x0 x1) x1) (op (op x1 x1) x1)) = (op (d2 x1 x1) (op (op (op x1 x1) x1) (op (op x0 x1) x1)))).trans ((congrArg (fun (h : M) => (op (d2 x1 x1) h)) (e34 x1 x1 x0)) : (op (d2 x1 x1) (op (op (op x1 x1) x1) (op (op x0 x1) x1))) = (op (d2 x1 x1) (d2 x1 x1))))
  have e932 : ∀ (x0 x1 : M), (d3 (op (d5 x0 x1) x0) (op (op x0 x0) x0)) = (op (d2 x0 x0) (d2 x0 x0)) := fun x0 x1 => (((e56 x0 (op (d5 x0 x1) x0)).symm : (d3 (op (d5 x0 x1) x0) (op (op x0 x0) x0)) = (op (d2 x0 x0) (op (op (op x0 x0) x0) (op (d5 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op (d2 x0 x0) h)) (e160 x0 x0 x1)) : (op (d2 x0 x0) (op (op (op x0 x0) x0) (op (d5 x0 x1) x0))) = (op (d2 x0 x0) (d2 x0 x0))))
  have e1265 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 (op (d2 x1 x1) (d2 x1 x1)) (op (op x1 x1) x1)) := fun x0 x1 => (((e32 (op (op x0 x1) x1) (op (op x1 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (d3 (op (op x0 x1) x1) (op (op x1 x1) x1)) (op (op x1 x1) x1))).trans ((congrArg (fun (h : M) => (d2 h (op (op x1 x1) x1))) (e927 x0 x1)) : (d2 (d3 (op (op x0 x1) x1) (op (op x1 x1) x1)) (op (op x1 x1) x1)) = (d2 (op (d2 x1 x1) (d2 x1 x1)) (op (op x1 x1) x1))))
  have e1286 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = (d2 (op (d2 x0 x0) (d2 x0 x0)) (op (op x0 x0) x0)) := fun x0 x1 => (((e32 (op (d5 x0 x1) x0) (op (op x0 x0) x0)).symm : (op (d5 x0 x1) x0) = (d2 (d3 (op (d5 x0 x1) x0) (op (op x0 x0) x0)) (op (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h (op (op x0 x0) x0))) (e932 x0 x1)) : (d2 (d3 (op (d5 x0 x1) x0) (op (op x0 x0) x0)) (op (op x0 x0) x0)) = (d2 (op (d2 x0 x0) (d2 x0 x0)) (op (op x0 x0) x0))))
  have e1434 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (d5 x1 x2) x1) := fun x0 x1 x2 => (((e1265 x0 x1) : (op (op x0 x1) x1) = (d2 (op (d2 x1 x1) (d2 x1 x1)) (op (op x1 x1) x1))).trans ((e1286 x1 x2).symm : (d2 (op (d2 x1 x1) (d2 x1 x1)) (op (op x1 x1) x1)) = (op (d5 x1 x2) x1)))
  have e1436 : ∀ (x0 x1 : M), (d1 (op (d5 x0 x1) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e1434 x0 x0 x1).symm) : (d1 (op (d5 x0 x1) x0) x0) = (d1 (op (op x0 x0) x0) x0)).trans ((e7 x0 x0) : (d1 (op (op x0 x0) x0) x0) = x0))
  have e1587 : ∀ (x0 x1 : M), (d1 (op (op x0 x1) x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e1434 x0 x1 x0)) : (d1 (op (op x0 x1) x1) x1) = (d1 (op (d5 x1 x0) x1) x1)).trans ((e1436 x1 x0) : (d1 (op (d5 x1 x0) x1) x1) = x1))
  have e1678 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (op (op x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e1587 x1 x0).symm) : (op (op x0 x0) x0) = (op (op x0 x0) (d1 (op (op x1 x0) x0) x0))).trans ((e6 x0 (op (op x1 x0) x0)) : (op (op x0 x0) (d1 (op (op x1 x0) x0) x0)) = (op (op x1 x0) x0)))
  have e2612 : ∀ (x0 x1 : M), (d2 (d1 (op x0 x0) x1) x0) = (d2 x0 x0) := fun x0 x1 => (((((e102 (op x0 x0) x1 x0).symm : (d2 (d1 (op x0 x0) x1) x0) = (op (op (op (d1 (op x0 x0) x1) x0) x0) (op (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op (d1 (op x0 x0) x1) x0) x0) h)) (e1678 x0 x0)) : (op (op (op (d1 (op x0 x0) x1) x0) x0) (op (op x0 x0) x0)) = (op (op (op (d1 (op x0 x0) x1) x0) x0) (op (op x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op h (op (op x0 x0) x0))) (e1678 x0 (d1 (op x0 x0) x1)).symm) : (op (op (op (d1 (op x0 x0) x1) x0) x0) (op (op x0 x0) x0)) = (op (op (op x0 x0) x0) (op (op x0 x0) x0)))).trans ((e34 x0 x0 x0) : (op (op (op x0 x0) x0) (op (op x0 x0) x0)) = (d2 x0 x0)))
  have e3286 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => ((((e33 (d1 (op x0 x0) x1) x0).symm : (d1 (op x0 x0) x1) = (d3 (d2 (d1 (op x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e2612 x0 x1)) : (d3 (d2 (d1 (op x0 x0) x1) x0) x0) = (d3 (d2 x0 x0) x0))).trans ((e33 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e3305 : ∀ (x1 x2 : M), (op (d1 x2 x1) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h h), (e3286 h x1)⟩) (op (d1 x2 x1) (d1 x2 x1)) x2 (e3286 (d1 x2 x1) x1)
  have e3306 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d1 x0 x1)) = x0 := fun x0 x1 => ((e3305 x1 x0) : (op (d1 x0 x1) (d1 x0 x1)) = x0)
  have e3307 : ∀ (x0 x1 : M), (op x0 x0) = (op (op x1 x1) x0) := fun x0 x1 => (((e6 x1 (op x0 x0)).symm : (op x0 x0) = (op (op x1 x1) (d1 (op x0 x0) x1))).trans ((congrArg (fun (h : M) => (op (op x1 x1) h)) (e3286 x0 x1)) : (op (op x1 x1) (d1 (op x0 x0) x1)) = (op (op x1 x1) x0)))
  have e4758 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => (((e3307 x0 (d1 x1 x0)) : (op x0 x0) = (op (op (d1 x1 x0) (d1 x1 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e3306 x1 x0)) : (op (op (d1 x1 x0) (d1 x1 x0)) x0) = (op x1 x0)))
  have e4785 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 x1 x1) := fun x0 x1 => (((((e34 x0 x1 x0).symm : (d2 x0 x1) = (op (op (op x0 x1) x1) (op (op x0 x0) x1))).trans ((congrArg (fun (h : M) => (op (op (op x0 x1) x1) h)) (e4758 x1 (op x0 x0)).symm) : (op (op (op x0 x1) x1) (op (op x0 x0) x1)) = (op (op (op x0 x1) x1) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 x1))) (e4758 x1 (op x0 x1)).symm) : (op (op (op x0 x1) x1) (op x1 x1)) = (op (op x1 x1) (op x1 x1)))).trans ((e31 x1 x1) : (op (op x1 x1) (op x1 x1)) = (d3 x1 x1)))
  have e4896 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => (((e4785 (d3 x1 x0) x0).symm : (d3 x0 x0) = (d2 (d3 x1 x0) x0)).trans ((e32 x1 x0) : (d2 (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e4896 ua ua).symm.trans (e4896 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x0 x2)) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x0 x2)) (op x1 (op x1 x0))) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
