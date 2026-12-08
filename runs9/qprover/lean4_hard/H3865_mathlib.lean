import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 (op x0 x0)) (op x3 x0))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 (op x0 x0)) (op x3 x0))) x1))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op (op x2 (op x1 x1)) (op x3 x1))) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op (op x2 (op x1 x1)) (op x3 x1))) x0))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op x0 x4) (op (op x2 (op (op x0 x4) (op x0 x4))) (op x3 (op x0 x4)))) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op h (op (op x2 (op h h)) (op x3 h))) x0)), (e2 x0 h x2 x3)⟩) (op x0 (op (op (op x0 x4) (op (op x2 (op (op x0 x4) (op x0 x4))) (op x3 (op x0 x4)))) x0)) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 (op (op x0 (op x0 x0)) (op x0 x0))) x1)) := ⟨fun x0 x1 => (op x1 (op (op x0 (op (op x0 (op x0 x0)) (op x0 x0))) x1)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op x1 (op (op x1 (op x1 x1)) (op x1 x1))) x0)))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 (op (op x1 (op x1 x1)) (op x1 x1))) x0))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op x0 x1) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1)))) x0))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op x0 x1) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1)))) x0)) = x1))
  have e9 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op x0 x4)) (op (op x2 (op (op x0 (op x0 x4)) (op x0 (op x0 x4)))) (op x3 (op x0 (op x0 x4))))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op h (op (op x2 (op h h)) (op x3 h))) x0), (e2 x0 h x2 x3)⟩) (op (op (op x0 (op x0 x4)) (op (op x2 (op (op x0 (op x0 x4)) (op x0 (op x0 x4)))) (op x3 (op x0 (op x0 x4))))) x0) x4 (e2 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op (op x0 (op x0 x0)) (op x0 x0))) x1) := ⟨fun x0 x1 => (op (op x0 (op (op x0 (op x0 x0)) (op x0 x0))) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op (op x1 (op (op x1 (op x1 x1)) (op x1 x1))) x0)))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 (op (op x1 (op x1 x1)) (op x1 x1))) x0))) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e10 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) (op x0 (op x0 x1))))) x0)).trans ((e9 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) (op x0 (op x0 x1))))) x0) = x1))
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x0 (op x4 x0))) (op (op x2 (op (op x0 (op x0 (op x4 x0))) (op x0 (op x0 (op x4 x0))))) (op x3 (op x0 (op x0 (op x4 x0)))))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op h (op (op x2 (op h h)) (op x3 h))), (e2 x0 h x2 x3)⟩) (op (op x0 (op x0 (op x4 x0))) (op (op x2 (op (op x0 (op x0 (op x4 x0))) (op x0 (op x0 (op x4 x0))))) (op x3 (op x0 (op x0 (op x4 x0)))))) x4 (e2 x0 (op x0 (op x0 (op x4 x0))) x2 x3)
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (op (op x0 (op x0 x0)) (op x0 x0))) := ⟨fun x0 => (op x0 (op (op x0 (op x0 x0)) (op x0 x0))), fun x0 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e16 x1)) : (op x0 (op x0 (op (d3 x1) x0))) = (op x0 (op x0 (op (op x1 (op (op x1 (op x1 x1)) (op x1 x1))) x0)))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 (op (op x1 (op x1 x1)) (op x1 x1))) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0)))) = x1 := fun x0 x1 => (((e16 (op x0 (op x0 (op x1 x0)))) : (d3 (op x0 (op x0 (op x1 x0)))) = (op (op x0 (op x0 (op x1 x0))) (op (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))))).trans ((e15 x0 (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))) x1) : (op (op x0 (op x0 (op x1 x0))) (op (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))) = x1))
  have e30 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e7 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e12 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e38 : ∀ (x0 x2 : M), (op (d3 (op x0 (op x0 x2))) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d3 h) x0), (e18 x0 h)⟩) (op (d3 (op x0 (op x0 x2))) x0) x2 (e18 x0 (op x0 (op x0 x2)))
  have e39 : ∀ (x0 x1 : M), (op (d3 (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 => ((e38 x0 x1) : (op (d3 (op x0 (op x0 x1))) x0) = x1)
  have e46 : ∀ (x0 x1 : M), (op (d3 x0) x1) = (d2 x0 x1) := fun x0 x1 => (((e13 x1 (op (d3 x0) x1)).symm : (op (d3 x0) x1) = (d2 (op x1 (op x1 (op (d3 x0) x1))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e18 x1 x0)) : (d2 (op x1 (op x1 (op (d3 x0) x1))) x1) = (d2 x0 x1)))
  have e49 : ∀ (x0 x2 : M), (op x0 (op x0 (op (d3 x2) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(op x0 (op x0 (op h x0))), (e19 x0 h)⟩) (op x0 (op x0 (op (d3 x2) x0))) x2 (e19 x0 (d3 x2))
  obtain ⟨d4, e50⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (op x0 (op x0 x0))) := ⟨fun x0 => (op x0 (op x0 (op x0 x0))), fun x0 => rfl⟩
  have e52 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e50 x0)) : (d3 (d4 x0)) = (d3 (op x0 (op x0 (op x0 x0))))).trans ((e19 x0 x0) : (d3 (op x0 (op x0 (op x0 x0)))) = x0))
  have e53 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e50 (d3 x0)) : (d4 (d3 x0)) = (op (d3 x0) (op (d3 x0) (op (d3 x0) (d3 x0))))).trans ((e49 (d3 x0) x0) : (op (d3 x0) (op (d3 x0) (op (d3 x0) (d3 x0)))) = x0))
  have e54 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x0)) (op x2 x0))) = (d3 x0) := fun x0 x1 x2 => (((e19 x0 (op x0 (op (op x1 (op x0 x0)) (op x2 x0)))).symm : (op x0 (op (op x1 (op x0 x0)) (op x2 x0))) = (d3 (op x0 (op x0 (op (op x0 (op (op x1 (op x0 x0)) (op x2 x0))) x0))))).trans ((congrArg (fun (h : M) => (d3 h)) (e2 x0 x0 x1 x2)) : (d3 (op x0 (op x0 (op (op x0 (op (op x1 (op x0 x0)) (op x2 x0))) x0)))) = (d3 x0)))
  have e88 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 (op x1 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 (op x1 x0))))) (e39 x1 x0).symm) : (d1 x0 (d3 (op x1 (op x1 x0)))) = (d1 (op (d3 (op x1 (op x1 x0))) x1) (d3 (op x1 (op x1 x0))))).trans ((e7 (d3 (op x1 (op x1 x0))) x1) : (d1 (op (d3 (op x1 (op x1 x0))) x1) (d3 (op x1 (op x1 x0)))) = x1))
  have e110 : ∀ (x0 x1 : M), (d3 (d2 x0 (d2 x0 (op x1 (d3 x0))))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 (d2 x0 h))) (e46 x0 (op x1 (d3 x0))).symm) : (d3 (d2 x0 (d2 x0 (op x1 (d3 x0))))) = (d3 (d2 x0 (op (d3 x0) (op x1 (d3 x0)))))).trans ((congrArg (fun (h : M) => (d3 h)) (e46 x0 (op (d3 x0) (op x1 (d3 x0)))).symm) : (d3 (d2 x0 (op (d3 x0) (op x1 (d3 x0))))) = (d3 (op (d3 x0) (op (d3 x0) (op x1 (d3 x0))))))).trans ((e19 (d3 x0) x1) : (d3 (op (d3 x0) (op (d3 x0) (op x1 (d3 x0))))) = x1))
  have e111 : ∀ (x0 x1 : M), (d2 (d4 x0) x1) = (op x0 x1) := fun x0 x1 => (((e46 (d4 x0) x1).symm : (d2 (d4 x0) x1) = (op (d3 (d4 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e52 x0)) : (op (d3 (d4 x0)) x1) = (op x0 x1)))
  have e127 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 (d4 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e111 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (d2 (d4 x1) x0))).trans ((e30 x0 (d4 x1)) : (op x0 (d2 (d4 x1) x0)) = (d1 (d4 x1) x0)))
  obtain ⟨d5, e148⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x0 (op x0 x1))) := ⟨fun x0 x1 => (d3 (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e150 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e148 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op x1 (op x1 x0))))).trans ((e88 x0 x1) : (d1 x0 (d3 (op x1 (op x1 x0)))) = x1))
  have e157 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e150 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d1 x1 (d5 x0 x1)))).trans ((e6 (d5 x0 x1) x1) : (op (d5 x0 x1) (d1 x1 (d5 x0 x1))) = x1))
  obtain ⟨d7, e375⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d2 x1 (op x0 (d3 x1))) := ⟨fun x0 x1 => (d2 x1 (op x0 (d3 x1))), fun x0 x1 => rfl⟩
  have e376 : ∀ (x0 x1 : M), (d2 x0 (op x1 (d3 x0))) = (d7 x1 x0) := fun x0 x1 => ((e375 x1 x0).symm : (d2 x0 (op x1 (d3 x0))) = (d7 x1 x0))
  have e377 : ∀ (x0 x1 : M), (d3 (d2 x0 (d7 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d2 x0 h))) (e375 x1 x0)) : (d3 (d2 x0 (d7 x1 x0))) = (d3 (d2 x0 (d2 x0 (op x1 (d3 x0)))))).trans ((e110 x0 x1) : (d3 (d2 x0 (d2 x0 (op x1 (d3 x0))))) = x1))
  have e392 : ∀ (x0 x1 : M), (d2 x0 (d7 x1 x0)) = (d4 x1) := fun x0 x1 => (((e53 (d2 x0 (d7 x1 x0))).symm : (d2 x0 (d7 x1 x0)) = (d4 (d3 (d2 x0 (d7 x1 x0))))).trans ((congrArg (fun (h : M) => (d4 h)) (e377 x0 x1)) : (d4 (d3 (d2 x0 (d7 x1 x0)))) = (d4 x1)))
  have e411 : ∀ (x0 x1 : M), (d1 (d4 x0) x1) = (d7 x0 (d4 x1)) := fun x0 x1 => (((((e127 x1 x0).symm : (d1 (d4 x0) x1) = (op x1 (op x0 x1))).trans ((e111 x1 (op x0 x1)).symm : (op x1 (op x0 x1)) = (d2 (d4 x1) (op x0 x1)))).trans ((congrArg (fun (h : M) => (d2 (d4 x1) (op x0 h))) (e52 x1).symm) : (d2 (d4 x1) (op x0 x1)) = (d2 (d4 x1) (op x0 (d3 (d4 x1)))))).trans ((e376 (d4 x1) x0) : (d2 (d4 x1) (op x0 (d3 (d4 x1)))) = (d7 x0 (d4 x1))))
  have e432 : ∀ (x0 x1 : M), (op x0 (d7 x1 (d4 x0))) = (d4 x1) := fun x0 x1 => (((e111 x0 (d7 x1 (d4 x0))).symm : (op x0 (d7 x1 (d4 x0))) = (d2 (d4 x0) (d7 x1 (d4 x0)))).trans ((e392 (d4 x0) x1) : (d2 (d4 x0) (d7 x1 (d4 x0))) = (d4 x1)))
  have e14707 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (d3 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e157 (op x0 x0) x1).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (d5 (op x0 x0) x1) (op x0 x0)) (op x2 x0)))).trans ((e54 x0 (d5 (op x0 x0) x1) x2) : (op x0 (op (op (d5 (op x0 x0) x1) (op x0 x0)) (op x2 x0))) = (d3 x0)))
  have e14774 : ∀ (x0 x1 : M), (d3 x0) = (d4 x1) := fun x0 x1 => (((((e14707 x0 x0 x1).symm : (d3 x0) = (op x0 (op x0 (op x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e127 x0 x1)) : (op x0 (op x0 (op x1 x0))) = (op x0 (d1 (d4 x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e411 x1 x0)) : (op x0 (d1 (d4 x1) x0)) = (op x0 (d7 x1 (d4 x0))))).trans ((e432 x0 x1) : (op x0 (d7 x1 (d4 x0))) = (d4 x1)))
  have e14824 : ∀ (x0 x1 : M), (d4 x0) = x1 := fun x0 x1 => (((e14774 (d4 x1) x0).symm : (d4 x0) = (d3 (d4 x1))).trans ((e52 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e14824 ua ua).symm.trans (e14824 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 (op x0 x0)) (op x3 x0))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
