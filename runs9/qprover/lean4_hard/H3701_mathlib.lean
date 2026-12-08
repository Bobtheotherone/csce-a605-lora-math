import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x1 x0))) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op (op x0 x2) x0)) (op x0 x1))) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op (op x0 x2) x0)) (op x0 x1))) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op x3 x0) (op (op x0 x2) x0)) (op x0 (op x3 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op (op h (op (op x0 x2) x0)) (op x0 h))), (e2 x0 h x2)⟩) (op (op x0 x0) (op (op (op x3 x0) (op (op x0 x2) x0)) (op x0 (op x3 x0)))) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op x1 x0))) := ⟨fun x0 x1 => (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op x1 x0))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op x1 x0))) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op x1 x0))) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 x1) (op (op (op x0 x1) (op (op x1 (op x0 x1)) x1)) (op x1 (op x0 x1))))).trans ((e3 x1 (op x0 x1) x0) : (op (op x1 x1) (op (op (op x0 x1) (op (op x1 (op x0 x1)) x1)) (op x1 (op x0 x1)))) = x0))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x0) x3) x0) (op (op x0 x2) x0)) (op x0 (op (op (op x0 x0) x3) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(op (op h (op (op x0 x2) x0)) (op x0 h)), (e2 x0 h x2)⟩) (op (op (op (op (op x0 x0) x3) x0) (op (op x0 x2) x0)) (op x0 (op (op (op x0 x0) x3) x0))) x3 (e2 x0 (op (op (op x0 x0) x3) x0) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op (op x1 x0) x1)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 (op (op x1 x0) x1)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e10 x1 x0)) : (op (op (op x0 x0) (d2 x1 x0)) x0) = (op (op (op x0 x0) (op (op x1 (op (op x0 x1) x0)) (op x0 x1))) x0)).trans ((e2 x0 x1 x1) : (op (op (op x0 x0) (op (op x1 (op (op x0 x1) x0)) (op x0 x1))) x0) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op (op x0 x0) x1) x0) x0) = x1 := fun x0 x1 => (((e10 (op (op (op x0 x0) x1) x0) x0) : (d2 (op (op (op x0 x0) x1) x0) x0) = (op (op (op (op (op x0 x0) x1) x0) (op (op x0 (op (op (op x0 x0) x1) x0)) x0)) (op x0 (op (op (op x0 x0) x1) x0)))).trans ((e9 x0 (op (op (op x0 x0) x1) x0) x1) : (op (op (op (op (op x0 x0) x1) x0) (op (op x0 (op (op (op x0 x0) x1) x0)) x0)) (op x0 (op (op (op x0 x0) x1) x0))) = x1))
  have e21 : ∀ (x0 x2 : M), (op (op x0 x0) (d2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (d2 h x0)), (e12 x0 h)⟩) (op (op x0 x0) (d2 (op x2 x0) x0)) x2 (e12 x0 (op x2 x0))
  have e22 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e21 x0 x1) : (op (op x0 x0) (d2 (op x1 x0) x0)) = x1)
  have e30 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x1)) (op x1 x0)) = (d2 x0 x1) := fun x0 x1 x2 => (((e13 x1 (op (op x0 (op (op x1 x2) x1)) (op x1 x0))).symm : (op (op x0 (op (op x1 x2) x1)) (op x1 x0)) = (d2 (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x1 x0))) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e2 x1 x0 x2)) : (d2 (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x1 x0))) x1) x1) = (d2 x0 x1)))
  have e35 : ∀ (x0 x1 : M), (d1 x0 (d2 (op x0 x1) x1)) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x1))) (e22 x1 x0).symm) : (d1 x0 (d2 (op x0 x1) x1)) = (d1 (op (op x1 x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1))).trans ((e7 (op x1 x1) (d2 (op x0 x1) x1)) : (d1 (op (op x1 x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) = (op x1 x1)))
  have e57 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x1)) = (d1 (d2 x0 x1) (op x1 x0)) := fun x0 x1 x2 => (((e7 (op x0 (op (op x1 x2) x1)) (op x1 x0)).symm : (op x0 (op (op x1 x2) x1)) = (d1 (op (op x0 (op (op x1 x2) x1)) (op x1 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e30 x0 x1 x2)) : (d1 (op (op x0 (op (op x1 x2) x1)) (op x1 x0)) (op x1 x0)) = (d1 (d2 x0 x1) (op x1 x0))))
  have e99 : ∀ (x0 x1 x2 : M), (d1 (d1 (d2 x0 x1) (op x1 x0)) (op (op x1 x2) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x2) x1))) (e57 x0 x1 x2).symm) : (d1 (d1 (d2 x0 x1) (op x1 x0)) (op (op x1 x2) x1)) = (d1 (op x0 (op (op x1 x2) x1)) (op (op x1 x2) x1))).trans ((e7 x0 (op (op x1 x2) x1)) : (d1 (op x0 (op (op x1 x2) x1)) (op (op x1 x2) x1)) = x0))
  have e196 : ∀ (x1 x2 x3 : M), (d1 (d2 (d1 x3 (op (op x1 x2) x1)) x1) (op x1 (d1 x3 (op (op x1 x2) x1)))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h (op (op x1 x2) x1))) (fun (h : M) => ⟨(d1 (d2 h x1) (op x1 h)), (e99 h x1 x2)⟩) (d1 (d2 (d1 x3 (op (op x1 x2) x1)) x1) (op x1 (d1 x3 (op (op x1 x2) x1)))) x3 (e99 (d1 x3 (op (op x1 x2) x1)) x1 x2)
  obtain ⟨d4, e197⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (d2 x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (d1 (d2 x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e199 : ∀ (x0 x1 x2 : M), (d1 (d4 x0 x1) (op (op x1 x2) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x2) x1))) (e197 x0 x1)) : (d1 (d4 x0 x1) (op (op x1 x2) x1)) = (d1 (d1 (d2 x0 x1) (op x1 x0)) (op (op x1 x2) x1))).trans ((e99 x0 x1 x2) : (d1 (d1 (d2 x0 x1) (op x1 x0)) (op (op x1 x2) x1)) = x0))
  have e200 : ∀ (x0 x1 x2 : M), (d4 (d1 x0 (op (op x1 x2) x1)) x1) = x0 := fun x0 x1 x2 => (((e197 (d1 x0 (op (op x1 x2) x1)) x1) : (d4 (d1 x0 (op (op x1 x2) x1)) x1) = (d1 (d2 (d1 x0 (op (op x1 x2) x1)) x1) (op x1 (d1 x0 (op (op x1 x2) x1))))).trans ((e196 x1 x2 x0) : (d1 (d2 (d1 x0 (op (op x1 x2) x1)) x1) (op x1 (d1 x0 (op (op x1 x2) x1)))) = x0))
  have e225 : ∀ (x0 x1 x2 : M), (d1 (d4 x0 (d1 x1 x2)) (op x1 (d1 x1 x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d4 x0 (d1 x1 x2)) (op h (d1 x1 x2)))) (e6 x1 x2).symm) : (d1 (d4 x0 (d1 x1 x2)) (op x1 (d1 x1 x2))) = (d1 (d4 x0 (d1 x1 x2)) (op (op (d1 x1 x2) x2) (d1 x1 x2)))).trans ((e199 x0 (d1 x1 x2) x2) : (d1 (d4 x0 (d1 x1 x2)) (op (op (d1 x1 x2) x2) (d1 x1 x2))) = x0))
  obtain ⟨d5, e239⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x0 (op (op x1 x0) x1)) := ⟨fun x0 x1 => (d1 x0 (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e241 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e239 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (d1 x0 (op (op x1 x0) x1)) x1)).trans ((e200 x0 x1 x0) : (d4 (d1 x0 (op (op x1 x0) x1)) x1) = x0))
  have e257 : ∀ (x0 x1 x2 : M), (d1 x0 (op (op x1 x2) x1)) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x2) x1))) (e241 x0 x1).symm) : (d1 x0 (op (op x1 x2) x1)) = (d1 (d4 (d5 x0 x1) x1) (op (op x1 x2) x1))).trans ((e199 (d5 x0 x1) x1 x2) : (d1 (d4 (d5 x0 x1) x1) (op (op x1 x2) x1)) = (d5 x0 x1)))
  have e464 : ∀ (x0 x1 x2 : M), (d1 (d4 x0 (op x1 x1)) (op x2 (op x1 x1))) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 (d4 x0 (op x1 x1)) (op x2 h))) (e35 x2 x1).symm) : (d1 (d4 x0 (op x1 x1)) (op x2 (op x1 x1))) = (d1 (d4 x0 (op x1 x1)) (op x2 (d1 x2 (d2 (op x2 x1) x1))))).trans ((congrArg (fun (h : M) => (d1 (d4 x0 h) (op x2 (d1 x2 (d2 (op x2 x1) x1))))) (e35 x2 x1).symm) : (d1 (d4 x0 (op x1 x1)) (op x2 (d1 x2 (d2 (op x2 x1) x1)))) = (d1 (d4 x0 (d1 x2 (d2 (op x2 x1) x1))) (op x2 (d1 x2 (d2 (op x2 x1) x1)))))).trans ((e225 x0 x2 (d2 (op x2 x1) x1)) : (d1 (d4 x0 (d1 x2 (d2 (op x2 x1) x1))) (op x2 (d1 x2 (d2 (op x2 x1) x1)))) = x0))
  obtain ⟨d6, e472⟩ : ∃ d6 : M → M → M → M, ∀ (x0 x1 x2 : M), (d6 x0 x1 x2) = (d1 x0 (op x1 (d1 x1 x2))) := ⟨fun x0 x1 x2 => (d1 x0 (op x1 (d1 x1 x2))), fun x0 x1 x2 => rfl⟩
  have e473 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 (d1 x1 x2))) = (d6 x0 x1 x2) := fun x0 x1 x2 => ((e472 x0 x1 x2).symm : (d1 x0 (op x1 (d1 x1 x2))) = (d6 x0 x1 x2))
  have e516 : ∀ (x0 x1 x2 : M), (d6 (op x0 (op x1 (d1 x1 x2))) x1 x2) = x0 := fun x0 x1 x2 => (((e473 (op x0 (op x1 (d1 x1 x2))) x1 x2).symm : (d6 (op x0 (op x1 (d1 x1 x2))) x1 x2) = (d1 (op x0 (op x1 (d1 x1 x2))) (op x1 (d1 x1 x2)))).trans ((e7 x0 (op x1 (d1 x1 x2))) : (d1 (op x0 (op x1 (d1 x1 x2))) (op x1 (d1 x1 x2))) = x0))
  have e517 : ∀ (x0 x1 x2 : M), (d6 x0 (op x1 x2) x2) = (d5 x0 x1) := fun x0 x1 x2 => ((((e473 x0 (op x1 x2) x2).symm : (d6 x0 (op x1 x2) x2) = (d1 x0 (op (op x1 x2) (d1 (op x1 x2) x2)))).trans ((congrArg (fun (h : M) => (d1 x0 (op (op x1 x2) h))) (e7 x1 x2)) : (d1 x0 (op (op x1 x2) (d1 (op x1 x2) x2))) = (d1 x0 (op (op x1 x2) x1)))).trans ((e257 x0 x1 x2) : (d1 x0 (op (op x1 x2) x1)) = (d5 x0 x1)))
  obtain ⟨d7, e590⟩ : ∃ d7 : M → M → M → M, ∀ (x0 x1 x2 : M), (d7 x0 x1 x2) = (op x0 (op x1 (d1 x1 x2))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (d1 x1 x2))), fun x0 x1 x2 => rfl⟩
  have e592 : ∀ (x0 x1 x2 : M), (d6 (d7 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 h x1 x2)) (e590 x0 x1 x2)) : (d6 (d7 x0 x1 x2) x1 x2) = (d6 (op x0 (op x1 (d1 x1 x2))) x1 x2)).trans ((e516 x0 x1 x2) : (d6 (op x0 (op x1 (d1 x1 x2))) x1 x2) = x0))
  have e610 : ∀ (x0 x1 x2 : M), (d5 (d7 x0 (op x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e517 (d7 x0 (op x1 x2) x2) x1 x2).symm : (d5 (d7 x0 (op x1 x2) x2) x1) = (d6 (d7 x0 (op x1 x2) x2) (op x1 x2) x2)).trans ((e592 x0 (op x1 x2) x2) : (d6 (d7 x0 (op x1 x2) x2) (op x1 x2) x2) = x0))
  obtain ⟨d8, e656⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (d7 x0 (op x1 x0) x0) := ⟨fun x0 x1 => (d7 x0 (op x1 x0) x0), fun x0 x1 => rfl⟩
  have e658 : ∀ (x0 x1 : M), (d5 (d8 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e656 x0 x1)) : (d5 (d8 x0 x1) x1) = (d5 (d7 x0 (op x1 x0) x0) x1)).trans ((e610 x0 x1 x0) : (d5 (d7 x0 (op x1 x0) x0) x1) = x0))
  have e670 : ∀ (x0 x1 : M), (d4 x0 x1) = (d8 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e658 x0 x1).symm) : (d4 x0 x1) = (d4 (d5 (d8 x0 x1) x1) x1)).trans ((e241 (d8 x0 x1) x1) : (d4 (d5 (d8 x0 x1) x1) x1) = (d8 x0 x1)))
  have e1018 : ∀ (x0 x1 x2 : M), (d1 (d8 x0 (op x1 x1)) (op x2 (op x1 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 (op x1 x1)))) (e670 x0 (op x1 x1)).symm) : (d1 (d8 x0 (op x1 x1)) (op x2 (op x1 x1))) = (d1 (d4 x0 (op x1 x1)) (op x2 (op x1 x1)))).trans ((e464 x0 x1 x2) : (d1 (d4 x0 (op x1 x1)) (op x2 (op x1 x1))) = x0))
  have e1021 : ∀ (x0 x1 x2 : M), (d1 (d8 x0 (op x1 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d8 x0 (op x1 x1)) h)) (e6 x2 (op x1 x1)).symm) : (d1 (d8 x0 (op x1 x1)) x2) = (d1 (d8 x0 (op x1 x1)) (op (d1 x2 (op x1 x1)) (op x1 x1)))).trans ((e1018 x0 x1 (d1 x2 (op x1 x1))) : (d1 (d8 x0 (op x1 x1)) (op (d1 x2 (op x1 x1)) (op x1 x1))) = x0))
  have e1110 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e35 (d8 x1 (op x0 x0)) x0).symm : (op x0 x0) = (d1 (d8 x1 (op x0 x0)) (d2 (op (d8 x1 (op x0 x0)) x0) x0))).trans ((e1021 x1 x0 (d2 (op (d8 x1 (op x0 x0)) x0) x0)) : (d1 (d8 x1 (op x0 x0)) (d2 (op (d8 x1 (op x0 x0)) x0) x0)) = x1))
  intro ua ub
  exact (e1110 ua ua).symm.trans (e1110 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
