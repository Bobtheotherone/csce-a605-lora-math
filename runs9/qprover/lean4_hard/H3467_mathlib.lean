import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x0 x1))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x0 x1))) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op (op x0 x2) x0)) (op x1 x0))) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op (op x0 x2) x0)) (op x1 x0))) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op x3 x0) (op (op x0 x2) x0)) (op (op x3 x0) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op (op h (op (op x0 x2) x0)) (op h x0))), (e2 x0 h x2)⟩) (op (op x0 x0) (op (op (op x3 x0) (op (op x0 x2) x0)) (op (op x3 x0) x0))) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op x0 x1))) := ⟨fun x0 x1 => (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op x0 x1))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op x0 x1))) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op x0 x1))) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 x1) (op (op (op x0 x1) (op (op x1 (op x0 x1)) x1)) (op (op x0 x1) x1)))).trans ((e3 x1 (op x0 x1) x0) : (op (op x1 x1) (op (op (op x0 x1) (op (op x1 (op x0 x1)) x1)) (op (op x0 x1) x1))) = x0))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x0) x3) x0) (op (op x0 x2) x0)) (op (op (op (op x0 x0) x3) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(op (op h (op (op x0 x2) x0)) (op h x0)), (e2 x0 h x2)⟩) (op (op (op (op (op x0 x0) x3) x0) (op (op x0 x2) x0)) (op (op (op (op x0 x0) x3) x0) x0)) x3 (e2 x0 (op (op (op x0 x0) x3) x0) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op (op x1 x0) x1)) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 (op (op x1 x0) x1)) (op x0 x1)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e10 x1 x0)) : (op (op (op x0 x0) (d2 x1 x0)) x0) = (op (op (op x0 x0) (op (op x1 (op (op x0 x1) x0)) (op x1 x0))) x0)).trans ((e2 x0 x1 x1) : (op (op (op x0 x0) (op (op x1 (op (op x0 x1) x0)) (op x1 x0))) x0) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op (op x0 x0) x1) x0) x0) = x1 := fun x0 x1 => (((e10 (op (op (op x0 x0) x1) x0) x0) : (d2 (op (op (op x0 x0) x1) x0) x0) = (op (op (op (op (op x0 x0) x1) x0) (op (op x0 (op (op (op x0 x0) x1) x0)) x0)) (op (op (op (op x0 x0) x1) x0) x0))).trans ((e9 x0 (op (op (op x0 x0) x1) x0) x1) : (op (op (op (op (op x0 x0) x1) x0) (op (op x0 (op (op (op x0 x0) x1) x0)) x0)) (op (op (op (op x0 x0) x1) x0) x0)) = x1))
  have e21 : ∀ (x0 x2 : M), (op (op x0 x0) (d2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (d2 h x0)), (e12 x0 h)⟩) (op (op x0 x0) (d2 (op x2 x0) x0)) x2 (e12 x0 (op x2 x0))
  have e22 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e21 x0 x1) : (op (op x0 x0) (d2 (op x1 x0) x0)) = x1)
  have e31 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x1)) (op x0 x1)) = (d2 x0 x1) := fun x0 x1 x2 => (((e13 x1 (op (op x0 (op (op x1 x2) x1)) (op x0 x1))).symm : (op (op x0 (op (op x1 x2) x1)) (op x0 x1)) = (d2 (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x0 x1))) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e2 x1 x0 x2)) : (d2 (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x0 x1))) x1) x1) = (d2 x0 x1)))
  have e36 : ∀ (x0 x1 : M), (d1 x0 (d2 (op x0 x1) x1)) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x1))) (e22 x1 x0).symm) : (d1 x0 (d2 (op x0 x1) x1)) = (d1 (op (op x1 x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1))).trans ((e7 (op x1 x1) (d2 (op x0 x1) x1)) : (d1 (op (op x1 x1) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) = (op x1 x1)))
  have e63 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x1)) = (d1 (d2 x0 x1) (op x0 x1)) := fun x0 x1 x2 => (((e7 (op x0 (op (op x1 x2) x1)) (op x0 x1)).symm : (op x0 (op (op x1 x2) x1)) = (d1 (op (op x0 (op (op x1 x2) x1)) (op x0 x1)) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e31 x0 x1 x2)) : (d1 (op (op x0 (op (op x1 x2) x1)) (op x0 x1)) (op x0 x1)) = (d1 (d2 x0 x1) (op x0 x1))))
  have e96 : ∀ (x0 x1 x2 : M), (d1 (d1 (d2 x0 x1) (op x0 x1)) (op (op x1 x2) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x2) x1))) (e63 x0 x1 x2).symm) : (d1 (d1 (d2 x0 x1) (op x0 x1)) (op (op x1 x2) x1)) = (d1 (op x0 (op (op x1 x2) x1)) (op (op x1 x2) x1))).trans ((e7 x0 (op (op x1 x2) x1)) : (d1 (op x0 (op (op x1 x2) x1)) (op (op x1 x2) x1)) = x0))
  have e157 : ∀ (x1 x2 x3 : M), (d1 (d2 (d1 x3 (op (op x1 x2) x1)) x1) (op (d1 x3 (op (op x1 x2) x1)) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h (op (op x1 x2) x1))) (fun (h : M) => ⟨(d1 (d2 h x1) (op h x1)), (e96 h x1 x2)⟩) (d1 (d2 (d1 x3 (op (op x1 x2) x1)) x1) (op (d1 x3 (op (op x1 x2) x1)) x1)) x3 (e96 (d1 x3 (op (op x1 x2) x1)) x1 x2)
  obtain ⟨d4, e158⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (d2 x0 x1) (op x0 x1)) := ⟨fun x0 x1 => (d1 (d2 x0 x1) (op x0 x1)), fun x0 x1 => rfl⟩
  have e160 : ∀ (x0 x1 x2 : M), (d1 (d4 x0 x1) (op (op x1 x2) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x2) x1))) (e158 x0 x1)) : (d1 (d4 x0 x1) (op (op x1 x2) x1)) = (d1 (d1 (d2 x0 x1) (op x0 x1)) (op (op x1 x2) x1))).trans ((e96 x0 x1 x2) : (d1 (d1 (d2 x0 x1) (op x0 x1)) (op (op x1 x2) x1)) = x0))
  have e161 : ∀ (x0 x1 x2 : M), (d4 (d1 x0 (op (op x1 x2) x1)) x1) = x0 := fun x0 x1 x2 => (((e158 (d1 x0 (op (op x1 x2) x1)) x1) : (d4 (d1 x0 (op (op x1 x2) x1)) x1) = (d1 (d2 (d1 x0 (op (op x1 x2) x1)) x1) (op (d1 x0 (op (op x1 x2) x1)) x1))).trans ((e157 x1 x2 x0) : (d1 (d2 (d1 x0 (op (op x1 x2) x1)) x1) (op (d1 x0 (op (op x1 x2) x1)) x1)) = x0))
  have e182 : ∀ (x0 x1 x2 : M), (d1 (d4 x0 (d1 x1 x2)) (op x1 (d1 x1 x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d4 x0 (d1 x1 x2)) (op h (d1 x1 x2)))) (e6 x1 x2).symm) : (d1 (d4 x0 (d1 x1 x2)) (op x1 (d1 x1 x2))) = (d1 (d4 x0 (d1 x1 x2)) (op (op (d1 x1 x2) x2) (d1 x1 x2)))).trans ((e160 x0 (d1 x1 x2) x2) : (d1 (d4 x0 (d1 x1 x2)) (op (op (d1 x1 x2) x2) (d1 x1 x2))) = x0))
  obtain ⟨d5, e193⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x0 (op (op x1 x0) x1)) := ⟨fun x0 x1 => (d1 x0 (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e195 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e193 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (d1 x0 (op (op x1 x0) x1)) x1)).trans ((e161 x0 x1 x0) : (d4 (d1 x0 (op (op x1 x0) x1)) x1) = x0))
  have e209 : ∀ (x0 x1 x2 : M), (d1 x0 (op (op x1 x2) x1)) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x2) x1))) (e195 x0 x1).symm) : (d1 x0 (op (op x1 x2) x1)) = (d1 (d4 (d5 x0 x1) x1) (op (op x1 x2) x1))).trans ((e160 (d5 x0 x1) x1 x2) : (d1 (d4 (d5 x0 x1) x1) (op (op x1 x2) x1)) = (d5 x0 x1)))
  have e384 : ∀ (x0 x1 x2 : M), (d1 (d4 x0 (op x1 x1)) (op x2 (op x1 x1))) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 (d4 x0 (op x1 x1)) (op x2 h))) (e36 x2 x1).symm) : (d1 (d4 x0 (op x1 x1)) (op x2 (op x1 x1))) = (d1 (d4 x0 (op x1 x1)) (op x2 (d1 x2 (d2 (op x2 x1) x1))))).trans ((congrArg (fun (h : M) => (d1 (d4 x0 h) (op x2 (d1 x2 (d2 (op x2 x1) x1))))) (e36 x2 x1).symm) : (d1 (d4 x0 (op x1 x1)) (op x2 (d1 x2 (d2 (op x2 x1) x1)))) = (d1 (d4 x0 (d1 x2 (d2 (op x2 x1) x1))) (op x2 (d1 x2 (d2 (op x2 x1) x1)))))).trans ((e182 x0 x2 (d2 (op x2 x1) x1)) : (d1 (d4 x0 (d1 x2 (d2 (op x2 x1) x1))) (op x2 (d1 x2 (d2 (op x2 x1) x1)))) = x0))
  obtain ⟨d6, e391⟩ : ∃ d6 : M → M → M → M, ∀ (x0 x1 x2 : M), (d6 x0 x1 x2) = (d1 x0 (op x1 (d1 x1 x2))) := ⟨fun x0 x1 x2 => (d1 x0 (op x1 (d1 x1 x2))), fun x0 x1 x2 => rfl⟩
  have e392 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 (d1 x1 x2))) = (d6 x0 x1 x2) := fun x0 x1 x2 => ((e391 x0 x1 x2).symm : (d1 x0 (op x1 (d1 x1 x2))) = (d6 x0 x1 x2))
  have e435 : ∀ (x0 x1 x2 : M), (d6 (op x0 (op x1 (d1 x1 x2))) x1 x2) = x0 := fun x0 x1 x2 => (((e392 (op x0 (op x1 (d1 x1 x2))) x1 x2).symm : (d6 (op x0 (op x1 (d1 x1 x2))) x1 x2) = (d1 (op x0 (op x1 (d1 x1 x2))) (op x1 (d1 x1 x2)))).trans ((e7 x0 (op x1 (d1 x1 x2))) : (d1 (op x0 (op x1 (d1 x1 x2))) (op x1 (d1 x1 x2))) = x0))
  have e436 : ∀ (x0 x1 x2 : M), (d6 x0 (op x1 x2) x2) = (d5 x0 x1) := fun x0 x1 x2 => ((((e392 x0 (op x1 x2) x2).symm : (d6 x0 (op x1 x2) x2) = (d1 x0 (op (op x1 x2) (d1 (op x1 x2) x2)))).trans ((congrArg (fun (h : M) => (d1 x0 (op (op x1 x2) h))) (e7 x1 x2)) : (d1 x0 (op (op x1 x2) (d1 (op x1 x2) x2))) = (d1 x0 (op (op x1 x2) x1)))).trans ((e209 x0 x1 x2) : (d1 x0 (op (op x1 x2) x1)) = (d5 x0 x1)))
  obtain ⟨d7, e500⟩ : ∃ d7 : M → M → M → M, ∀ (x0 x1 x2 : M), (d7 x0 x1 x2) = (op x0 (op x1 (d1 x1 x2))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (d1 x1 x2))), fun x0 x1 x2 => rfl⟩
  have e502 : ∀ (x0 x1 x2 : M), (d6 (d7 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 h x1 x2)) (e500 x0 x1 x2)) : (d6 (d7 x0 x1 x2) x1 x2) = (d6 (op x0 (op x1 (d1 x1 x2))) x1 x2)).trans ((e435 x0 x1 x2) : (d6 (op x0 (op x1 (d1 x1 x2))) x1 x2) = x0))
  have e518 : ∀ (x0 x1 x2 : M), (d5 (d7 x0 (op x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e436 (d7 x0 (op x1 x2) x2) x1 x2).symm : (d5 (d7 x0 (op x1 x2) x2) x1) = (d6 (d7 x0 (op x1 x2) x2) (op x1 x2) x2)).trans ((e502 x0 (op x1 x2) x2) : (d6 (d7 x0 (op x1 x2) x2) (op x1 x2) x2) = x0))
  obtain ⟨d8, e562⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (d7 x0 (op x1 x0) x0) := ⟨fun x0 x1 => (d7 x0 (op x1 x0) x0), fun x0 x1 => rfl⟩
  have e564 : ∀ (x0 x1 : M), (d5 (d8 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e562 x0 x1)) : (d5 (d8 x0 x1) x1) = (d5 (d7 x0 (op x1 x0) x0) x1)).trans ((e518 x0 x1 x0) : (d5 (d7 x0 (op x1 x0) x0) x1) = x0))
  have e575 : ∀ (x0 x1 : M), (d4 x0 x1) = (d8 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e564 x0 x1).symm) : (d4 x0 x1) = (d4 (d5 (d8 x0 x1) x1) x1)).trans ((e195 (d8 x0 x1) x1) : (d4 (d5 (d8 x0 x1) x1) x1) = (d8 x0 x1)))
  have e823 : ∀ (x0 x1 x2 : M), (d1 (d8 x0 (op x1 x1)) (op x2 (op x1 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 (op x1 x1)))) (e575 x0 (op x1 x1)).symm) : (d1 (d8 x0 (op x1 x1)) (op x2 (op x1 x1))) = (d1 (d4 x0 (op x1 x1)) (op x2 (op x1 x1)))).trans ((e384 x0 x1 x2) : (d1 (d4 x0 (op x1 x1)) (op x2 (op x1 x1))) = x0))
  have e826 : ∀ (x0 x1 x2 : M), (d1 (d8 x0 (op x1 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d8 x0 (op x1 x1)) h)) (e6 x2 (op x1 x1)).symm) : (d1 (d8 x0 (op x1 x1)) x2) = (d1 (d8 x0 (op x1 x1)) (op (d1 x2 (op x1 x1)) (op x1 x1)))).trans ((e823 x0 x1 (d1 x2 (op x1 x1))) : (d1 (d8 x0 (op x1 x1)) (op (d1 x2 (op x1 x1)) (op x1 x1))) = x0))
  have e909 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e36 (d8 x1 (op x0 x0)) x0).symm : (op x0 x0) = (d1 (d8 x1 (op x0 x0)) (d2 (op (d8 x1 (op x0 x0)) x0) x0))).trans ((e826 x1 x0 (d2 (op (d8 x1 (op x0 x0)) x0) x0)) : (d1 (d8 x1 (op x0 x0)) (d2 (op (d8 x1 (op x0 x0)) x0) x0)) = x1))
  intro ua ub
  exact (e909 ua ua).symm.trans (e909 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) (op x0 x1))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
