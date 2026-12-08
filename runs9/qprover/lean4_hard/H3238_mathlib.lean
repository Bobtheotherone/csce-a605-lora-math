import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op (op x2 x1) x0) x3)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op (op x2 x1) x0) x3)) x0)) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op (op x2 x0) x1) x3)) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op (op x2 x0) x1) x3)) x1)) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op x4 x0) (op (op (op x2 x0) (op x4 x0)) x3)) (op x4 x0))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h (op (op (op x2 x0) h) x3)) h)) x0), (e2 x0 h x2 x3)⟩) (op (op x0 (op (op (op x4 x0) (op (op (op x2 x0) (op x4 x0)) x3)) (op x4 x0))) x0) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 (op (op (op x0 x1) x0) x0)) x0)) x1) := ⟨fun x0 x1 => (op (op x1 (op (op x0 (op (op (op x0 x1) x0) x0)) x0)) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 (op (op (op x0 x1) x0) x0)) x0)) x1) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op x1 (op (op x0 (op (op (op x0 x1) x0) x0)) x0)) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op (op (op (op x0 x1) x1) (op x0 x1)) (op x0 x1))) (op x0 x1))) x1)).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op (op (op (op x0 x1) x1) (op x0 x1)) (op x0 x1))) (op x0 x1))) x1) = x0))
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op x0 x4) x0) x0) (op (op (op x2 x0) (op (op (op x0 x4) x0) x0)) x3)) (op (op (op x0 x4) x0) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op h (op (op (op x2 x0) h) x3)) h), (e2 x0 h x2 x3)⟩) (op (op (op (op (op x0 x4) x0) x0) (op (op (op x2 x0) (op (op (op x0 x4) x0) x0)) x3)) (op (op (op x0 x4) x0) x0)) x4 (e2 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op (op (op x0 x1) x0) x0)) x0) := ⟨fun x0 x1 => (op (op x0 (op (op (op x0 x1) x0) x0)) x0), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (op x0 (op (op (op x0 x1) x0) x0)) x0) = (d3 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (op x0 (op (op (op x0 x1) x0) x0)) x0) = (d3 x0 x1))
  have e18 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1 x0)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e16 x1 x0)) : (op (op (op x0 (d3 x1 x0)) x0) x0) = (op (op (op x0 (op (op x1 (op (op (op x1 x0) x1) x1)) x1)) x0) x0)).trans ((e2 x0 x1 x1 x1) : (op (op (op x0 (op (op x1 (op (op (op x1 x0) x1) x1)) x1)) x0) x0) = x1))
  have e19 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0) x0) = x1 := fun x0 x1 => (((e16 (op (op (op x0 x1) x0) x0) x0) : (d3 (op (op (op x0 x1) x0) x0) x0) = (op (op (op (op (op x0 x1) x0) x0) (op (op (op (op (op (op x0 x1) x0) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0))) (op (op (op x0 x1) x0) x0))).trans ((e15 x0 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op x0 x1) x0) x0) (op (op (op (op (op (op x0 x1) x0) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0))) (op (op (op x0 x1) x0) x0)) = x1))
  have e22 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x0 (op x1 x2)) x0)) x0) x0) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x0 (op h x2)) x0)) x0) x0)) (e2 x0 x1 x0 x0).symm) : (op (op (op x0 (op (op x0 (op x1 x2)) x0)) x0) x0) = (op (op (op x0 (op (op x0 (op (op (op (op x0 (op (op x1 (op (op (op x0 x0) x1) x0)) x1)) x0) x0) x2)) x0)) x0) x0)).trans ((e2 x0 x0 (op x0 (op (op x1 (op (op (op x0 x0) x1) x0)) x1)) x2) : (op (op (op x0 (op (op x0 (op (op (op (op x0 (op (op x1 (op (op (op x0 x0) x1) x0)) x1)) x0) x0) x2)) x0)) x0) x0) = x0))
  have e38 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h x0)), (e18 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0) x0)) x2 (e18 x0 (op (op x2 x0) x0))
  have e39 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0) x0)) = x1 := fun x0 x1 => ((e38 x0 x1) : (op x0 (d3 (op (op x1 x0) x0) x0)) = x1)
  have e45 : ∀ (x0 x2 : M), (op (op (op x0 (d3 x2 x0)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op (op x0 h) x0) x0), (e19 x0 h)⟩) (op (op (op x0 (d3 x2 x0)) x0) x0) x2 (e19 x0 (d3 x2 x0))
  obtain ⟨d4, e46⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e47 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d4 x1 x0) := fun x0 x1 => ((e46 x1 x0).symm : (op (op (op x0 x1) x0) x0) = (d4 x1 x0))
  have e48 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e46 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op (op x1 x0) x1) x1) x1)).trans ((e19 x1 x0) : (d3 (op (op (op x1 x0) x1) x1) x1) = x0))
  have e49 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e46 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (op x1 (d3 x0 x1)) x1) x1)).trans ((e45 x1 x0) : (op (op (op x1 (d3 x0 x1)) x1) x1) = x0))
  have e60 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e7 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e47 x0 x1)) : (d1 (op (op (op x0 x1) x0) x0) x0) = (d1 (d4 x1 x0) x0)))
  have e72 : ∀ (x0 x1 : M), (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op (op x0 x1) x1) x1))) (e39 x1 x0).symm) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1))).trans ((e7 x1 (d3 (op (op x0 x1) x1) x1)) : (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1)) = x1))
  have e78 : ∀ (x0 x1 : M), (op (op x0 (d4 x1 x0)) x0) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e47 x0 x1).symm) : (op (op x0 (d4 x1 x0)) x0) = (op (op x0 (op (op (op x0 x1) x0) x0)) x0)).trans ((e17 x0 x1) : (op (op x0 (op (op (op x0 x1) x0) x0)) x0) = (d3 x0 x1)))
  have e83 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = (d4 (d4 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e78 x0 x1).symm) : (op (d3 x0 x1) x0) = (op (op (op x0 (d4 x1 x0)) x0) x0)).trans ((e47 x0 (d4 x1 x0)) : (op (op (op x0 (d4 x1 x0)) x0) x0) = (d4 (d4 x1 x0) x0)))
  obtain ⟨d5, e102⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e104 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e102 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op (op x0 x1) x1) x1))).trans ((e72 x0 x1) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1))
  have e109 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e104 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e6 x1 (d5 x0 x1)) : (op (d1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e120 : ∀ (x0 x1 : M), (d1 (d4 (d5 x0 x1) x0) x0) = (op x1 x0) := fun x0 x1 => (((e60 x0 (d5 x0 x1)).symm : (d1 (d4 (d5 x0 x1) x0) x0) = (op (op x0 (d5 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e109 x0 x1)) : (op (op x0 (d5 x0 x1)) x0) = (op x1 x0)))
  have e127 : ∀ (x0 x1 : M), (d1 (d4 (d4 x0 x1) x1) x1) = (d3 x1 x0) := fun x0 x1 => (((e60 x1 (d4 x0 x1)).symm : (d1 (d4 (d4 x0 x1) x1) x1) = (op (op x1 (d4 x0 x1)) x1)).trans ((e78 x1 x0) : (op (op x1 (d4 x0 x1)) x1) = (d3 x1 x0)))
  have e128 : ∀ (x0 x1 : M), (d1 (d4 x0 x1) x1) = (d3 x1 (d3 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d4 h x1) x1)) (e49 x0 x1).symm) : (d1 (d4 x0 x1) x1) = (d1 (d4 (d4 (d3 x0 x1) x1) x1) x1)).trans ((e127 (d3 x0 x1) x1) : (d1 (d4 (d4 (d3 x0 x1) x1) x1) x1) = (d3 x1 (d3 x0 x1))))
  have e195 : ∀ (x0 x1 : M), (d3 x0 (d3 (d5 x0 x1) x0)) = (op x1 x0) := fun x0 x1 => (((e128 (d5 x0 x1) x0).symm : (d3 x0 (d3 (d5 x0 x1) x0)) = (d1 (d4 (d5 x0 x1) x0) x0)).trans ((e120 x0 x1) : (d1 (d4 (d5 x0 x1) x0) x0) = (op x1 x0)))
  have e196 : ∀ (x0 x1 : M), (d4 (op x0 x1) (d3 (d5 x1 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d3 (d5 x1 x0) x1))) (e195 x1 x0).symm) : (d4 (op x0 x1) (d3 (d5 x1 x0) x1)) = (d4 (d3 x1 (d3 (d5 x1 x0) x1)) (d3 (d5 x1 x0) x1))).trans ((e49 x1 (d3 (d5 x1 x0) x1)) : (d4 (d3 x1 (d3 (d5 x1 x0) x1)) (d3 (d5 x1 x0) x1)) = x1))
  have e279 : ∀ (x0 x1 : M), (d4 x0 (d3 (d5 x1 (d1 x0 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d3 (d5 x1 (d1 x0 x1)) x1))) (e6 x0 x1).symm) : (d4 x0 (d3 (d5 x1 (d1 x0 x1)) x1)) = (d4 (op (d1 x0 x1) x1) (d3 (d5 x1 (d1 x0 x1)) x1))).trans ((e196 (d1 x0 x1) x1) : (d4 (op (d1 x0 x1) x1) (d3 (d5 x1 (d1 x0 x1)) x1)) = x1))
  have e318 : ∀ (x0 x2 : M), (d3 (d5 (d4 x0 x2) (d1 x0 (d4 x0 x2))) (d4 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d3 (d5 h (d1 x0 h)) h), (e279 x0 h)⟩) (d3 (d5 (d4 x0 x2) (d1 x0 (d4 x0 x2))) (d4 x0 x2)) x2 (e279 x0 (d4 x0 x2))
  obtain ⟨d6, e319⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d3 (d5 x0 (d1 x1 x0)) x0) := ⟨fun x0 x1 => (d3 (d5 x0 (d1 x1 x0)) x0), fun x0 x1 => rfl⟩
  have e322 : ∀ (x0 x1 : M), (d6 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e319 (d4 x0 x1) x0) : (d6 (d4 x0 x1) x0) = (d3 (d5 (d4 x0 x1) (d1 x0 (d4 x0 x1))) (d4 x0 x1))).trans ((e318 x0 x1) : (d3 (d5 (d4 x0 x1) (d1 x0 (d4 x0 x1))) (d4 x0 x1)) = x1))
  have e340 : ∀ (x0 x1 : M), (d6 x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (d3 x0 x1))) (e49 x0 x1).symm) : (d6 x0 (d3 x0 x1)) = (d6 (d4 (d3 x0 x1) x1) (d3 x0 x1))).trans ((e322 (d3 x0 x1) x1) : (d6 (d4 (d3 x0 x1) x1) (d3 x0 x1)) = x1))
  have e590 : ∀ (x0 x1 x2 : M), (d4 (d3 x0 (d3 (op x1 x2) x0)) x0) = x0 := fun x0 x1 x2 => ((((((((congrArg (fun (h : M) => (d4 h x0)) (e49 (d3 x0 (d3 (op x1 x2) x0)) x0).symm) : (d4 (d3 x0 (d3 (op x1 x2) x0)) x0) = (d4 (d4 (d3 (d3 x0 (d3 (op x1 x2) x0)) x0) x0) x0)).trans ((e83 x0 (d3 (d3 x0 (d3 (op x1 x2) x0)) x0)).symm : (d4 (d4 (d3 (d3 x0 (d3 (op x1 x2) x0)) x0) x0) x0) = (op (d3 x0 (d3 (d3 x0 (d3 (op x1 x2) x0)) x0)) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e128 (d3 x0 (d3 (op x1 x2) x0)) x0).symm) : (op (d3 x0 (d3 (d3 x0 (d3 (op x1 x2) x0)) x0)) x0) = (op (d1 (d4 (d3 x0 (d3 (op x1 x2) x0)) x0) x0) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e60 x0 (d3 x0 (d3 (op x1 x2) x0))).symm) : (op (d1 (d4 (d3 x0 (d3 (op x1 x2) x0)) x0) x0) x0) = (op (op (op x0 (d3 x0 (d3 (op x1 x2) x0))) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e128 (op x1 x2) x0).symm) : (op (op (op x0 (d3 x0 (d3 (op x1 x2) x0))) x0) x0) = (op (op (op x0 (d1 (d4 (op x1 x2) x0) x0)) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e60 x0 (op x1 x2)).symm) : (op (op (op x0 (d1 (d4 (op x1 x2) x0) x0)) x0) x0) = (op (op (op x0 (op (op x0 (op x1 x2)) x0)) x0) x0))).trans ((e22 x0 x1 x2) : (op (op (op x0 (op (op x0 (op x1 x2)) x0)) x0) x0) = x0))
  have e610 : ∀ (x0 x1 x2 : M), (d3 (op x0 x1) x2) = x2 := fun x0 x1 x2 => ((((e340 x2 (d3 (op x0 x1) x2)).symm : (d3 (op x0 x1) x2) = (d6 x2 (d3 x2 (d3 (op x0 x1) x2)))).trans ((congrArg (fun (h : M) => (d6 h (d3 x2 (d3 (op x0 x1) x2)))) (e590 x2 x0 x1).symm) : (d6 x2 (d3 x2 (d3 (op x0 x1) x2))) = (d6 (d4 (d3 x2 (d3 (op x0 x1) x2)) x2) (d3 x2 (d3 (op x0 x1) x2))))).trans ((e322 (d3 x2 (d3 (op x0 x1) x2)) x2) : (d6 (d4 (d3 x2 (d3 (op x0 x1) x2)) x2) (d3 x2 (d3 (op x0 x1) x2))) = x2))
  have e615 : ∀ (x0 x1 : M), (d3 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e6 x0 x0).symm) : (d3 x0 x1) = (d3 (op (d1 x0 x0) x0) x1)).trans ((e610 (d1 x0 x0) x0 x1) : (d3 (op (d1 x0 x0) x0) x1) = x1))
  have e648 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e615 (d4 x1 x0) x0).symm : x0 = (d3 (d4 x1 x0) x0)).trans ((e48 x1 x0) : (d3 (d4 x1 x0) x0) = x1))
  intro ua ub
  exact (e648 ua ua).symm.trans (e648 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op (op x2 x1) x0) x3)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
