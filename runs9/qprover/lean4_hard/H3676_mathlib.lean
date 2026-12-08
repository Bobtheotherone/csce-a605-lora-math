import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op (op (op x0 (op x1 x3)) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op (op (op x0 (op x1 x3)) x0) x1)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (op (op x2 (op x0 x3)) x2) x0)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x1) (op (op (op x2 (op x0 x3)) x2) x0)) x0) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 (op x1 x2)) x0) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (d1 x2 x0 x3) x0)) x0) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op h x0)) x0)) (e9 x2 x0 x3).symm) : (op (op (op x0 x1) (op (d1 x2 x0 x3) x0)) x0) = (op (op (op x0 x1) (op (op (op x2 (op x0 x3)) x2) x0)) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 x1) (op (op (op x2 (op x0 x3)) x2) x0)) x0) = x2))
  have e17 : ∀ (x0 x1 x3 x4 : M), (op (op x0 x1) (op (d1 (op x4 x0) x0 x3) x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x1) (op (d1 h x0 x3) x0)), (e16 x0 x1 h x3)⟩) (op (op x0 x1) (op (d1 (op x4 x0) x0 x3) x0)) x4 (e16 x0 x1 (op x4 x0) x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x0) (op (d1 x0 x1 x0) x1)) := ⟨fun x0 x1 => (op (op x1 x0) (op (d1 x0 x1 x0) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x0 x1)) (op (d1 (op x0 x1) x1 (op x0 x1)) x1))).trans ((e17 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op x0 x1)) (op (d1 (op x0 x1) x1 (op x0 x1)) x1)) = x0))
  have e23 : ∀ (x0 x1 x3 x4 : M), (op (d1 (op (op (op x0 x1) x4) x0) x0 x3) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 x1) h) x0)) (fun (h : M) => ⟨(op (d1 h x0 x3) x0), (e16 x0 x1 h x3)⟩) (op (d1 (op (op (op x0 x1) x4) x0) x0 x3) x0) x4 (e16 x0 x1 (op (op (op x0 x1) x4) x0) x3)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d3 x0 x1) := fun x0 x1 => ((e24 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d3 x0 x1))
  have e26 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d3 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e24 x2 x0)) : (op (op (op x0 x1) (d3 x2 x0)) x0) = (op (op (op x0 x1) (op (d1 x2 x0 x2) x0)) x0)).trans ((e16 x0 x1 x2 x2) : (op (op (op x0 x1) (op (d1 x2 x0 x2) x0)) x0) = x2))
  have e27 : ∀ (x0 x1 x2 : M), (d3 (op (op (op x0 x1) x2) x0) x0) = x2 := fun x0 x1 x2 => (((e24 (op (op (op x0 x1) x2) x0) x0) : (d3 (op (op (op x0 x1) x2) x0) x0) = (op (d1 (op (op (op x0 x1) x2) x0) x0 (op (op (op x0 x1) x2) x0)) x0)).trans ((e23 x0 x1 (op (op (op x0 x1) x2) x0) x2) : (op (d1 (op (op (op x0 x1) x2) x0) x0 (op (op (op x0 x1) x2) x0)) x0) = x2))
  have e29 : ∀ (x0 x1 x3 x4 : M), (d1 (op (op (op x0 x1) (op x4 x0)) x0) x0 x3) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 x1) (op h x0)) x0)) (fun (h : M) => ⟨(d1 h x0 x3), (e16 x0 x1 h x3)⟩) (d1 (op (op (op x0 x1) (op x4 x0)) x0) x0 x3) x4 (e16 x0 x1 (op (op (op x0 x1) (op x4 x0)) x0) x3)
  have e30 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x1) (op x2 x0)) x0) x0 x3) = x2 := fun x0 x1 x2 x3 => ((e29 x0 x1 x3 x2) : (d1 (op (op (op x0 x1) (op x2 x0)) x0) x0 x3) = x2)
  have e43 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (d3 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x1) (d3 h x0)), (e26 x0 x1 h)⟩) (op (op x0 x1) (d3 (op x3 x0) x0)) x3 (e26 x0 x1 (op x3 x0))
  have e44 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d3 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e43 x0 x1 x2) : (op (op x0 x1) (d3 (op x2 x0) x0)) = x2)
  have e54 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (d3 x3 x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) h) x0), (e27 x0 x1 h)⟩) (op (op (op x0 x1) (d3 x3 x0)) x0) x3 (e27 x0 x1 (d3 x3 x0))
  obtain ⟨d4, e55⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x0) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) x1), fun x0 x1 => rfl⟩
  have e56 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x0) = (d4 x1 x0) := fun x0 x1 => ((e55 x1 x0).symm : (op (op (op x0 x1) x1) x0) = (d4 x1 x0))
  have e58 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e55 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (op x1 (d3 x0 x1)) (d3 x0 x1)) x1)).trans ((e54 x1 (d3 x0 x1) x0) : (op (op (op x1 (d3 x0 x1)) (d3 x0 x1)) x1) = x0))
  have e59 : ∀ (x0 x1 x2 : M), (d3 (op (d1 x0 x1 x2) x0) x0) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op h x0) x0)) (e9 x0 x1 x2).symm) : (d3 (op (d1 x0 x1 x2) x0) x0) = (d3 (op (op (op x0 (op x1 x2)) x0) x0) x0)).trans ((e27 x0 (op x1 x2) x0) : (d3 (op (op (op x0 (op x1 x2)) x0) x0) x0) = x0))
  have e190 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e30 x1 x0 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op (op (op x1 x0) (op (d1 x0 x1 x0) x1)) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op (op (op x1 x0) h) x1) x1 x2)) (e25 x0 x1)) : (d1 (op (op (op x1 x0) (op (d1 x0 x1 x0) x1)) x1) x1 x2) = (d1 (op (op (op x1 x0) (d3 x0 x1)) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e26 x1 x0 x0)) : (d1 (op (op (op x1 x0) (d3 x0 x1)) x1) x1 x2) = (d1 x0 x1 x2)))
  have e191 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e56 x1 (op x0 x1)).symm) : (d1 (d4 (op x0 x1) x1) x1 x2) = (d1 (op (op (op x1 (op x0 x1)) (op x0 x1)) x1) x1 x2)).trans ((e30 x1 (op x0 x1) x0 x2) : (d1 (op (op (op x1 (op x0 x1)) (op x0 x1)) x1) x1 x2) = x0))
  have e212 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x0) = (d4 x0 x0) := fun x0 x1 x2 => (((e58 (op (d1 x0 x1 x2) x0) x0).symm : (op (d1 x0 x1 x2) x0) = (d4 (d3 (op (d1 x0 x1 x2) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e59 x0 x1 x2)) : (d4 (d3 (op (d1 x0 x1 x2) x0) x0) x0) = (d4 x0 x0)))
  have e213 : ∀ (x0 : M), (d3 (d3 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e25 x0 x0).symm) : (d3 (d3 x0 x0) x0) = (d3 (op (d1 x0 x0 x0) x0) x0)).trans ((e59 x0 x0 x0) : (d3 (op (d1 x0 x0 x0) x0) x0) = x0))
  have e214 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (op (op x0 x3) x0) := fun x0 x1 x2 x3 => (((e44 x0 x3 (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (op (op x0 x3) (d3 (op (d1 x0 x1 x2) x0) x0))).trans ((congrArg (fun (h : M) => (op (op x0 x3) h)) (e59 x0 x1 x2)) : (op (op x0 x3) (d3 (op (d1 x0 x1 x2) x0) x0)) = (op (op x0 x3) x0)))
  have e219 : ∀ (x0 : M), (d3 x0 x0) = (d4 x0 x0) := fun x0 => (((e58 (d3 x0 x0) x0).symm : (d3 x0 x0) = (d4 (d3 (d3 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e213 x0)) : (d4 (d3 (d3 x0 x0) x0) x0) = (d4 x0 x0)))
  have e222 : ∀ (x0 : M), (d4 (d4 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h x0)) (e219 x0).symm) : (d4 (d4 x0 x0) x0) = (d4 (d3 x0 x0) x0)).trans ((e58 x0 x0) : (d4 (d3 x0 x0) x0) = x0))
  have e263 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x0 x1) = (d1 x0 x2 x3) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (d1 h x0 x1)) (e222 x0).symm) : (d1 x0 x0 x1) = (d1 (d4 (d4 x0 x0) x0) x0 x1)).trans ((congrArg (fun (h : M) => (d1 (d4 h x0) x0 x1)) (e212 x0 x2 x3).symm) : (d1 (d4 (d4 x0 x0) x0) x0 x1) = (d1 (d4 (op (d1 x0 x2 x3) x0) x0) x0 x1))).trans ((e191 (d1 x0 x2 x3) x0 x1) : (d1 (d4 (op (d1 x0 x2 x3) x0) x0) x0 x1) = (d1 x0 x2 x3)))
  have e265 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e190 x0 x0 x0) : (d1 x0 x0 x0) = (d1 x0 x0 x0)).trans ((e263 x0 x0 x1 x2) : (d1 x0 x0 x0) = (d1 x0 x1 x2)))
  have e280 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2) = (d1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((e263 x0 x0 x1 x2).symm : (d1 x0 x1 x2) = (d1 x0 x0 x0)).trans ((e265 x0 x3 x4) : (d1 x0 x0 x0) = (d1 x0 x3 x4)))
  have e297 : ∀ (x0 x1 x2 x3 : M), (d1 (d4 (op x0 x1) x1) x2 x3) = x0 := fun x0 x1 x2 x3 => (((e280 (d4 (op x0 x1) x1) x1 x0 x2 x3).symm : (d1 (d4 (op x0 x1) x1) x2 x3) = (d1 (d4 (op x0 x1) x1) x1 x0)).trans ((e191 x0 x1 x0) : (d1 (d4 (op x0 x1) x1) x1 x0) = x0))
  have e393 : ∀ (x1 x2 x3 x4 : M), (d4 (op (d1 x4 x2 x3) x1) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d1 h x2 x3)) (fun (h : M) => ⟨(d4 (op h x1) x1), (e297 h x1 x2 x3)⟩) (d4 (op (d1 x4 x2 x3) x1) x1) x4 (e297 (d1 x4 x2 x3) x1 x2 x3)
  obtain ⟨d5, e394⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (d4 (op x0 x0) x0) := ⟨fun x0 => (d4 (op x0 x0) x0), fun x0 => rfl⟩
  have e397 : ∀ (x0 x1 x2 : M), (d5 (d1 x0 x1 x2)) = x0 := fun x0 x1 x2 => (((e394 (d1 x0 x1 x2)) : (d5 (d1 x0 x1 x2)) = (d4 (op (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e393 (d1 x0 x1 x2) x1 x2 x0) : (d4 (op (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x0))
  have e415 : ∀ (x0 x1 : M), (d5 (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h)) (e214 x0 x0 x0 x1).symm) : (d5 (op (op x0 x1) x0)) = (d5 (d1 x0 x0 x0))).trans ((e397 x0 x0 x0) : (d5 (d1 x0 x0 x0)) = x0))
  have e428 : ∀ (x1 x2 : M), (op (op (d5 x2) x1) (d5 x2)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d5 h)) (fun (h : M) => ⟨(op (op h x1) h), (e415 h x1)⟩) (op (op (d5 x2) x1) (d5 x2)) x2 (e415 (d5 x2) x1)
  obtain ⟨d6, e429⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e430 : ∀ (x0 : M), (op (op x0 x0) x0) = (d6 x0) := fun x0 => ((e429 x0).symm : (op (op x0 x0) x0) = (d6 x0))
  have e432 : ∀ (x0 : M), (d6 (d5 x0)) = x0 := fun x0 => (((e429 (d5 x0)) : (d6 (d5 x0)) = (op (op (d5 x0) (d5 x0)) (d5 x0))).trans ((e428 (d5 x0) x0) : (op (op (d5 x0) (d5 x0)) (d5 x0)) = x0))
  have e446 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d6 x0) := fun x0 x1 => (((e432 (op (op x0 x1) x0)).symm : (op (op x0 x1) x0) = (d6 (d5 (op (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (d6 h)) (e415 x0 x1)) : (d6 (d5 (op (op x0 x1) x0))) = (d6 x0)))
  have e450 : ∀ (x0 : M), (d2 (d6 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e430 x0).symm) : (d2 (d6 x0) x0) = (d2 (op (op x0 x0) x0) x0)).trans ((e21 (op x0 x0) x0) : (d2 (op (op x0 x0) x0) x0) = (op x0 x0)))
  have e484 : ∀ (x0 x1 : M), (op x0 x1) = (d2 (d6 x0) x0) := fun x0 x1 => (((e21 (op x0 x1) x0).symm : (op x0 x1) = (d2 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e446 x0 x1)) : (d2 (op (op x0 x1) x0) x0) = (d2 (d6 x0) x0)))
  have e499 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => (((e450 x0).symm : (op x0 x0) = (d2 (d6 x0) x0)).trans ((e484 x0 x1).symm : (d2 (d6 x0) x0) = (op x0 x1)))
  have e502 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 x1)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x0)) (e499 (op x0 x1) (d3 x2 x0))) : (op (op (op x0 x1) (op x0 x1)) x0) = (op (op (op x0 x1) (d3 x2 x0)) x0)).trans ((e26 x0 x1 x2) : (op (op (op x0 x1) (d3 x2 x0)) x0) = x2))
  intro ua ub
  exact (e502 ua ua ua).symm.trans (e502 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op (op (op x0 (op x1 x3)) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
