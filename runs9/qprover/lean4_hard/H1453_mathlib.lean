import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 (op x3 x1)) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 (op x3 x1)) x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op (op x2 (op x3 x0)) x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op (op x2 (op x3 x0)) x1)) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op x0 (op (op x1 (op x2 x3)) x0)) := ⟨fun x0 x1 x2 x3 => (op x0 (op (op x1 (op x2 x3)) x0)), fun x0 x1 x2 x3 => rfl⟩
  have e9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x2 x3)) x0)) = (d1 x0 x1 x2 x3) := fun x0 x1 x2 x3 => ((e8 x0 x1 x2 x3).symm : (op x0 (op (op x1 (op x2 x3)) x0)) = (d1 x0 x1 x2 x3))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (d1 x1 x2 x3 x0) x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e9 x1 x2 x3 x0).symm) : (op x0 (op x0 (op (d1 x1 x2 x3 x0) x0))) = (op x0 (op x0 (op (op x1 (op (op x2 (op x3 x0)) x1)) x0)))).trans ((e4 x0 x1 x2 x3) : (op x0 (op x0 (op (op x1 (op (op x2 (op x3 x0)) x1)) x0))) = x1))
  have e18 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (d1 (op x0 x4) x2 x3 x0) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x2 x3 x0) x0)), (e17 x0 h x2 x3)⟩) (op x0 (op (d1 (op x0 x4) x2 x3 x0) x0)) x4 (e17 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x0 x0 x1) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x0 x0 x1) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x1 x1 x0) x0)))).trans ((e17 x0 x1 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x1 x0) x0))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) (op x0 x1) (op x0 x1) x0) x0))).trans ((e18 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) (op x0 x1) (op x0 x1) x0) x0)) = x1))
  have e24 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op x0 (op x0 x4)) x2 x3 x0) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x2 x3 x0) x0), (e17 x0 h x2 x3)⟩) (op (d1 (op x0 (op x0 x4)) x2 x3 x0) x0) x4 (e17 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e25 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x1 x1 x0) x0)))).trans ((e17 x0 x1 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x1 x0) x0))) = x1))
  have e28 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e25 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0)).trans ((e24 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0) = x1))
  have e29 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 (op x0 x1)) x2 x3 x0) x0) = x1 := fun x0 x1 x2 x3 => ((e24 x0 x2 x3 x1) : (op (d1 (op x0 (op x0 x1)) x2 x3 x0) x0) = x1)
  have e30 : ∀ (x0 x2 x3 x4 : M), (d1 (op x0 (op x0 (op x4 x0))) x2 x3 x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d1 h x2 x3 x0), (e17 x0 h x2 x3)⟩) (d1 (op x0 (op x0 (op x4 x0))) x2 x3 x0) x4 (e17 x0 (op x0 (op x0 (op x4 x0))) x2 x3)
  have e31 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x0 (op x1 x0))) x2 x3 x0) = x1 := fun x0 x1 x2 x3 => ((e30 x0 x2 x3 x1) : (d1 (op x0 (op x0 (op x1 x0))) x2 x3 x0) = x1)
  have e45 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = (d1 x0 x2 x2 (d3 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e27 x2 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x2 (op x2 (d3 x1 x2))) x0))).trans ((e9 x0 x2 x2 (d3 x1 x2)) : (op x0 (op (op x2 (op x2 (d3 x1 x2))) x0)) = (d1 x0 x2 x2 (d3 x1 x2))))
  have e47 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e22 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e27 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e51 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1 x2 x3) x3) = (d3 x0 x3) := fun x0 x1 x2 x3 => (((e28 x3 (op (d1 x0 x1 x2 x3) x3)).symm : (op (d1 x0 x1 x2 x3) x3) = (d3 (op x3 (op x3 (op (d1 x0 x1 x2 x3) x3))) x3)).trans ((congrArg (fun (h : M) => (d3 h x3)) (e17 x3 x0 x1 x2)) : (d3 (op x3 (op x3 (op (d1 x0 x1 x2 x3) x3))) x3) = (d3 x0 x3)))
  have e79 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d1 (op x1 (op x1 x0)) x2 x3 x1)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 (op x1 x0)) x2 x3 x1))) (e29 x1 x0 x2 x3).symm) : (d2 x0 (d1 (op x1 (op x1 x0)) x2 x3 x1)) = (d2 (op (d1 (op x1 (op x1 x0)) x2 x3 x1) x1) (d1 (op x1 (op x1 x0)) x2 x3 x1))).trans ((e22 (d1 (op x1 (op x1 x0)) x2 x3 x1) x1) : (d2 (op (d1 (op x1 (op x1 x0)) x2 x3 x1) x1) (d1 (op x1 (op x1 x0)) x2 x3 x1)) = x1))
  have e99 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e47 x1 x0).symm) : (d2 (d2 x0 x1) x1) = (d2 (op x1 (d3 x0 x1)) x1)).trans ((e22 x1 (d3 x0 x1)) : (d2 (op x1 (d3 x0 x1)) x1) = (d3 x0 x1)))
  have e110 : ∀ (x0 x1 x2 x3 : M), (d2 (d3 x0 x1) (d1 x0 x2 x3 x1)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x2 x3 x1))) (e51 x0 x2 x3 x1).symm) : (d2 (d3 x0 x1) (d1 x0 x2 x3 x1)) = (d2 (op (d1 x0 x2 x3 x1) x1) (d1 x0 x2 x3 x1))).trans ((e22 (d1 x0 x2 x3 x1) x1) : (d2 (op (d1 x0 x2 x3 x1) x1) (d1 x0 x2 x3 x1)) = x1))
  have e140 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x1 (d3 x2 x1)) x0) = (op x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e45 x0 x2 x1).symm) : (d2 (d1 x0 x1 x1 (d3 x2 x1)) x0) = (d2 (op x0 (op x2 x0)) x0)).trans ((e22 x0 (op x2 x0)) : (d2 (op x0 (op x2 x0)) x0) = (op x2 x0)))
  have e158 : ∀ (x0 x2 x3 x4 : M), (d1 (op (d2 x0 x4) (op (d2 x0 x4) x0)) x2 x3 (d2 x0 x4)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op h (op h x0)) x2 x3 h), (e79 x0 h x2 x3)⟩) (d1 (op (d2 x0 x4) (op (d2 x0 x4) x0)) x2 x3 (d2 x0 x4)) x4 (e79 x0 (d2 x0 x4) x2 x3)
  obtain ⟨d4, e159⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op x0 (op x0 x1)) x0 x0 x0) := ⟨fun x0 x1 => (d1 (op x0 (op x0 x1)) x0 x0 x0), fun x0 x1 => rfl⟩
  have e161 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e159 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1 x1))).trans ((e79 x0 x1 x1 x1) : (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1 x1)) = x1))
  have e162 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e159 (d2 x0 x1) x0) : (d4 (d2 x0 x1) x0) = (d1 (op (d2 x0 x1) (op (d2 x0 x1) x0)) (d2 x0 x1) (d2 x0 x1) (d2 x0 x1))).trans ((e158 x0 (d2 x0 x1) (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) (op (d2 x0 x1) x0)) (d2 x0 x1) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e171 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e161 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (d2 x1 (d4 x0 x1)))).trans ((e21 (d4 x0 x1) x1) : (op (d4 x0 x1) (d2 x1 (d4 x0 x1))) = x1))
  have e172 : ∀ (x0 x1 : M), (d2 x0 (d4 x0 x1)) = (d3 x1 (d4 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d4 x0 x1))) (e161 x1 x0).symm) : (d2 x0 (d4 x0 x1)) = (d2 (d2 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e99 x1 (d4 x0 x1)) : (d2 (d2 x1 (d4 x0 x1)) (d4 x0 x1)) = (d3 x1 (d4 x0 x1))))
  have e177 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (d4 x3 (d3 x0 x3)) := fun x0 x1 x2 x3 => (((e162 (d3 x0 x3) (d1 x0 x1 x2 x3)).symm : (d1 x0 x1 x2 x3) = (d4 (d2 (d3 x0 x3) (d1 x0 x1 x2 x3)) (d3 x0 x3))).trans ((congrArg (fun (h : M) => (d4 h (d3 x0 x3))) (e110 x0 x3 x1 x2)) : (d4 (d2 (d3 x0 x3) (d1 x0 x1 x2 x3)) (d3 x0 x3)) = (d4 x3 (d3 x0 x3))))
  have e205 : ∀ (x0 : M), (d3 x0 (d4 x0 x0)) = x0 := fun x0 => (((e172 x0 x0).symm : (d3 x0 (d4 x0 x0)) = (d2 x0 (d4 x0 x0))).trans ((e161 x0 x0) : (d2 x0 (d4 x0 x0)) = x0))
  have e250 : ∀ (x0 x1 : M), (d2 (d4 x0 (d3 x1 x0)) x1) = (op x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e177 x1 (d4 x0 x0) (d4 x0 x0) x0).symm) : (d2 (d4 x0 (d3 x1 x0)) x1) = (d2 (d1 x1 (d4 x0 x0) (d4 x0 x0) x0) x1)).trans ((congrArg (fun (h : M) => (d2 (d1 x1 (d4 x0 x0) (d4 x0 x0) h) x1)) (e205 x0).symm) : (d2 (d1 x1 (d4 x0 x0) (d4 x0 x0) x0) x1) = (d2 (d1 x1 (d4 x0 x0) (d4 x0 x0) (d3 x0 (d4 x0 x0))) x1))).trans ((e140 x1 (d4 x0 x0) x0) : (d2 (d1 x1 (d4 x0 x0) (d4 x0 x0) (d3 x0 (d4 x0 x0))) x1) = (op x0 x1)))
  have e263 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 x0 x1 x2 x3) x0) = (op x3 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x0)) (e177 x0 x1 x2 x3)) : (d2 (d1 x0 x1 x2 x3) x0) = (d2 (d4 x3 (d3 x0 x3)) x0)).trans ((e250 x3 x0) : (d2 (d4 x3 (d3 x0 x3)) x0) = (op x3 x0)))
  have e326 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) x2) = (op x0 x2) := fun x0 x1 x2 => ((((e263 x2 x1 x1 (d3 x0 x1)).symm : (op (d3 x0 x1) x2) = (d2 (d1 x2 x1 x1 (d3 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e45 x2 x0 x1).symm) : (d2 (d1 x2 x1 x1 (d3 x0 x1)) x2) = (d2 (op x2 (op x0 x2)) x2))).trans ((e22 x2 (op x0 x2)) : (d2 (op x2 (op x0 x2)) x2) = (op x0 x2)))
  have e337 : ∀ (x0 x1 : M), (d3 x0 x1) = x0 := fun x0 x1 => ((((e31 x0 (d3 x0 x1) x0 x0).symm : (d3 x0 x1) = (d1 (op x0 (op x0 (op (d3 x0 x1) x0))) x0 x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 (op x0 h)) x0 x0 x0)) (e326 x0 x1 x0)) : (d1 (op x0 (op x0 (op (d3 x0 x1) x0))) x0 x0 x0) = (d1 (op x0 (op x0 (op x0 x0))) x0 x0 x0))).trans ((e31 x0 x0 x0 x0) : (d1 (op x0 (op x0 (op x0 x0))) x0 x0 x0) = x0))
  have e354 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e337 x1 x0).symm) : (op x0 x1) = (op x0 (d3 x1 x0))).trans ((e47 x0 x1) : (op x0 (d3 x1 x0)) = (d2 x1 x0)))
  have e355 : ∀ (x0 x1 : M), (d2 x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((e354 (d4 x0 x1) x0).symm : (d2 x0 (d4 x0 x1)) = (op (d4 x0 x1) x0)).trans ((e171 x0 x1) : (op (d4 x0 x1) x0) = x1))
  have e356 : ∀ (x0 x2 : M), (d4 x0 (d2 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d4 x0 h), (e355 x0 h)⟩) (d4 x0 (d2 x0 x2)) x2 (e355 x0 (d2 x0 x2))
  have e357 : ∀ (x0 x1 : M), (d4 x0 (d2 x0 x1)) = x1 := fun x0 x1 => ((e356 x0 x1) : (d4 x0 (d2 x0 x1)) = x1)
  have e358 : ∀ (x0 x1 : M), (d4 x0 x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e355 x1 x0).symm) : (d4 x0 x1) = (d4 (d2 x1 (d4 x1 x0)) x1)).trans ((e162 x1 (d4 x1 x0)) : (d4 (d2 x1 (d4 x1 x0)) x1) = (d4 x1 x0)))
  have e365 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d1 x1 x2 x3 x0)) = x1 := fun x0 x1 x2 x3 => ((((e354 (d1 x1 x2 x3 x0) x0).symm : (d2 x0 (d1 x1 x2 x3 x0)) = (op (d1 x1 x2 x3 x0) x0)).trans ((e51 x1 x2 x3 x0) : (op (d1 x1 x2 x3 x0) x0) = (d3 x1 x0))).trans ((e337 x1 x0) : (d3 x1 x0) = x1))
  have e370 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (d4 x0 x3) := fun x0 x1 x2 x3 => (((e162 x3 (d1 x0 x1 x2 x3)).symm : (d1 x0 x1 x2 x3) = (d4 (d2 x3 (d1 x0 x1 x2 x3)) x3)).trans ((congrArg (fun (h : M) => (d4 h x3)) (e365 x3 x0 x1 x2)) : (d4 (d2 x3 (d1 x0 x1 x2 x3)) x3) = (d4 x0 x3)))
  have e382 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (d2 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 (d4 x0 h) x1)) (e337 x1 x0).symm) : (d2 (d4 x0 x1) x1) = (d2 (d4 x0 (d3 x1 x0)) x1)).trans ((e250 x0 x1) : (d2 (d4 x0 (d3 x1 x0)) x1) = (op x0 x1))).trans ((e354 x0 x1) : (op x0 x1) = (d2 x1 x0)))
  have e383 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = (d4 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x0)) (e382 x1 x0).symm) : (d2 (d2 x0 x1) x0) = (d2 (d2 (d4 x1 x0) x0) x0)).trans ((e99 (d4 x1 x0) x0) : (d2 (d2 (d4 x1 x0) x0) x0) = (d3 (d4 x1 x0) x0))).trans ((e337 (d4 x1 x0) x0) : (d3 (d4 x1 x0) x0) = (d4 x1 x0)))
  have e432 : ∀ (x0 x1 x2 x3 : M), (d4 (d2 (d2 x0 x1) x2) x3) = (d4 x3 x0) := fun x0 x1 x2 x3 => ((((((((e383 x3 (d2 (d2 x0 x1) x2)).symm : (d4 (d2 (d2 x0 x1) x2) x3) = (d2 (d2 x3 (d2 (d2 x0 x1) x2)) x3)).trans ((e354 x3 (d2 x3 (d2 (d2 x0 x1) x2))).symm : (d2 (d2 x3 (d2 (d2 x0 x1) x2)) x3) = (op x3 (d2 x3 (d2 (d2 x0 x1) x2))))).trans ((congrArg (fun (h : M) => (op x3 h)) (e354 (d2 (d2 x0 x1) x2) x3).symm) : (op x3 (d2 x3 (d2 (d2 x0 x1) x2))) = (op x3 (op (d2 (d2 x0 x1) x2) x3)))).trans ((congrArg (fun (h : M) => (op x3 (op h x3))) (e354 x2 (d2 x0 x1)).symm) : (op x3 (op (d2 (d2 x0 x1) x2) x3)) = (op x3 (op (op x2 (d2 x0 x1)) x3)))).trans ((congrArg (fun (h : M) => (op x3 (op (op x2 h) x3))) (e354 x1 x0).symm) : (op x3 (op (op x2 (d2 x0 x1)) x3)) = (op x3 (op (op x2 (op x1 x0)) x3)))).trans ((e9 x3 x2 x1 x0) : (op x3 (op (op x2 (op x1 x0)) x3)) = (d1 x3 x2 x1 x0))).trans ((e370 x3 x2 x1 x0) : (d1 x3 x2 x1 x0) = (d4 x3 x0)))
  have e437 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e162 (d2 x0 x1) x0).symm : x0 = (d4 (d2 (d2 x0 x1) x0) (d2 x0 x1))).trans ((e432 x0 x1 x0 (d2 x0 x1)) : (d4 (d2 (d2 x0 x1) x0) (d2 x0 x1)) = (d4 (d2 x0 x1) x0))).trans ((e358 (d2 x0 x1) x0) : (d4 (d2 x0 x1) x0) = (d4 x0 (d2 x0 x1)))).trans ((e357 x0 x1) : (d4 x0 (d2 x0 x1)) = x1))
  intro ua ub
  exact (e437 ua ua).symm.trans (e437 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 (op x3 x1)) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
