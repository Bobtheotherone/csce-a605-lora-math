import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x1) x2)) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x1) x2)) (op x1 (op x1 x0))) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op x3 x0) x0) x2)) (op x0 (op x0 (op x3 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h x0) x2)) (op x0 (op x0 h))), (e2 x0 h x2)⟩) (op (op x0 (op (op (op x3 x0) x0) x2)) (op x0 (op x0 (op x3 x0)))) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 x1) x0)) (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x1) x0)) (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op x0 (op (op x1 x0) x1)) (op x0 (op x0 x1))) = (d1 x1 x0) := fun x0 x1 => ((e4 x1 x0).symm : (op (op x0 (op (op x1 x0) x1)) (op x0 (op x0 x1))) = (d1 x1 x0))
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 x1) x0)) (op x1 (op x1 x0))) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 (op (op x0 x1) x0)) (op x1 (op x1 x0))) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) x1) (op x0 x1))) (op x1 (op x1 (op x0 x1))))).trans ((e3 x1 (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) x1) (op x0 x1))) (op x1 (op x1 (op x0 x1)))) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))) = (d1 x1 x0) := fun x0 x1 x2 => (((e7 (op (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))) x0).symm : (op (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))) = (d1 (op (op (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e2 x0 x1 x2)) : (d1 (op (op (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))) x0) x0) = (d1 x1 x0)))
  have e19 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x1 (op x1 x0))) = (op x1 (op (op x0 x1) x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 (op x1 x0)))) (e5 x1 x0).symm) : (d1 (d1 x0 x1) (op x1 (op x1 x0))) = (d1 (op (op x1 (op (op x0 x1) x0)) (op x1 (op x1 x0))) (op x1 (op x1 x0)))).trans ((e7 (op x1 (op (op x0 x1) x0)) (op x1 (op x1 x0))) : (d1 (op (op x1 (op (op x0 x1) x0)) (op x1 (op x1 x0))) (op x1 (op x1 x0))) = (op x1 (op (op x0 x1) x0))))
  have e26 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (d1 (d1 x1 x0) (op x0 (op x0 x1))) := fun x0 x1 x2 => (((e7 (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))).symm : (op x0 (op (op x1 x0) x2)) = (d1 (op (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))) (op x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h (op x0 (op x0 x1)))) (e15 x0 x1 x2)) : (d1 (op (op x0 (op (op x1 x0) x2)) (op x0 (op x0 x1))) (op x0 (op x0 x1))) = (d1 (d1 x1 x0) (op x0 (op x0 x1)))))
  have e30 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x1)) = (op x0 (op (op x1 x0) x2)) := fun x0 x1 x2 => (((e19 x1 x0).symm : (op x0 (op (op x1 x0) x1)) = (d1 (d1 x1 x0) (op x0 (op x0 x1)))).trans ((e26 x0 x1 x2).symm : (d1 (d1 x1 x0) (op x0 (op x0 x1))) = (op x0 (op (op x1 x0) x2))))
  have e31 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (op x0 (op x1 (d1 x1 x0))) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op h x2))) (e6 x1 x0).symm) : (op x0 (op x1 x2)) = (op x0 (op (op (d1 x1 x0) x0) x2))).trans ((e30 x0 (d1 x1 x0) x2).symm : (op x0 (op (op (d1 x1 x0) x0) x2)) = (op x0 (op (op (d1 x1 x0) x0) (d1 x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op h (d1 x1 x0)))) (e6 x1 x0)) : (op x0 (op (op (d1 x1 x0) x0) (d1 x1 x0))) = (op x0 (op x1 (d1 x1 x0)))))
  have e46 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (d1 x1 x0))) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e31 x0 x1 x2).symm) : (d1 (op x0 (op x1 (d1 x1 x0))) (op x1 x2)) = (d1 (op x0 (op x1 x2)) (op x1 x2))).trans ((e7 x0 (op x1 x2)) : (d1 (op x0 (op x1 x2)) (op x1 x2)) = x0))
  have e68 : ∀ (x1 x2 x3 : M), (op (d1 x3 (op x1 x2)) (op x1 (d1 x1 (d1 x3 (op x1 x2))))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x1 x2))) (fun (h : M) => ⟨(op h (op x1 (d1 x1 h))), (e46 h x1 x2)⟩) (op (d1 x3 (op x1 x2)) (op x1 (d1 x1 (d1 x3 (op x1 x2))))) x3 (e46 (d1 x3 (op x1 x2)) x1 x2)
  obtain ⟨d2, e69⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op x1 (d1 x1 x0))) := ⟨fun x0 x1 => (op x0 (op x1 (d1 x1 x0))), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 : M), (op x0 (op x1 (d1 x1 x0))) = (d2 x0 x1) := fun x0 x1 => ((e69 x0 x1).symm : (op x0 (op x1 (d1 x1 x0))) = (d2 x0 x1))
  have e71 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e69 x0 x1)) : (d1 (d2 x0 x1) (op x1 x2)) = (d1 (op x0 (op x1 (d1 x1 x0))) (op x1 x2))).trans ((e46 x0 x1 x2) : (d1 (op x0 (op x1 (d1 x1 x0))) (op x1 x2)) = x0))
  have e72 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((e69 (d1 x0 (op x1 x2)) x1) : (d2 (d1 x0 (op x1 x2)) x1) = (op (d1 x0 (op x1 x2)) (op x1 (d1 x1 (d1 x0 (op x1 x2)))))).trans ((e68 x1 x2 x0) : (op (d1 x0 (op x1 x2)) (op x1 (d1 x1 (d1 x0 (op x1 x2))))) = x0))
  have e83 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e71 x0 x1 x2).symm) : (op x0 (op x1 x2)) = (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2))).trans ((e6 (d2 x0 x1) (op x1 x2)) : (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2)) = (d2 x0 x1)))
  have e91 : ∀ (x0 x1 : M), (d2 (op x0 (op (op x1 x0) x1)) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e19 x1 x0).symm) : (d2 (op x0 (op (op x1 x0) x1)) x0) = (d2 (d1 (d1 x1 x0) (op x0 (op x0 x1))) x0)).trans ((e72 (d1 x1 x0) x0 (op x0 x1)) : (d2 (d1 (d1 x1 x0) (op x0 (op x0 x1))) x0) = (d1 x1 x0)))
  have e105 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (d2 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 x1) h)) (e70 x1 x2).symm) : (d1 (d2 x0 x1) (d2 x1 x2)) = (d1 (d2 x0 x1) (op x1 (op x2 (d1 x2 x1))))).trans ((e71 x0 x1 (op x2 (d1 x2 x1))) : (d1 (d2 x0 x1) (op x1 (op x2 (d1 x2 x1)))) = x0))
  have e106 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d1 x0 h) x1)) (e70 x1 x2).symm) : (d2 (d1 x0 (d2 x1 x2)) x1) = (d2 (d1 x0 (op x1 (op x2 (d1 x2 x1)))) x1)).trans ((e72 x0 x1 (op x2 (d1 x2 x1))) : (d2 (d1 x0 (op x1 (op x2 (d1 x2 x1)))) x1) = x0))
  have e129 : ∀ (x0 x1 : M), (d2 (d2 x0 (op x1 x0)) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e83 x0 (op x1 x0) x1).symm) : (d2 (d2 x0 (op x1 x0)) x0) = (d2 (op x0 (op (op x1 x0) x1)) x0)).trans ((e91 x0 x1) : (d2 (op x0 (op (op x1 x0) x1)) x0) = (d1 x1 x0)))
  have e130 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 (d2 x1 x0) x1) := fun x0 x1 => (((e129 x1 (d1 x0 x1)).symm : (d1 (d1 x0 x1) x1) = (d2 (d2 x1 (op (d1 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d2 (d2 x1 h) x1)) (e6 x0 x1)) : (d2 (d2 x1 (op (d1 x0 x1) x1)) x1) = (d2 (d2 x1 x0) x1)))
  have e134 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d2 x1 (op x2 x1))) (d1 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 (d2 x1 (op x2 x1))) h)) (e129 x1 x2).symm) : (d1 (d2 x0 (d2 x1 (op x2 x1))) (d1 x2 x1)) = (d1 (d2 x0 (d2 x1 (op x2 x1))) (d2 (d2 x1 (op x2 x1)) x1))).trans ((e105 x0 (d2 x1 (op x2 x1)) x1) : (d1 (d2 x0 (d2 x1 (op x2 x1))) (d2 (d2 x1 (op x2 x1)) x1)) = x0))
  obtain ⟨d3, e195⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (d2 x0 (d2 x1 (op x2 x1))) := ⟨fun x0 x1 x2 => (d2 x0 (d2 x1 (op x2 x1))), fun x0 x1 x2 => rfl⟩
  have e196 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 x1 (op x2 x1))) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e195 x0 x1 x2).symm : (d2 x0 (d2 x1 (op x2 x1))) = (d3 x0 x1 x2))
  have e197 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1 x2) (d1 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d1 x2 x1))) (e195 x0 x1 x2)) : (d1 (d3 x0 x1 x2) (d1 x2 x1)) = (d1 (d2 x0 (d2 x1 (op x2 x1))) (d1 x2 x1))).trans ((e134 x0 x1 x2) : (d1 (d2 x0 (d2 x1 (op x2 x1))) (d1 x2 x1)) = x0))
  have e220 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1 (op x2 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d3 x0 x1 (op x2 x1)) h)) (e7 x2 x1).symm) : (d1 (d3 x0 x1 (op x2 x1)) x2) = (d1 (d3 x0 x1 (op x2 x1)) (d1 (op x2 x1) x1))).trans ((e197 x0 x1 (op x2 x1)) : (d1 (d3 x0 x1 (op x2 x1)) (d1 (op x2 x1) x1)) = x0))
  have e263 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 x0 (d3 x1 x2 x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 (d1 x0 h) x1)) (e196 x1 x2 x3).symm) : (d2 (d1 x0 (d3 x1 x2 x3)) x1) = (d2 (d1 x0 (d2 x1 (d2 x2 (op x3 x2)))) x1)).trans ((e106 x0 x1 (d2 x2 (op x3 x2))) : (d2 (d1 x0 (d2 x1 (d2 x2 (op x3 x2)))) x1) = x0))
  have e283 : ∀ (x1 x2 x3 : M), (d3 (d1 x3 x2) x1 (op x2 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(d3 h x1 (op x2 x1)), (e220 h x1 x2)⟩) (d3 (d1 x3 x2) x1 (op x2 x1)) x3 (e220 (d1 x3 x2) x1 x2)
  obtain ⟨d4, e284⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d3 x0 x0 (op x1 x0)) := ⟨fun x0 x1 => (d3 x0 x0 (op x1 x0)), fun x0 x1 => rfl⟩
  have e286 : ∀ (x0 x1 : M), (d1 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e284 x0 x1)) : (d1 (d4 x0 x1) x1) = (d1 (d3 x0 x0 (op x1 x0)) x1)).trans ((e220 x0 x0 x1) : (d1 (d3 x0 x0 (op x1 x0)) x1) = x0))
  have e287 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e284 (d1 x0 x1) x1) : (d4 (d1 x0 x1) x1) = (d3 (d1 x0 x1) (d1 x0 x1) (op x1 (d1 x0 x1)))).trans ((e283 (d1 x0 x1) x1 x0) : (d3 (d1 x0 x1) (d1 x0 x1) (op x1 (d1 x0 x1))) = x0))
  have e309 : ∀ (x0 x1 x2 : M), (d4 x0 (d2 x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((e106 (d4 x0 (d2 x1 x2)) x1 x2).symm : (d4 x0 (d2 x1 x2)) = (d2 (d1 (d4 x0 (d2 x1 x2)) (d2 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e286 x0 (d2 x1 x2))) : (d2 (d1 (d4 x0 (d2 x1 x2)) (d2 x1 x2)) x1) = (d2 x0 x1)))
  have e319 : ∀ (x0 x1 : M), (d2 (d2 x0 (d4 x1 x0)) x0) = (d1 x1 x0) := fun x0 x1 => (((e130 (d4 x1 x0) x0).symm : (d2 (d2 x0 (d4 x1 x0)) x0) = (d1 (d1 (d4 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e286 x1 x0)) : (d1 (d1 (d4 x1 x0) x0) x0) = (d1 x1 x0)))
  have e333 : ∀ (x0 x1 : M), (d4 (d2 (d2 x0 x1) x0) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x0)) (e130 x1 x0).symm) : (d4 (d2 (d2 x0 x1) x0) x0) = (d4 (d1 (d1 x1 x0) x0) x0)).trans ((e287 (d1 x1 x0) x0) : (d4 (d1 (d1 x1 x0) x0) x0) = (d1 x1 x0)))
  have e364 : ∀ (x1 x2 x3 x4 : M), (d1 (d2 x4 x1) (d3 x1 x2 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d1 h (d3 x1 x2 x3)), (e263 h x1 x2 x3)⟩) (d1 (d2 x4 x1) (d3 x1 x2 x3)) x4 (e263 (d2 x4 x1) x1 x2 x3)
  obtain ⟨d5, e365⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x0 (d3 x1 x0 x0)) := ⟨fun x0 x1 => (d1 x0 (d3 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e368 : ∀ (x0 x1 : M), (d5 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e365 (d2 x0 x1) x1) : (d5 (d2 x0 x1) x1) = (d1 (d2 x0 x1) (d3 x1 (d2 x0 x1) (d2 x0 x1)))).trans ((e364 x1 (d2 x0 x1) (d2 x0 x1) x0) : (d1 (d2 x0 x1) (d3 x1 (d2 x0 x1) (d2 x0 x1))) = x0))
  have e452 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = (d5 (d1 x1 x0) x0) := fun x0 x1 => (((e368 (d2 x0 (d4 x1 x0)) x0).symm : (d2 x0 (d4 x1 x0)) = (d5 (d2 (d2 x0 (d4 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e319 x0 x1)) : (d5 (d2 (d2 x0 (d4 x1 x0)) x0) x0) = (d5 (d1 x1 x0) x0)))
  have e467 : ∀ (x0 x1 x2 : M), (d4 x0 (d5 (d1 x1 x2) x2)) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 x0 h)) (e452 x2 x1).symm) : (d4 x0 (d5 (d1 x1 x2) x2)) = (d4 x0 (d2 x2 (d4 x1 x2)))).trans ((e309 x0 x2 (d4 x1 x2)) : (d4 x0 (d2 x2 (d4 x1 x2))) = (d2 x0 x2)))
  have e475 : ∀ (x0 x1 x2 : M), (d4 x0 (d5 x1 x2)) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 x0 (d5 h x2))) (e286 x1 x2).symm) : (d4 x0 (d5 x1 x2)) = (d4 x0 (d5 (d1 (d4 x1 x2) x2) x2))).trans ((e467 x0 (d4 x1 x2) x2) : (d4 x0 (d5 (d1 (d4 x1 x2) x2) x2)) = (d2 x0 x2)))
  have e488 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d4 x0 x2) := fun x0 x1 x2 => (((e475 x0 (d2 x2 x1) x1).symm : (d2 x0 x1) = (d4 x0 (d5 (d2 x2 x1) x1))).trans ((congrArg (fun (h : M) => (d4 x0 h)) (e368 x2 x1)) : (d4 x0 (d5 (d2 x2 x1) x1)) = (d4 x0 x2)))
  have e492 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e488 x0 x1 x2)) : (d1 (d2 x0 x1) x2) = (d1 (d4 x0 x2) x2)).trans ((e286 x0 x2) : (d1 (d4 x0 x2) x2) = x0))
  have e494 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((e309 x0 x1 x0).symm : (d2 x0 x1) = (d4 x0 (d2 x1 x0))).trans ((e488 x0 x2 (d2 x1 x0)).symm : (d4 x0 (d2 x1 x0)) = (d2 x0 x2)))
  have e517 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e333 x1 x0).symm : (d1 x0 x1) = (d4 (d2 (d2 x1 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d4 (d2 h x1) x1)) (e494 x1 x2 x0).symm) : (d4 (d2 (d2 x1 x0) x1) x1) = (d4 (d2 (d2 x1 x2) x1) x1))).trans ((e333 x1 x2) : (d4 (d2 (d2 x1 x2) x1) x1) = (d1 x2 x1)))
  have e539 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = x2 := fun x0 x1 x2 => (((e517 (d2 x2 x0) x1 x0).symm : (d1 x0 x1) = (d1 (d2 x2 x0) x1)).trans ((e492 x2 x0 x1) : (d1 (d2 x2 x0) x1) = x2))
  intro ua ub
  exact (e539 ua ua ua).symm.trans (e539 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 x1) x2)) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
