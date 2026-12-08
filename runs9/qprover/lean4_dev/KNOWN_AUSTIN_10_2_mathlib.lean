import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x2 x2)) x1) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x2 x2)) x1) x1)) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x2 x2)) x0) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 (op x2 x2)) x0) x0)) = x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e12 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e22 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x3) (op x2 x2)) x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op h (op x2 x2)) x0) x0), (e6 x0 h x2)⟩) (op (op (op (op x0 x3) (op x2 x2)) x0) x0) x3 (e6 x0 (op x0 x3) x2)
  obtain ⟨d2, e23⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 (op x0 x0)) x1) x1) := ⟨fun x0 x1 => (op (op (op x0 (op x0 x0)) x1) x1), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e23 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op (op x1 (op x1 x1)) x0) x0))).trans ((e6 x0 x1 x1) : (op x0 (op (op (op x1 (op x1 x1)) x0) x0)) = x1))
  have e26 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e23 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0) x0)).trans ((e22 x0 (op x0 x1) x1) : (op (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0) x0) = x1))
  have e28 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x3 x0)) (op x2 x2)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(op (op h (op x2 x2)) x0), (e6 x0 h x2)⟩) (op (op (op x0 (op x3 x0)) (op x2 x2)) x0) x3 (e6 x0 (op x0 (op x3 x0)) x2)
  obtain ⟨d3, e29⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op x0 x0)) x1) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e13 x0).symm) : (op (d1 x0) x1) = (op (op x0 (op x0 x0)) x1)).trans ((e29 x0 x1).symm : (op (op x0 (op x0 x0)) x1) = (d3 x0 x1)))
  have e31 : ∀ (x0 x1 : M), (op x0 (op (d3 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e29 x1 x0)) : (op x0 (op (d3 x1 x0) x0)) = (op x0 (op (op (op x1 (op x1 x1)) x0) x0))).trans ((e6 x0 x1 x1) : (op x0 (op (op (op x1 (op x1 x1)) x0) x0)) = x1))
  have e32 : ∀ (x0 x1 : M), (d3 (op x0 (op x1 x0)) x0) = x1 := fun x0 x1 => (((e29 (op x0 (op x1 x0)) x0) : (d3 (op x0 (op x1 x0)) x0) = (op (op (op x0 (op x1 x0)) (op (op x0 (op x1 x0)) (op x0 (op x1 x0)))) x0)).trans ((e28 x0 (op x0 (op x1 x0)) x1) : (op (op (op x0 (op x1 x0)) (op (op x0 (op x1 x0)) (op x0 (op x1 x0)))) x0) = x1))
  have e34 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x3 x0) x0)) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op h x0) x0))) (fun (h : M) => ⟨(op h (op x2 x2)), (e6 x0 h x2)⟩) (op (op x0 (op (op x3 x0) x0)) (op x2 x2)) x3 (e6 x0 (op x0 (op (op x3 x0) x0)) x2)
  obtain ⟨d4, e35⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e36 : ∀ (x0 : M), (d1 x0) = (d4 x0) := fun x0 => (((e13 x0).symm : (d1 x0) = (op x0 (op x0 x0))).trans ((e35 x0).symm : (op x0 (op x0 x0)) = (d4 x0)))
  have e38 : ∀ (x0 x1 : M), (d4 (op x0 (op (op x1 x0) x0))) = x1 := fun x0 x1 => (((e35 (op x0 (op (op x1 x0) x0))) : (d4 (op x0 (op (op x1 x0) x0))) = (op (op x0 (op (op x1 x0) x0)) (op (op x0 (op (op x1 x0) x0)) (op x0 (op (op x1 x0) x0))))).trans ((e34 x0 (op x0 (op (op x1 x0) x0)) x1) : (op (op x0 (op (op x1 x0) x0)) (op (op x0 (op (op x1 x0) x0)) (op x0 (op (op x1 x0) x0)))) = x1))
  have e47 : ∀ (x0 : M), (d2 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e13 x0).symm) : (d2 (d1 x0) x0) = (d2 (op x0 (op x0 x0)) x0)).trans ((e26 x0 (op x0 x0)) : (d2 (op x0 (op x0 x0)) x0) = (op x0 x0)))
  have e50 : ∀ (x0 x2 : M), (op (d3 (op x0 x2) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d3 h x0) x0), (e31 x0 h)⟩) (op (d3 (op x0 x2) x0) x0) x2 (e31 x0 (op x0 x2))
  have e51 : ∀ (x0 x1 : M), (op (d3 (op x0 x1) x0) x0) = x1 := fun x0 x1 => ((e50 x0 x1) : (op (d3 (op x0 x1) x0) x0) = x1)
  have e54 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e26 x1 (op (d3 x0 x1) x1)).symm : (op (d3 x0 x1) x1) = (d2 (op x1 (op (d3 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e31 x1 x0)) : (d2 (op x1 (op (d3 x0 x1) x1)) x1) = (d2 x0 x1)))
  have e56 : ∀ (x0 : M), (d3 (d4 x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d3 h x0)) (e36 x0).symm) : (d3 (d4 x0) x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e13 x0).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (op x0 x0)) x0))).trans ((e32 x0 x0) : (d3 (op x0 (op x0 x0)) x0) = x0))
  have e63 : ∀ (x0 x1 : M), (op (d4 x0) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e36 x0).symm) : (op (d4 x0) x1) = (op (d1 x0) x1)).trans ((e30 x0 x1) : (op (d1 x0) x1) = (d3 x0 x1)))
  have e76 : ∀ (x0 x2 : M), (op x0 (op (op (d4 x2) x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 h)) (fun (h : M) => ⟨(op x0 (op (op h x0) x0)), (e38 x0 h)⟩) (op x0 (op (op (d4 x2) x0) x0)) x2 (e38 x0 (d4 x2))
  obtain ⟨d5, e77⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op x0 (op (op x0 x0) x0)) := ⟨fun x0 => (op x0 (op (op x0 x0) x0)), fun x0 => rfl⟩
  have e79 : ∀ (x0 : M), (d4 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e77 x0)) : (d4 (d5 x0)) = (d4 (op x0 (op (op x0 x0) x0)))).trans ((e38 x0 x0) : (d4 (op x0 (op (op x0 x0) x0))) = x0))
  have e80 : ∀ (x0 : M), (d5 (d4 x0)) = x0 := fun x0 => (((e77 (d4 x0)) : (d5 (d4 x0)) = (op (d4 x0) (op (op (d4 x0) (d4 x0)) (d4 x0)))).trans ((e76 (d4 x0) x0) : (op (d4 x0) (op (op (d4 x0) (d4 x0)) (d4 x0))) = x0))
  have e85 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d4 x0) := fun x0 x1 => (((e38 x0 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d4 (op x0 (op (op (op x0 (op x1 x1)) x0) x0)))).trans ((congrArg (fun (h : M) => (d4 h)) (e6 x0 x0 x1)) : (d4 (op x0 (op (op (op x0 (op x1 x1)) x0) x0))) = (d4 x0)))
  have e92 : ∀ (x0 x1 : M), (d3 (d5 x0) x1) = (op x0 x1) := fun x0 x1 => (((e63 (d5 x0) x1).symm : (d3 (d5 x0) x1) = (op (d4 (d5 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e79 x0)) : (op (d4 (d5 x0)) x1) = (op x0 x1)))
  have e119 : ∀ (x0 : M), (d3 x0 (d5 x0)) = (d5 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h (d5 x0))) (e79 x0).symm) : (d3 x0 (d5 x0)) = (d3 (d4 (d5 x0)) (d5 x0))).trans ((e56 (d5 x0)) : (d3 (d4 (d5 x0)) (d5 x0)) = (d5 x0)))
  have e122 : ∀ (x0 : M), (d2 (d4 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e36 x0).symm) : (d2 (d4 x0) x0) = (d2 (d1 x0) x0)).trans ((e47 x0) : (d2 (d1 x0) x0) = (op x0 x0)))
  have e136 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e122 x0).symm : (op x0 x0) = (d2 (d4 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e85 x0 x1).symm) : (d2 (d4 x0) x0) = (d2 (op x0 (op x1 x1)) x0))).trans ((e26 x0 (op x1 x1)) : (d2 (op x0 (op x1 x1)) x0) = (op x1 x1)))
  have e139 : ∀ (x0 x1 : M), (d3 x0 (op x1 x1)) = (d4 (d4 x0)) := fun x0 x1 => (((e63 x0 (op x1 x1)).symm : (d3 x0 (op x1 x1)) = (op (d4 x0) (op x1 x1))).trans ((e85 (d4 x0) x1) : (op (d4 x0) (op x1 x1)) = (d4 (d4 x0))))
  have e148 : ∀ (x0 x1 : M), (op x0 x0) = (d3 x1 (d4 x1)) := fun x0 x1 => (((e136 (d4 x1) x0).symm : (op x0 x0) = (op (d4 x1) (d4 x1))).trans ((e63 x1 (d4 x1)) : (op (d4 x1) (d4 x1)) = (d3 x1 (d4 x1))))
  have e152 : ∀ (x0 x1 : M), (op x0 x0) = (d4 (op x1 x1)) := fun x0 x1 => (((e136 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e85 (op x1 x1) x1) : (op (op x1 x1) (op x1 x1)) = (d4 (op x1 x1))))
  have e161 : ∀ (x0 x1 : M), (d3 x0 (d4 x0)) = (d3 x1 (d4 x1)) := fun x0 x1 => (((e63 x0 (d4 x0)).symm : (d3 x0 (d4 x0)) = (op (d4 x0) (d4 x0))).trans ((e148 (d4 x0) x1) : (op (d4 x0) (d4 x0)) = (d3 x1 (d4 x1))))
  have e171 : ∀ (x0 x1 : M), (op x0 x0) = (d5 (op x1 x1)) := fun x0 x1 => (((e80 (op x0 x0)).symm : (op x0 x0) = (d5 (d4 (op x0 x0)))).trans ((congrArg (fun (h : M) => (d5 h)) (e152 x1 x0).symm) : (d5 (d4 (op x0 x0))) = (d5 (op x1 x1))))
  have e195 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e92 (op x0 x0) x1).symm) : (op (op (op x0 x0) x1) x1) = (op (d3 (d5 (op x0 x0)) x1) x1)).trans ((congrArg (fun (h : M) => (op (d3 h x1) x1)) (e171 x1 x0).symm) : (op (d3 (d5 (op x0 x0)) x1) x1) = (op (d3 (op x1 x1) x1) x1))).trans ((e51 x1 x1) : (op (d3 (op x1 x1) x1) x1) = x1))
  have e316 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d4 (d4 x1)) := fun x0 x1 => ((((e38 x1 (op (op x0 x0) x1)).symm : (op (op x0 x0) x1) = (d4 (op x1 (op (op (op (op x0 x0) x1) x1) x1)))).trans ((congrArg (fun (h : M) => (d4 (op x1 (op h x1)))) (e195 x0 x1)) : (d4 (op x1 (op (op (op (op x0 x0) x1) x1) x1))) = (d4 (op x1 (op x1 x1))))).trans ((congrArg (fun (h : M) => (d4 h)) (e85 x1 x1)) : (d4 (op x1 (op x1 x1))) = (d4 (d4 x1))))
  have e405 : ∀ (x0 : M), (d4 (d4 (d4 (d4 (d4 x0))))) = x0 := fun x0 => (((((e139 (d4 (d4 (d4 x0))) x0).symm : (d4 (d4 (d4 (d4 (d4 x0))))) = (d3 (d4 (d4 (d4 x0))) (op x0 x0))).trans ((congrArg (fun (h : M) => (d3 (d4 (d4 h)) (op x0 x0))) (e85 x0 x0).symm) : (d3 (d4 (d4 (d4 x0))) (op x0 x0)) = (d3 (d4 (d4 (op x0 (op x0 x0)))) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h (op x0 x0))) (e316 x0 (op x0 (op x0 x0))).symm) : (d3 (d4 (d4 (op x0 (op x0 x0)))) (op x0 x0)) = (d3 (op (op x0 x0) (op x0 (op x0 x0))) (op x0 x0)))).trans ((e32 (op x0 x0) x0) : (d3 (op (op x0 x0) (op x0 (op x0 x0))) (op x0 x0)) = x0))
  have e408 : ∀ (x0 : M), (d4 (op x0 (d4 (d4 x0)))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 (op x0 h))) (e316 x0 x0).symm) : (d4 (op x0 (d4 (d4 x0)))) = (d4 (op x0 (op (op x0 x0) x0)))).trans ((e38 x0 x0) : (d4 (op x0 (op (op x0 x0) x0))) = x0))
  have e418 : ∀ (x0 : M), (d4 (d4 (d4 (d4 x0)))) = (d5 x0) := fun x0 => (((congrArg (fun (h : M) => (d4 (d4 (d4 (d4 h))))) (e79 x0).symm) : (d4 (d4 (d4 (d4 x0)))) = (d4 (d4 (d4 (d4 (d4 (d5 x0))))))).trans ((e405 (d5 x0)) : (d4 (d4 (d4 (d4 (d4 (d5 x0)))))) = (d5 x0)))
  have e434 : ∀ (x1 : M), (op (d4 x1) (d4 (d4 (d4 x1)))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d4 h)) (fun (h : M) => ⟨(op h (d4 (d4 h))), (e408 h)⟩) (op (d4 x1) (d4 (d4 (d4 x1)))) x1 (e408 (d4 x1))
  have e435 : ∀ (x0 : M), (d3 x0 (d4 (d4 (d4 x0)))) = x0 := fun x0 => (((e63 x0 (d4 (d4 (d4 x0)))).symm : (d3 x0 (d4 (d4 (d4 x0)))) = (op (d4 x0) (d4 (d4 (d4 x0))))).trans ((e434 x0) : (op (d4 x0) (d4 (d4 (d4 x0)))) = x0))
  have e440 : ∀ (x0 : M), (op x0 (d4 (d4 x0))) = (d5 x0) := fun x0 => (((e80 (op x0 (d4 (d4 x0)))).symm : (op x0 (d4 (d4 x0))) = (d5 (d4 (op x0 (d4 (d4 x0)))))).trans ((congrArg (fun (h : M) => (d5 h)) (e408 x0)) : (d5 (d4 (op x0 (d4 (d4 x0))))) = (d5 x0)))
  have e486 : ∀ (x0 : M), (d3 (d4 x0) (d5 x0)) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 (d4 x0) h)) (e418 x0).symm) : (d3 (d4 x0) (d5 x0)) = (d3 (d4 x0) (d4 (d4 (d4 (d4 x0)))))).trans ((e435 (d4 x0)) : (d3 (d4 x0) (d4 (d4 (d4 (d4 x0))))) = (d4 x0)))
  have e517 : ∀ (x0 : M), (d2 (d4 x0) (d5 x0)) = (d5 x0) := fun x0 => (((((e54 (d4 x0) (d5 x0)).symm : (d2 (d4 x0) (d5 x0)) = (op (d3 (d4 x0) (d5 x0)) (d5 x0))).trans ((congrArg (fun (h : M) => (op h (d5 x0))) (e486 x0)) : (op (d3 (d4 x0) (d5 x0)) (d5 x0)) = (op (d4 x0) (d5 x0)))).trans ((e63 x0 (d5 x0)) : (op (d4 x0) (d5 x0)) = (d3 x0 (d5 x0)))).trans ((e119 x0) : (d3 x0 (d5 x0)) = (d5 x0)))
  have e534 : ∀ (x0 : M), (d2 (d4 (d4 x0)) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d2 (d4 (d4 x0)) h)) (e80 x0).symm) : (d2 (d4 (d4 x0)) x0) = (d2 (d4 (d4 x0)) (d5 (d4 x0)))).trans ((e517 (d4 x0)) : (d2 (d4 (d4 x0)) (d5 (d4 x0))) = (d5 (d4 x0)))).trans ((e80 x0) : (d5 (d4 x0)) = x0))
  have e538 : ∀ (x0 : M), (op x0 x0) = (d4 (d4 x0)) := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e534 x0).symm) : (op x0 x0) = (op x0 (d2 (d4 (d4 x0)) x0))).trans ((e25 x0 (d4 (d4 x0))) : (op x0 (d2 (d4 (d4 x0)) x0)) = (d4 (d4 x0))))
  have e542 : ∀ (x0 : M), (d4 (d4 x0)) = x0 := fun x0 => ((((((e538 x0).symm : (d4 (d4 x0)) = (op x0 x0)).trans ((e92 x0 x0).symm : (op x0 x0) = (d3 (d5 x0) x0))).trans ((congrArg (fun (h : M) => (d3 h x0)) (e440 x0).symm) : (d3 (d5 x0) x0) = (d3 (op x0 (d4 (d4 x0))) x0))).trans ((congrArg (fun (h : M) => (d3 (op x0 h) x0)) (e538 x0).symm) : (d3 (op x0 (d4 (d4 x0))) x0) = (d3 (op x0 (op x0 x0)) x0))).trans ((e32 x0 x0) : (d3 (op x0 (op x0 x0)) x0) = x0))
  have e555 : ∀ (x0 x1 : M), (d3 x0 (d4 x0)) = x1 := fun x0 x1 => ((((e161 (d4 x1) x0).symm : (d3 x0 (d4 x0)) = (d3 (d4 x1) (d4 (d4 x1)))).trans ((congrArg (fun (h : M) => (d3 (d4 x1) h)) (e542 x1)) : (d3 (d4 x1) (d4 (d4 x1))) = (d3 (d4 x1) x1))).trans ((e56 x1) : (d3 (d4 x1) x1) = x1))
  intro ua ub
  exact (e555 ua ua).symm.trans (e555 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x2 x2)) x1) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
