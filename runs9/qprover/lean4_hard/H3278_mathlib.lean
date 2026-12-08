import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x0))) (op (op (op x0 x1) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x0))) (op (op (op x0 x1) x1) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x2))) (op (op (op x2 x0) x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x2))) (op (op (op x2 x0) x0) x2)) x0) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x1) x0) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op (op x0 x1) x1) x0) = (d1 x0 x1))
  have e17 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x2))) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 (op x1 x2))) h) x0)) (e9 x2 x0).symm) : (op (op (op x0 (op x0 (op x1 x2))) (d1 x2 x0)) x0) = (op (op (op x0 (op x0 (op x1 x2))) (op (op (op x2 x0) x0) x2)) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op x0 (op x1 x2))) (op (op (op x2 x0) x0) x2)) x0) = x2))
  have e18 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 (op x1 (op x3 x0)))) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 (op x1 h))) (d1 h x0)), (e17 x0 x1 h)⟩) (op (op x0 (op x0 (op x1 (op x3 x0)))) (d1 (op x3 x0) x0)) x3 (e17 x0 x1 (op x3 x0))
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 (op x0 x0))) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x1 (op x0 x0))) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (op x1 (op x0 x0))) (d1 x0 x1)) x1)).trans ((e17 x1 x0 x0) : (op (op (op x1 (op x1 (op x0 x0))) (d1 x0 x1)) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x1 (op (op x0 x1) (op x0 x1)))) (d1 (op x0 x1) x1))).trans ((e18 x1 (op x0 x1) x0) : (op (op x1 (op x1 (op (op x0 x1) (op x0 x1)))) (d1 (op x0 x1) x1)) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x1 (op x2 x0)))) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e18 x0 x1 x2) : (op (op x0 (op x0 (op x1 (op x2 x0)))) (d1 (op x2 x0) x0)) = x2)
  have e30 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) (d1 x2 x0)) x0)) (e17 x2 x0 x1).symm) : (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = (op (op (op x0 (op x0 (op (op (op x2 (op x2 (op x0 x1))) (d1 x1 x2)) x2))) (d1 x2 x0)) x0)).trans ((e17 x0 (op (op x2 (op x2 (op x0 x1))) (d1 x1 x2)) x2) : (op (op (op x0 (op x0 (op (op (op x2 (op x2 (op x0 x1))) (d1 x1 x2)) x2))) (d1 x2 x0)) x0) = x2))
  have e32 : ∀ (x0 x1 : M), (op (op x0 x1) (d2 x0 x1)) = (d1 (d2 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (d2 x0 x1))) (e21 x0 x1).symm) : (op (op x0 x1) (d2 x0 x1)) = (op (op (op (d2 x0 x1) x1) x1) (d2 x0 x1))).trans ((e9 (d2 x0 x1) x1) : (op (op (op (d2 x0 x1) x1) x1) (d2 x0 x1)) = (d1 (d2 x0 x1) x1)))
  have e35 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 (d1 x0 x1) x0) := fun x0 x1 => (((e22 (op (op x0 x1) x1) x0).symm : (op (op x0 x1) x1) = (d2 (op (op (op x0 x1) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1)) : (d2 (op (op (op x0 x1) x1) x0) x0) = (d2 (d1 x0 x1) x0)))
  have e50 : ∀ (x0 x1 : M), (d2 (d2 (d1 x0 x1) x0) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e35 x0 x1).symm) : (d2 (d2 (d1 x0 x1) x0) x1) = (d2 (op (op x0 x1) x1) x1)).trans ((e22 (op x0 x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op x0 x1)))
  have e58 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 h)) (d1 (op x2 x0) x0))) (e17 (op x2 x0) x0 x1).symm) : (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = (op (op x0 (op x0 (op (op (op (op x2 x0) (op (op x2 x0) (op x0 x1))) (d1 x1 (op x2 x0))) (op x2 x0)))) (d1 (op x2 x0) x0))).trans ((e23 x0 (op (op (op x2 x0) (op (op x2 x0) (op x0 x1))) (d1 x1 (op x2 x0))) x2) : (op (op x0 (op x0 (op (op (op (op x2 x0) (op (op x2 x0) (op x0 x1))) (d1 x1 (op x2 x0))) (op x2 x0)))) (d1 (op x2 x0) x0)) = x2))
  have e68 : ∀ (x0 x1 x3 : M), (d1 (op (op (op x0 (op x0 x1)) x3) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (fun (h : M) => ⟨(d1 h x0), (e30 x0 x1 h)⟩) (d1 (op (op (op x0 (op x0 x1)) x3) x0) x0) x3 (e30 x0 x1 (op (op (op x0 (op x0 x1)) x3) x0))
  have e69 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e68 x0 x1 x2) : (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0) = x2)
  have e81 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 x1)) (d1 x3 x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) h) x0), (e69 x0 x1 h)⟩) (op (op (op x0 (op x0 x1)) (d1 x3 x0)) x0) x3 (e69 x0 x1 (d1 x3 x0))
  obtain ⟨d3, e82⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 (op x1 x0)) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) x0) x1), fun x0 x1 => rfl⟩
  have e83 : ∀ (x0 x1 : M), (op (op (op x0 (op x0 x1)) x1) x0) = (d3 x1 x0) := fun x0 x1 => ((e82 x1 x0).symm : (op (op (op x0 (op x0 x1)) x1) x0) = (d3 x1 x0))
  have e84 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e82 x0 x1)) : (d1 (d3 x0 x1) x1) = (d1 (op (op (op x1 (op x1 x0)) x0) x1) x1)).trans ((e69 x1 x0 x0) : (d1 (op (op (op x1 (op x1 x0)) x0) x1) x1) = x0))
  have e85 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e82 (d1 x0 x1) x1) : (d3 (d1 x0 x1) x1) = (op (op (op x1 (op x1 (d1 x0 x1))) (d1 x0 x1)) x1)).trans ((e81 x1 (d1 x0 x1) x0) : (op (op (op x1 (op x1 (d1 x0 x1))) (d1 x0 x1)) x1) = x0))
  have e86 : ∀ (x0 x1 : M), (d1 (d1 x0 (op x0 x1)) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e9 x0 (op x0 x1)).symm) : (d1 (d1 x0 (op x0 x1)) x0) = (d1 (op (op (op x0 (op x0 x1)) (op x0 x1)) x0) x0)).trans ((e69 x0 x1 (op x0 x1)) : (d1 (op (op (op x0 (op x0 x1)) (op x0 x1)) x0) x0) = (op x0 x1)))
  have e102 : ∀ (x0 x1 : M), (d2 x0 (d3 x0 x1)) = (op (op (d3 x0 x1) x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d3 x0 x1))) (e84 x0 x1).symm) : (d2 x0 (d3 x0 x1)) = (d2 (d1 (d3 x0 x1) x1) (d3 x0 x1))).trans ((e35 (d3 x0 x1) x1).symm : (d2 (d1 (d3 x0 x1) x1) (d3 x0 x1)) = (op (op (d3 x0 x1) x1) x1)))
  have e103 : ∀ (x0 x1 : M), (d2 (d2 x0 (d3 x0 x1)) x1) = (op (d3 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d2 h (d3 x0 x1)) x1)) (e84 x0 x1).symm) : (d2 (d2 x0 (d3 x0 x1)) x1) = (d2 (d2 (d1 (d3 x0 x1) x1) (d3 x0 x1)) x1)).trans ((e50 (d3 x0 x1) x1) : (d2 (d2 (d1 (d3 x0 x1) x1) (d3 x0 x1)) x1) = (op (d3 x0 x1) x1)))
  have e111 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x1) = (d2 (d3 x1 x0) x0) := fun x0 x1 => (((e22 (op (op x0 (op x0 x1)) x1) x0).symm : (op (op x0 (op x0 x1)) x1) = (d2 (op (op (op x0 (op x0 x1)) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e83 x0 x1)) : (d2 (op (op (op x0 (op x0 x1)) x1) x0) x0) = (d2 (d3 x1 x0) x0)))
  have e132 : ∀ (x0 x1 : M), (d1 x0 (op x0 x1)) = (d3 (op x0 x1) x0) := fun x0 x1 => (((e85 (d1 x0 (op x0 x1)) x0).symm : (d1 x0 (op x0 x1)) = (d3 (d1 (d1 x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e86 x0 x1)) : (d3 (d1 (d1 x0 (op x0 x1)) x0) x0) = (d3 (op x0 x1) x0)))
  have e173 : ∀ (x0 x1 : M), (op x0 (d2 (d2 x0 x1) x1)) = (d1 (d2 (d2 x0 x1) x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 (d2 x0 x1) x1))) (e21 x0 x1).symm) : (op x0 (d2 (d2 x0 x1) x1)) = (op (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x1))).trans ((e32 (d2 x0 x1) x1) : (op (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x1)) = (d1 (d2 (d2 x0 x1) x1) x1)))
  have e208 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) x2) = (d3 x2 (op x0 (op x0 x1))) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 (op x0 (op x0 x1)) h)) (e58 x0 x1 x2).symm) : (d1 (op x0 (op x0 x1)) x2) = (d1 (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)))).trans ((e132 (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) : (d1 (op x0 (op x0 x1)) (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0))) = (d3 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (op x0 (op x0 x1))))).trans ((congrArg (fun (h : M) => (d3 h (op x0 (op x0 x1)))) (e58 x0 x1 x2)) : (d3 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (op x0 (op x0 x1))) = (d3 x2 (op x0 (op x0 x1)))))
  have e265 : ∀ (x0 x1 : M), (d2 (d2 (d3 x0 x1) x1) x0) = (op x1 (op x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e111 x1 x0).symm) : (d2 (d2 (d3 x0 x1) x1) x0) = (d2 (op (op x1 (op x1 x0)) x0) x0)).trans ((e22 (op x1 (op x1 x0)) x0) : (d2 (op (op x1 (op x1 x0)) x0) x0) = (op x1 (op x1 x0))))
  have e528 : ∀ (x0 x1 : M), (d3 (op x0 (d2 (d2 x0 x1) x1)) x1) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e173 x0 x1)) : (d3 (op x0 (d2 (d2 x0 x1) x1)) x1) = (d3 (d1 (d2 (d2 x0 x1) x1) x1) x1)).trans ((e85 (d2 (d2 x0 x1) x1) x1) : (d3 (d1 (d2 (d2 x0 x1) x1) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e556 : ∀ (x0 x1 x2 : M), (d1 (op (d2 x0 x1) x0) x2) = (d3 x2 (op (d2 x0 x1) x0)) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d1 (op (d2 x0 x1) h) x2)) (e21 x0 x1).symm) : (d1 (op (d2 x0 x1) x0) x2) = (d1 (op (d2 x0 x1) (op (d2 x0 x1) x1)) x2)).trans ((e208 (d2 x0 x1) x1 x2) : (d1 (op (d2 x0 x1) (op (d2 x0 x1) x1)) x2) = (d3 x2 (op (d2 x0 x1) (op (d2 x0 x1) x1))))).trans ((congrArg (fun (h : M) => (d3 x2 (op (d2 x0 x1) h))) (e21 x0 x1)) : (d3 x2 (op (d2 x0 x1) (op (d2 x0 x1) x1))) = (d3 x2 (op (d2 x0 x1) x0))))
  have e1683 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 h x1)) (e21 x0 x0).symm) : (d1 x0 x1) = (d1 (op (d2 x0 x0) x0) x1)).trans ((e556 x0 x0 x1) : (d1 (op (d2 x0 x0) x0) x1) = (d3 x1 (op (d2 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (d3 x1 h)) (e21 x0 x0)) : (d3 x1 (op (d2 x0 x0) x0)) = (d3 x1 x0)))
  have e1720 : ∀ (x0 x1 : M), (d3 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((e1683 (d3 x1 x0) x0).symm : (d3 x0 (d3 x1 x0)) = (d1 (d3 x1 x0) x0)).trans ((e84 x1 x0) : (d1 (d3 x1 x0) x0) = x1))
  have e1721 : ∀ (x0 x2 : M), (d3 (d3 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 x0 h)) (fun (h : M) => ⟨(d3 h x0), (e1720 x0 h)⟩) (d3 (d3 x0 x2) x0) x2 (e1720 x0 (d3 x0 x2))
  have e1722 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x0) = x1 := fun x0 x1 => ((e1721 x0 x1) : (d3 (d3 x0 x1) x0) = x1)
  have e1729 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (op x0 x1) := fun x0 x1 => (((((e265 x1 x0).symm : (op x0 (op x0 x1)) = (d2 (d2 (d3 x1 x0) x0) x1)).trans ((congrArg (fun (h : M) => (d2 (d2 (d3 x1 x0) h) x1)) (e1722 x1 x0).symm) : (d2 (d2 (d3 x1 x0) x0) x1) = (d2 (d2 (d3 x1 x0) (d3 (d3 x1 x0) x1)) x1))).trans ((e103 (d3 x1 x0) x1) : (d2 (d2 (d3 x1 x0) (d3 (d3 x1 x0) x1)) x1) = (op (d3 (d3 x1 x0) x1) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e1722 x1 x0)) : (op (d3 (d3 x1 x0) x1) x1) = (op x0 x1)))
  have e1734 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e21 x0 x1).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (op (d2 x0 x1) x1))).trans ((e1729 (d2 x0 x1) x1) : (op (d2 x0 x1) (op (d2 x0 x1) x1)) = (op (d2 x0 x1) x1))).trans ((e21 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e1740 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e1734 x0 x1).symm) : (d2 x0 x0) = (d2 (op (d2 x0 x1) x0) x0)).trans ((e22 (d2 x0 x1) x0) : (d2 (op (d2 x0 x1) x0) x0) = (d2 x0 x1)))
  have e1745 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e1740 x0 x1)) : (op (d2 x0 x0) x1) = (op (d2 x0 x1) x1)).trans ((e21 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e1748 : ∀ (x0 x1 : M), (d2 x0 x0) = (op (op (d3 x0 x1) x1) x1) := fun x0 x1 => (((e1740 x0 (d3 x0 x1)) : (d2 x0 x0) = (d2 x0 (d3 x0 x1))).trans ((e102 x0 x1) : (d2 x0 (d3 x0 x1)) = (op (op (d3 x0 x1) x1) x1)))
  have e1755 : ∀ (x0 x1 : M), (d2 (d2 (d2 x0 x0) x1) x1) = (d3 x0 x1) := fun x0 x1 => (((e528 (d2 x0 x0) x1).symm : (d2 (d2 (d2 x0 x0) x1) x1) = (d3 (op (d2 x0 x0) (d2 (d2 (d2 x0 x0) x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e1745 x0 (d2 (d2 (d2 x0 x0) x1) x1))) : (d3 (op (d2 x0 x0) (d2 (d2 (d2 x0 x0) x1) x1)) x1) = (d3 x0 x1)))
  have e1756 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e1740 x0 x1).symm) : (op (d2 x0 x1) x2) = (op (d2 x0 x0) x2)).trans ((e1745 x0 x2) : (op (d2 x0 x0) x2) = x0))
  have e1757 : ∀ (x1 x2 x3 : M), (d2 (op x3 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(d2 h x1), (e1756 h x1 x2)⟩) (d2 (op x3 x2) x1) x3 (e1756 (op x3 x2) x1 x2)
  have e1758 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => ((e1757 x2 x1 x0) : (d2 (op x0 x1) x2) = x0)
  have e1820 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => (((((e1758 (d3 x0 x1) x1 x2).symm : (d3 x0 x1) = (d2 (op (d3 x0 x1) x1) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e1758 (op (d3 x0 x1) x1) x1 x2).symm) : (d2 (op (d3 x0 x1) x1) x2) = (d2 (d2 (op (op (d3 x0 x1) x1) x1) x2) x2))).trans ((congrArg (fun (h : M) => (d2 (d2 h x2) x2)) (e1748 x0 x1).symm) : (d2 (d2 (op (op (d3 x0 x1) x1) x1) x2) x2) = (d2 (d2 (d2 x0 x0) x2) x2))).trans ((e1755 x0 x2) : (d2 (d2 (d2 x0 x0) x2) x2) = (d3 x0 x2)))
  have e1825 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((e1820 x0 (d3 x2 x0) x1).symm : (d3 x0 x1) = (d3 x0 (d3 x2 x0))).trans ((e1720 x0 x2) : (d3 x0 (d3 x2 x0)) = x2))
  intro ua ub
  exact (e1825 ua ua ua).symm.trans (e1825 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x0))) (op (op (op x0 x1) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
