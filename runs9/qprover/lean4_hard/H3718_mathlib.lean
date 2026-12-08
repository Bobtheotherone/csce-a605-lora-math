import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x1)) (op (op x0 (op x2 x2)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x1)) (op (op x0 (op x2 x2)) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op x2 x2)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op x2 x2)) x1)) x0) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 (op x1 x1)) x0) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x0)) (d1 x1 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) (op x0 x0)) h) x0)) (e9 x1 x2).symm) : (op (op (op (op x0 x0) (op x0 x0)) (d1 x1 x2)) x0) = (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op x2 x2)) x1)) x0)).trans ((e4 x0 x1 x2) : (op (op (op (op x0 x0) (op x0 x0)) (op (op x1 (op x2 x2)) x1)) x0) = x1))
  have e16 : ∀ (x0 x2 x3 : M), (op (op (op x0 x0) (op x0 x0)) (d1 (op x3 x0) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x0) (op x0 x0)) (d1 h x2)), (e15 x0 h x2)⟩) (op (op (op x0 x0) (op x0 x0)) (d1 (op x3 x0) x2)) x3 (e15 x0 (op x3 x0) x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x1) (op x1 x1)) (d1 x0 x0)) := ⟨fun x0 x1 => (op (op (op x1 x1) (op x1 x1)) (d1 x0 x0)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (op x1 x1) (op x1 x1)) (d1 x0 x0)) x1)).trans ((e15 x1 x0 x0) : (op (op (op (op x1 x1) (op x1 x1)) (d1 x0 x0)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x1 x1) (op x1 x1)) (d1 (op x0 x1) (op x0 x1)))).trans ((e16 x1 (op x0 x1) x0) : (op (op (op x1 x1) (op x1 x1)) (d1 (op x0 x1) (op x0 x1))) = x0))
  have e22 : ∀ (x0 x2 x3 : M), (d1 (op (op (op (op x0 x0) (op x0 x0)) x3) x0) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 x0) (op x0 x0)) h) x0)) (fun (h : M) => ⟨(d1 h x2), (e15 x0 h x2)⟩) (d1 (op (op (op (op x0 x0) (op x0 x0)) x3) x0) x2) x3 (e15 x0 (op (op (op (op x0 x0) (op x0 x0)) x3) x0) x2)
  have e23 : ∀ (x0 x1 x2 : M), (d1 (op (op (op (op x0 x0) (op x0 x0)) x1) x0) x2) = x1 := fun x0 x1 x2 => ((e22 x0 x2 x1) : (d1 (op (op (op (op x0 x0) (op x0 x0)) x1) x0) x2) = x1)
  have e29 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 (d1 x0 x1) x0) := fun x0 x1 => (((e20 (op x0 (op x1 x1)) x0).symm : (op x0 (op x1 x1)) = (d2 (op (op x0 (op x1 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1)) : (d2 (op (op x0 (op x1 x1)) x0) x0) = (d2 (d1 x0 x1) x0)))
  have e39 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e15 x0 x0 x2).symm) : (d1 x0 x1) = (d1 (op (op (op (op x0 x0) (op x0 x0)) (d1 x0 x2)) x0) x1)).trans ((e23 x0 (d1 x0 x2) x1) : (d1 (op (op (op (op x0 x0) (op x0 x0)) (d1 x0 x2)) x0) x1) = (d1 x0 x2)))
  have e53 : ∀ (x0 x1 : M), (d2 (d2 (d1 x0 x1) x0) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x1))) (e29 x0 x1).symm) : (d2 (d2 (d1 x0 x1) x0) (op x1 x1)) = (d2 (op x0 (op x1 x1)) (op x1 x1))).trans ((e20 x0 (op x1 x1)) : (d2 (op x0 (op x1 x1)) (op x1 x1)) = x0))
  have e68 : ∀ (x0 x1 x2 : M), (d2 (d2 (d1 x0 x1) x0) (op x2 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d2 h x0) (op x2 x2))) (e39 x0 x2 x1).symm) : (d2 (d2 (d1 x0 x1) x0) (op x2 x2)) = (d2 (d2 (d1 x0 x2) x0) (op x2 x2))).trans ((e53 x0 x2) : (d2 (d2 (d1 x0 x2) x0) (op x2 x2)) = x0))
  have e97 : ∀ (x1 x2 x3 : M), (d2 (d1 (d2 x3 (op x2 x2)) x1) (d2 x3 (op x2 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h (op x2 x2))) (fun (h : M) => ⟨(d2 (d1 h x1) h), (e68 h x1 x2)⟩) (d2 (d1 (d2 x3 (op x2 x2)) x1) (d2 x3 (op x2 x2))) x3 (e68 (d2 x3 (op x2 x2)) x1 x2)
  obtain ⟨d3, e98⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d1 x0 x0) x0) := ⟨fun x0 => (d2 (d1 x0 x0) x0), fun x0 => rfl⟩
  have e100 : ∀ (x0 x1 : M), (d2 (d3 x0) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x1))) (e98 x0)) : (d2 (d3 x0) (op x1 x1)) = (d2 (d2 (d1 x0 x0) x0) (op x1 x1))).trans ((e68 x0 x0 x1) : (d2 (d2 (d1 x0 x0) x0) (op x1 x1)) = x0))
  have e101 : ∀ (x0 x1 : M), (d3 (d2 x0 (op x1 x1))) = x0 := fun x0 x1 => (((e98 (d2 x0 (op x1 x1))) : (d3 (d2 x0 (op x1 x1))) = (d2 (d1 (d2 x0 (op x1 x1)) (d2 x0 (op x1 x1))) (d2 x0 (op x1 x1)))).trans ((e97 (d2 x0 (op x1 x1)) x1 x0) : (d2 (d1 (d2 x0 (op x1 x1)) (d2 x0 (op x1 x1))) (d2 x0 (op x1 x1))) = x0))
  have e104 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e100 x0 x1).symm) : (op x0 (op x1 x1)) = (op (d2 (d3 x0) (op x1 x1)) (op x1 x1))).trans ((e19 (d3 x0) (op x1 x1)) : (op (d2 (d3 x0) (op x1 x1)) (op x1 x1)) = (d3 x0)))
  have e105 : ∀ (x1 x2 : M), (d2 (d3 x2) (op x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d2 h (op x1 x1)), (e101 h x1)⟩) (d2 (d3 x2) (op x1 x1)) x2 (e101 (d3 x2) x1)
  obtain ⟨d4, e106⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d2 x0 (op x0 x0)) := ⟨fun x0 => (d2 x0 (op x0 x0)), fun x0 => rfl⟩
  have e108 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e106 x0)) : (d3 (d4 x0)) = (d3 (d2 x0 (op x0 x0)))).trans ((e101 x0 x0) : (d3 (d2 x0 (op x0 x0))) = x0))
  have e109 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e106 (d3 x0)) : (d4 (d3 x0)) = (d2 (d3 x0) (op (d3 x0) (d3 x0)))).trans ((e105 (d3 x0) x0) : (d2 (d3 x0) (op (d3 x0) (d3 x0))) = x0))
  have e113 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x0) = (d3 x0) := fun x0 x1 => (((e101 (d2 (d1 x0 x1) x0) x0).symm : (d2 (d1 x0 x1) x0) = (d3 (d2 (d2 (d1 x0 x1) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e68 x0 x1 x0)) : (d3 (d2 (d2 (d1 x0 x1) x0) (op x0 x0))) = (d3 x0)))
  have e131 : ∀ (x0 x1 : M), (d3 (d2 x0 (d3 (op x1 x1)))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d2 x0 h))) (e104 (op x1 x1) x1).symm) : (d3 (d2 x0 (d3 (op x1 x1)))) = (d3 (d2 x0 (op (op x1 x1) (op x1 x1))))).trans ((e101 x0 (op x1 x1)) : (d3 (d2 x0 (op (op x1 x1) (op x1 x1)))) = x0))
  have e133 : ∀ (x0 x1 : M), (op x0 (d3 (op x1 x1))) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e104 (op x1 x1) x1).symm) : (op x0 (d3 (op x1 x1))) = (op x0 (op (op x1 x1) (op x1 x1)))).trans ((e104 x0 (op x1 x1)) : (op x0 (op (op x1 x1) (op x1 x1))) = (d3 x0)))
  have e135 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = (d3 (d3 (op x0 x0))) := fun x0 x1 => (((e101 (d1 (op x0 x0) x1) x0).symm : (d1 (op x0 x0) x1) = (d3 (d2 (d1 (op x0 x0) x1) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e113 (op x0 x0) x1)) : (d3 (d2 (d1 (op x0 x0) x1) (op x0 x0))) = (d3 (d3 (op x0 x0)))))
  have e148 : ∀ (x0 x1 : M), (d1 (d3 (op x0 x0)) x1) = (d3 (d3 (d3 (op x0 x0)))) := fun x0 x1 => (((e131 (d1 (d3 (op x0 x0)) x1) x0).symm : (d1 (d3 (op x0 x0)) x1) = (d3 (d2 (d1 (d3 (op x0 x0)) x1) (d3 (op x0 x0))))).trans ((congrArg (fun (h : M) => (d3 h)) (e113 (d3 (op x0 x0)) x1)) : (d3 (d2 (d1 (d3 (op x0 x0)) x1) (d3 (op x0 x0)))) = (d3 (d3 (d3 (op x0 x0))))))
  have e151 : ∀ (x0 x1 : M), (op x0 (d3 (d3 (op x1 x1)))) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d3 h))) (e104 (op x1 x1) x1).symm) : (op x0 (d3 (d3 (op x1 x1)))) = (op x0 (d3 (op (op x1 x1) (op x1 x1))))).trans ((e133 x0 (op x1 x1)) : (op x0 (d3 (op (op x1 x1) (op x1 x1)))) = (d3 x0)))
  have e1535 : ∀ (x0 x1 x2 : M), (op (op (d3 (op x0 x0)) (d1 x1 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d1 x1 x2)) x0)) (e104 (op x0 x0) x0).symm) : (op (op (d3 (op x0 x0)) (d1 x1 x2)) x0) = (op (op (op (op x0 x0) (op x0 x0)) (d1 x1 x2)) x0)).trans ((e15 x0 x1 x2) : (op (op (op (op x0 x0) (op x0 x0)) (d1 x1 x2)) x0) = x1))
  have e1536 : ∀ (x0 x2 x3 : M), (op (d3 (op x0 x0)) (d1 (op x3 x0) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (d3 (op x0 x0)) (d1 h x2)), (e1535 x0 h x2)⟩) (op (d3 (op x0 x0)) (d1 (op x3 x0) x2)) x3 (e1535 x0 (op x3 x0) x2)
  have e1537 : ∀ (x0 x1 x2 : M), (op (d3 (op x0 x0)) (d1 (op x1 x0) x2)) = x1 := fun x0 x1 x2 => ((e1536 x0 x2 x1) : (op (d3 (op x0 x0)) (d1 (op x1 x0) x2)) = x1)
  have e1538 : ∀ (x0 x2 x3 : M), (d1 (op (op (d3 (op x0 x0)) x3) x0) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (d3 (op x0 x0)) h) x0)) (fun (h : M) => ⟨(d1 h x2), (e1535 x0 h x2)⟩) (d1 (op (op (d3 (op x0 x0)) x3) x0) x2) x3 (e1535 x0 (op (op (d3 (op x0 x0)) x3) x0) x2)
  have e1539 : ∀ (x0 x1 x2 : M), (d1 (op (op (d3 (op x0 x0)) x1) x0) x2) = x1 := fun x0 x1 x2 => ((e1538 x0 x2 x1) : (d1 (op (op (d3 (op x0 x0)) x1) x0) x2) = x1)
  have e1561 : ∀ (x0 : M), (d3 (d3 (op x0 x0))) = x0 := fun x0 => ((((e151 (d3 (op x0 x0)) x0).symm : (d3 (d3 (op x0 x0))) = (op (d3 (op x0 x0)) (d3 (d3 (op x0 x0))))).trans ((congrArg (fun (h : M) => (op (d3 (op x0 x0)) h)) (e135 x0 x0).symm) : (op (d3 (op x0 x0)) (d3 (d3 (op x0 x0)))) = (op (d3 (op x0 x0)) (d1 (op x0 x0) x0)))).trans ((e1537 x0 x0 x0) : (op (d3 (op x0 x0)) (d1 (op x0 x0) x0)) = x0))
  have e1566 : ∀ (x1 : M), (d3 (op (d3 x1) (d3 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d3 (op h h)), (e1561 h)⟩) (d3 (op (d3 x1) (d3 x1))) x1 (e1561 (d3 x1))
  have e1567 : ∀ (x0 : M), (d3 (op (d3 x0) (d3 x0))) = x0 := fun x0 => ((e1566 x0) : (d3 (op (d3 x0) (d3 x0))) = x0)
  have e1576 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e1567 x1).symm) : (op x0 x1) = (op x0 (d3 (op (d3 x1) (d3 x1))))).trans ((e133 x0 (d3 x1)) : (op x0 (d3 (op (d3 x1) (d3 x1)))) = (d3 x0)))
  have e1580 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 (d3 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 h x1)) (e1567 x0).symm) : (d1 x0 x1) = (d1 (d3 (op (d3 x0) (d3 x0))) x1)).trans ((e148 (d3 x0) x1) : (d1 (d3 (op (d3 x0) (d3 x0))) x1) = (d3 (d3 (d3 (op (d3 x0) (d3 x0))))))).trans ((congrArg (fun (h : M) => (d3 (d3 h))) (e1567 x0)) : (d3 (d3 (d3 (op (d3 x0) (d3 x0))))) = (d3 (d3 x0))))
  have e1671 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 (d3 h))) (e1576 x0 x0).symm) : (d3 (d3 (d3 x0))) = (d3 (d3 (op x0 x0)))).trans ((e1561 x0) : (d3 (d3 (op x0 x0))) = x0))
  have e1673 : ∀ (x0 : M), (d3 (d3 x0)) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 (d3 h))) (e108 x0).symm) : (d3 (d3 x0)) = (d3 (d3 (d3 (d4 x0))))).trans ((e1671 (d4 x0)) : (d3 (d3 (d3 (d4 x0)))) = (d4 x0)))
  have e1688 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 x0) := fun x0 x1 => (((e1580 x0 x1) : (d1 x0 x1) = (d3 (d3 x0))).trans ((e1673 x0) : (d3 (d3 x0)) = (d4 x0)))
  have e1695 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((((e109 x0).symm : x0 = (d4 (d3 x0))).trans ((e1688 (d3 x0) x0).symm : (d4 (d3 x0)) = (d1 (d3 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e1576 x0 x0).symm) : (d1 (d3 x0) x0) = (d1 (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (d1 (op h x0) x0)) (e108 x0).symm) : (d1 (op x0 x0) x0) = (d1 (op (d3 (d4 x0)) x0) x0))).trans ((congrArg (fun (h : M) => (d1 (op h x0) x0)) (e1576 (d4 x0) x1).symm) : (d1 (op (d3 (d4 x0)) x0) x0) = (d1 (op (op (d4 x0) x1) x0) x0))).trans ((congrArg (fun (h : M) => (d1 (op (op h x1) x0) x0)) (e1673 x0).symm) : (d1 (op (op (d4 x0) x1) x0) x0) = (d1 (op (op (d3 (d3 x0)) x1) x0) x0))).trans ((congrArg (fun (h : M) => (d1 (op (op (d3 h) x1) x0) x0)) (e1576 x0 x0).symm) : (d1 (op (op (d3 (d3 x0)) x1) x0) x0) = (d1 (op (op (d3 (op x0 x0)) x1) x0) x0))).trans ((e1539 x0 x1 x0) : (d1 (op (op (d3 (op x0 x0)) x1) x0) x0) = x1))
  intro ua ub
  exact (e1695 ua ua).symm.trans (e1695 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x1)) (op (op x0 (op x2 x2)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
