import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op x0 x2) x1) (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op x0 x2) x1) (op x1 x1))))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op (op x1 x2) x0) (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op (op x1 x2) x0) (op x0 x0))))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 x3) (op (op (op (op x0 x3) x2) x0) (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h (op (op (op h x2) x0) (op x0 x0)))), (e2 x0 h x2)⟩) (op x0 (op (op x0 x3) (op (op (op (op x0 x3) x2) x0) (op x0 x0)))) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x0 (op (op (op x0 x0) x1) (op x1 x1)))) := ⟨fun x0 x1 => (op x1 (op x0 (op (op (op x0 x0) x1) (op x1 x1)))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x1 (op (op (op x1 x1) x0) (op x0 x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op x1 (op (op (op x1 x1) x0) (op x0 x0))))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) x0) (op x0 x0))))).trans ((e3 x0 (op x0 x1) x1) : (op x0 (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) x0) (op x0 x0)))) = x1))
  have e9 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 x3)) (op (op (op (op x0 (op x0 x3)) x2) x0) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op h (op (op (op h x2) x0) (op x0 x0))), (e2 x0 h x2)⟩) (op (op x0 (op x0 x3)) (op (op (op (op x0 (op x0 x3)) x2) x0) (op x0 x0))) x3 (e2 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op (op x0 x0) x1) (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op (op (op x0 x0) x1) (op x1 x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op x1 (op (op (op x1 x1) x0) (op x0 x0)))))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op x1 (op (op (op x1 x1) x0) (op x0 x0))))) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e10 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0) (op x0 x0)))).trans ((e9 x0 (op x0 (op x0 x1)) x1) : (op (op x0 (op x0 x1)) (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0) (op x0 x0))) = x1))
  have e15 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x2 x0) (op x0 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x1 (op (op h x0) (op x0 x0)))))) (e2 x1 x2 x0).symm) : (op x0 (op x0 (op x1 (op (op x2 x0) (op x0 x0))))) = (op x0 (op x0 (op x1 (op (op (op x1 (op x1 (op x2 (op (op (op x2 x0) x1) (op x1 x1))))) x0) (op x0 x0)))))).trans ((e2 x0 x1 (op x1 (op x2 (op (op (op x2 x0) x1) (op x1 x1))))) : (op x0 (op x0 (op x1 (op (op (op x1 (op x1 (op x2 (op (op (op x2 x0) x1) (op x1 x1))))) x0) (op x0 x0))))) = x1))
  have e23 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e7 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e12 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e27 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e6 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e13 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e39 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e23 x1 x0).symm) : (d1 (d1 x0 x1) x1) = (d1 (op x1 (d2 x0 x1)) x1)).trans ((e7 x1 (d2 x0 x1)) : (d1 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e53 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 x3)) (op (op x2 x0) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op h (op (op x2 x0) (op x0 x0))), (e15 x0 h x2)⟩) (op (op x0 (op x0 x3)) (op (op x2 x0) (op x0 x0))) x3 (e15 x0 (op x0 (op x0 x3)) x2)
  have e54 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (op (op x2 x0) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e53 x0 x2 x1) : (op (op x0 (op x0 x1)) (op (op x2 x0) (op x0 x0))) = x1)
  have e59 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op x2 x2))) = (d2 x0 x2) := fun x0 x1 x2 => ((((e7 x2 (op x0 (op (op x1 x2) (op x2 x2)))).symm : (op x0 (op (op x1 x2) (op x2 x2))) = (d1 (op x2 (op x0 (op (op x1 x2) (op x2 x2)))) x2)).trans ((e27 x2 (op x2 (op x0 (op (op x1 x2) (op x2 x2))))).symm : (d1 (op x2 (op x0 (op (op x1 x2) (op x2 x2)))) x2) = (d2 (op x2 (op x2 (op x0 (op (op x1 x2) (op x2 x2))))) x2))).trans ((congrArg (fun (h : M) => (d2 h x2)) (e15 x2 x0 x1)) : (d2 (op x2 (op x2 (op x0 (op (op x1 x2) (op x2 x2))))) x2) = (d2 x0 x2)))
  have e73 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op x0 x0) (op x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) (op x1 h)))) (e54 x0 x0 x0).symm) : (op (op x0 x0) (op (op x0 x0) (op x1 x0))) = (op (op x0 x0) (op (op x0 x0) (op x1 (op (op x0 (op x0 x0)) (op (op x0 x0) (op x0 x0))))))).trans ((e15 (op x0 x0) x1 x0) : (op (op x0 x0) (op (op x0 x0) (op x1 (op (op x0 (op x0 x0)) (op (op x0 x0) (op x0 x0)))))) = x1))
  have e84 : ∀ (x0 x2 : M), (op (op x0 x0) (op (op (op x0 x0) x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op x0 x0) (op h x0)), (e73 x0 h)⟩) (op (op x0 x0) (op (op (op x0 x0) x2) x0)) x2 (e73 x0 (op (op x0 x0) x2))
  obtain ⟨d3, e85⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x0 x1)) := ⟨fun x0 x1 => (op (op x1 x1) (op x0 x1)), fun x0 x1 => rfl⟩
  have e87 : ∀ (x0 x1 : M), (op (op x0 x0) (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e85 x1 x0)) : (op (op x0 x0) (d3 x1 x0)) = (op (op x0 x0) (op (op x0 x0) (op x1 x0)))).trans ((e73 x0 x1) : (op (op x0 x0) (op (op x0 x0) (op x1 x0))) = x1))
  have e89 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op (op x0 x0) x1) x0)) = x1 := fun x0 x1 => ((e84 x0 x1) : (op (op x0 x0) (op (op (op x0 x0) x1) x0)) = x1)
  have e95 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => ((((e27 x0 x0).symm : (d1 x0 x0) = (d2 (op x0 x0) x0)).trans ((e59 (op x0 x0) x0 x0).symm : (d2 (op x0 x0) x0) = (op (op x0 x0) (op (op x0 x0) (op x0 x0))))).trans ((e73 x0 x0) : (op (op x0 x0) (op (op x0 x0) (op x0 x0))) = x0))
  have e125 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e95 x0).symm) : (op x0 x0) = (op x0 (d1 x0 x0))).trans ((e6 x0 x0) : (op x0 (d1 x0 x0)) = x0))
  have e126 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => ((((e39 x0 x0).symm : (d2 x0 x0) = (d1 (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e95 x0)) : (d1 (d1 x0 x0) x0) = (d1 x0 x0))).trans ((e95 x0) : (d1 x0 x0) = x0))
  have e127 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x1 x0))) (e125 x0).symm) : (op x0 (d3 x1 x0)) = (op (op x0 x0) (d3 x1 x0))).trans ((e87 x0 x1) : (op (op x0 x0) (d3 x1 x0)) = x1))
  have e128 : ∀ (x0 x2 : M), (d3 (op x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d3 h x0), (e127 x0 h)⟩) (d3 (op x0 x2) x0) x2 (e127 x0 (op x0 x2))
  have e129 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e128 x0 x1) : (d3 (op x0 x1) x0) = x1)
  have e130 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e127 x1 x0).symm) : (d1 x0 x1) = (d1 (op x1 (d3 x0 x1)) x1)).trans ((e7 x1 (d3 x0 x1)) : (d1 (op x1 (d3 x0 x1)) x1) = (d3 x0 x1)))
  have e134 : ∀ (x0 : M), (d3 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e125 x0).symm) : (d3 x0 x0) = (d3 (op x0 x0) x0)).trans ((e129 x0 x0) : (d3 (op x0 x0) x0) = x0))
  have e135 : ∀ (x0 x1 : M), (d3 (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => ((((e130 (d3 x0 x1) x1).symm : (d3 (d3 x0 x1) x1) = (d1 (d3 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e130 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (d1 x0 x1) x1))).trans ((e39 x0 x1) : (d1 (d1 x0 x1) x1) = (d2 x0 x1)))
  have e137 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op (op h x1) x0))) (e125 x0).symm) : (op x0 (op (op x0 x1) x0)) = (op x0 (op (op (op x0 x0) x1) x0))).trans ((congrArg (fun (h : M) => (op h (op (op (op x0 x0) x1) x0))) (e125 x0).symm) : (op x0 (op (op (op x0 x0) x1) x0)) = (op (op x0 x0) (op (op (op x0 x0) x1) x0)))).trans ((e89 x0 x1) : (op (op x0 x0) (op (op (op x0 x0) x1) x0)) = x1))
  have e138 : ∀ (x0 x2 : M), (op (op x0 (op x0 x2)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 h) x0), (e137 x0 h)⟩) (op (op x0 (op x0 x2)) x0) x2 (e137 x0 (op x0 x2))
  have e139 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => ((e138 x0 x1) : (op (op x0 (op x0 x1)) x0) = x1)
  have e148 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (op h x1)) (e127 x1 x0).symm) : (op x0 x1) = (op (op x1 (d3 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e130 x0 x1).symm) : (op (op x1 (d3 x0 x1)) x1) = (op (op x1 (d1 x0 x1)) x1))).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e23 x1 x0).symm) : (op (op x1 (d1 x0 x1)) x1) = (op (op x1 (op x1 (d2 x0 x1))) x1))).trans ((e139 x1 (d2 x0 x1)) : (op (op x1 (op x1 (d2 x0 x1))) x1) = (d2 x0 x1)))
  have e157 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((e148 x0 (d3 x1 x0)).symm : (d2 x0 (d3 x1 x0)) = (op x0 (d3 x1 x0))).trans ((e127 x0 x1) : (op x0 (d3 x1 x0)) = x1))
  have e158 : ∀ (x0 x2 : M), (d3 (d2 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d3 h x0), (e157 x0 h)⟩) (d3 (d2 x0 x2) x0) x2 (e157 x0 (d2 x0 x2))
  have e159 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => ((e158 x0 x1) : (d3 (d2 x0 x1) x0) = x1)
  have e163 : ∀ (x0 x1 : M), (d2 x0 (d2 (d2 x0 x1) x0)) = x1 := fun x0 x1 => (((((e148 x0 (d2 (d2 x0 x1) x0)).symm : (d2 x0 (d2 (d2 x0 x1) x0)) = (op x0 (d2 (d2 x0 x1) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e148 (d2 x0 x1) x0).symm) : (op x0 (d2 (d2 x0 x1) x0)) = (op x0 (op (d2 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (e148 x0 x1).symm) : (op x0 (op (d2 x0 x1) x0)) = (op x0 (op (op x0 x1) x0)))).trans ((e137 x0 x1) : (op x0 (op (op x0 x1) x0)) = x1))
  have e164 : ∀ (x0 x2 : M), (d2 (d2 x0 (d2 x0 x2)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d2 (d2 x0 h) x0), (e163 x0 h)⟩) (d2 (d2 x0 (d2 x0 x2)) x0) x2 (e163 x0 (d2 x0 x2))
  have e165 : ∀ (x0 x1 : M), (d2 (d2 x0 (d2 x0 x1)) x0) = x1 := fun x0 x1 => ((e164 x0 x1) : (d2 (d2 x0 (d2 x0 x1)) x0) = x1)
  have e170 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d2 x1 (d2 x1 x0)))) (e165 x1 x0).symm) : (d3 x0 (d2 x1 (d2 x1 x0))) = (d3 (d2 (d2 x1 (d2 x1 x0)) x1) (d2 x1 (d2 x1 x0)))).trans ((e159 (d2 x1 (d2 x1 x0)) x1) : (d3 (d2 (d2 x1 (d2 x1 x0)) x1) (d2 x1 (d2 x1 x0))) = x1))
  have e206 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 (d2 x1 x2) x2)) = (d2 x0 x2) := fun x0 x1 x2 => (((((((e148 x0 (d2 (d2 x1 x2) x2)).symm : (d2 x0 (d2 (d2 x1 x2) x2)) = (op x0 (d2 (d2 x1 x2) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e148 (d2 x1 x2) x2).symm) : (op x0 (d2 (d2 x1 x2) x2)) = (op x0 (op (d2 x1 x2) x2)))).trans ((congrArg (fun (h : M) => (op x0 (op (d2 x1 x2) h))) (e126 x2).symm) : (op x0 (op (d2 x1 x2) x2)) = (op x0 (op (d2 x1 x2) (d2 x2 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op (d2 x1 x2) h))) (e148 x2 x2).symm) : (op x0 (op (d2 x1 x2) (d2 x2 x2))) = (op x0 (op (d2 x1 x2) (op x2 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x2 x2)))) (e148 x1 x2).symm) : (op x0 (op (d2 x1 x2) (op x2 x2))) = (op x0 (op (op x1 x2) (op x2 x2))))).trans ((e59 x0 x1 x2) : (op x0 (op (op x1 x2) (op x2 x2))) = (d2 x0 x2)))
  have e209 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = x1 := fun x0 x1 => ((((e159 x0 (d2 (d2 x0 x1) x1)).symm : (d2 (d2 x0 x1) x1) = (d3 (d2 x0 (d2 (d2 x0 x1) x1)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e206 x0 x0 x1)) : (d3 (d2 x0 (d2 (d2 x0 x1) x1)) x0) = (d3 (d2 x0 x1) x0))).trans ((e159 x0 x1) : (d3 (d2 x0 x1) x0) = x1))
  have e230 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((((e170 x1 (d2 x0 x1)).symm : (d2 x0 x1) = (d3 x1 (d2 (d2 x0 x1) (d2 (d2 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d3 x1 (d2 (d2 x0 x1) h))) (e209 x0 x1)) : (d3 x1 (d2 (d2 x0 x1) (d2 (d2 x0 x1) x1))) = (d3 x1 (d2 (d2 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (d3 x1 h)) (e209 x0 x1)) : (d3 x1 (d2 (d2 x0 x1) x1)) = (d3 x1 x1))).trans ((e134 x1) : (d3 x1 x1) = x1))
  have e235 : ∀ (x0 x1 : M), (d3 x0 x1) = x0 := fun x0 x1 => (((e230 x1 (d3 x0 x1)).symm : (d3 x0 x1) = (d2 x1 (d3 x0 x1))).trans ((e157 x1 x0) : (d2 x1 (d3 x0 x1)) = x0))
  have e236 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e235 x0 x1).symm : x0 = (d3 x0 x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e235 x0 x1).symm) : (d3 x0 x1) = (d3 (d3 x0 x1) x1))).trans ((e135 x0 x1) : (d3 (d3 x0 x1) x1) = (d2 x0 x1))).trans ((e230 x0 x1) : (d2 x0 x1) = x1))
  intro ua ub
  exact (e236 ua ua).symm.trans (e236 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op x0 x2) x1) (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
