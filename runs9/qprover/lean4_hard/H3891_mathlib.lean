import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x0 x1)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x0 x1)) (op x1 x0)) x1) (op x1 x1)) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0) (op x0 x0)) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) (op (op x3 (op x0 x0)) x0)) (op x0 (op x3 (op x0 x0)))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op (op x0 x1) (op h x0)) (op x0 h)) x0), (e2 x0 x1 h)⟩) (op (op (op (op x0 x1) (op (op x3 (op x0 x0)) x0)) (op x0 (op x3 (op x0 x0)))) x0) x3 (e2 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) (op x0 x1)) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x0 x1)) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e4 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op (op x1 x0) (op x0 x1)) (op x1 x0)) x1) (op x1 x1))).trans ((e2 x1 x0 x0) : (op (op (op (op (op x1 x0) (op x0 x1)) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e4 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op (op x1 (op x0 (op x1 x1))) (op (op x0 (op x1 x1)) x1)) (op x1 (op x0 (op x1 x1)))) x1)).trans ((e3 x1 (op x0 (op x1 x1)) x0) : (op (op (op (op x1 (op x0 (op x1 x1))) (op (op x0 (op x1 x1)) x1)) (op x1 (op x0 (op x1 x1)))) x1) = x0))
  have e9 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (op (op (op x3 x0) (op x0 x0)) x0)) (op x0 (op (op x3 x0) (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op h x0) (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 x1) (op h x0)) (op x0 h)), (e2 x0 x1 h)⟩) (op (op (op x0 x1) (op (op (op x3 x0) (op x0 x0)) x0)) (op x0 (op (op x3 x0) (op x0 x0)))) x3 (e2 x0 x1 (op (op x3 x0) (op x0 x0)))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) (op x0 x1)) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) (op x0 x1)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x1 x0)) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op (op (op x0 x1) (op x1 x0)) (op x0 x1)) = (d2 x1 x0))
  have e12 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e10 x0 x1)) : (op (op (d2 x0 x1) x1) (op x1 x1)) = (op (op (op (op (op x1 x0) (op x0 x1)) (op x1 x0)) x1) (op x1 x1))).trans ((e2 x1 x0 x0) : (op (op (op (op (op x1 x0) (op x0 x1)) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) (op x1 x1)) x1) = x0 := fun x0 x1 => (((e10 (op (op x0 x1) (op x1 x1)) x1) : (d2 (op (op x0 x1) (op x1 x1)) x1) = (op (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op (op x0 x1) (op x1 x1)) x1)) (op x1 (op (op x0 x1) (op x1 x1))))).trans ((e9 x1 (op (op x0 x1) (op x1 x1)) x0) : (op (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op (op x0 x1) (op x1 x1)) x1)) (op x1 (op (op x0 x1) (op x1 x1)))) = x0))
  have e27 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) (op x1 x1)) x1) = (d1 x0 x1)))
  have e28 : ∀ (x1 x2 : M), (op (op (d2 x2 x1) x1) (op x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op (op h x1) (op x1 x1)), (e13 h x1)⟩) (op (op (d2 x2 x1) x1) (op x1 x1)) x2 (e13 (d2 x2 x1) x1)
  obtain ⟨d3, e29⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e29 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e32 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e29 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op (d2 x0 x1) x1) (op x1 x1))).trans ((e28 x1 x0) : (op (op (d2 x0 x1) x1) (op x1 x1)) = x0))
  have e33 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) = (d2 x2 x0) := fun x0 x1 x2 => (((e13 (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0).symm : (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) = (d2 (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e2 x0 x1 x2)) : (d2 (op (op (op (op (op x0 x1) (op x2 x0)) (op x0 x2)) x0) (op x0 x0)) x0) = (d2 x2 x0)))
  have e41 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e30 x0 x1).symm) : (d1 (d3 x0 x1) x1) = (d1 (op (op x0 x1) (op x1 x1)) x1)).trans ((e7 (op x0 x1) x1) : (d1 (op (op x0 x1) (op x1 x1)) x1) = (op x0 x1)))
  have e50 : ∀ (x0 : M), (d1 (d2 x0 x0) x0) = (d3 x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (d1 h x0)) (e11 x0 x0).symm) : (d1 (d2 x0 x0) x0) = (d1 (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) x0)).trans ((e7 (op (op x0 x0) (op x0 x0)) x0) : (d1 (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) x0) = (op (op x0 x0) (op x0 x0)))).trans ((e30 x0 x0) : (op (op x0 x0) (op x0 x0)) = (d3 x0 x0)))
  have e51 : ∀ (x0 : M), (op (d3 x0 x0) (op x0 x0)) = (d2 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (op x0 x0))) (e30 x0 x0).symm) : (op (d3 x0 x0) (op x0 x0)) = (op (op (op x0 x0) (op x0 x0)) (op x0 x0))).trans ((e11 x0 x0) : (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) = (d2 x0 x0)))
  have e83 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d3 x0 x0) := fun x0 x1 => ((((e7 (op (op x0 x1) (op x0 x0)) x0).symm : (op (op x0 x1) (op x0 x0)) = (d1 (op (op (op x0 x1) (op x0 x0)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e33 x0 x1 x0)) : (d1 (op (op (op x0 x1) (op x0 x0)) (op x0 x0)) x0) = (d1 (d2 x0 x0) x0))).trans ((e50 x0) : (d1 (d2 x0 x0) x0) = (d3 x0 x0)))
  have e102 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e41 x0 x0).symm : (op x0 x0) = (d1 (d3 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e83 x0 x1).symm) : (d1 (d3 x0 x0) x0) = (d1 (op (op x0 x1) (op x0 x0)) x0))).trans ((e7 (op x0 x1) x0) : (d1 (op (op x0 x1) (op x0 x0)) x0) = (op x0 x1)))
  have e118 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e102 x0 (op x1 x1))) : (d1 (op x0 x0) x1) = (d1 (op x0 (op x1 x1)) x1)).trans ((e7 x0 x1) : (d1 (op x0 (op x1 x1)) x1) = x0))
  have e146 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e102 x0 x1).symm) : (d1 (op x0 x1) x2) = (d1 (op x0 x0) x2)).trans ((e118 x0 x2) : (d1 (op x0 x0) x2) = x0))
  have e147 : ∀ (x1 x2 x3 : M), (op (d1 x3 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(op h x1), (e146 h x1 x2)⟩) (op (d1 x3 x2) x1) x3 (e146 (d1 x3 x2) x1 x2)
  have e148 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => ((e147 x2 x1 x0) : (op (d1 x0 x1) x2) = x0)
  have e149 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e6 x0 x2).symm) : (d1 x0 x1) = (d1 (op (d1 x0 x2) (op x2 x2)) x1)).trans ((e146 (d1 x0 x2) (op x2 x2) x1) : (d1 (op (d1 x0 x2) (op x2 x2)) x1) = (d1 x0 x2)))
  have e151 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e30 x0 x1).symm) : (d1 (d3 x0 x1) x2) = (d1 (op (op x0 x1) (op x1 x1)) x2)).trans ((e146 (op x0 x1) (op x1 x1) x2) : (d1 (op (op x0 x1) (op x1 x1)) x2) = (op x0 x1)))
  have e152 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e27 x0 x1).symm) : (d1 (d1 x0 x1) x2) = (d1 (op (d2 x0 x1) x1) x2)).trans ((e146 (d2 x0 x1) x1 x2) : (d1 (op (d2 x0 x1) x1) x2) = (d2 x0 x1)))
  have e155 : ∀ (x0 x1 : M), (d1 (d2 x0 x0) x1) = (d3 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e51 x0).symm) : (d1 (d2 x0 x0) x1) = (d1 (op (d3 x0 x0) (op x0 x0)) x1)).trans ((e146 (d3 x0 x0) (op x0 x0) x1) : (d1 (op (d3 x0 x0) (op x0 x0)) x1) = (d3 x0 x0)))
  have e163 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e41 x0 x1).symm) : (op (op x0 x1) x2) = (op (d1 (d3 x0 x1) x1) x2)).trans ((e148 (d3 x0 x1) x1 x2) : (op (d1 (d3 x0 x1) x1) x2) = (d3 x0 x1)))
  have e164 : ∀ (x0 x1 : M), (op (d3 x0 x0) x1) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e50 x0).symm) : (op (d3 x0 x0) x1) = (op (d1 (d2 x0 x0) x0) x1)).trans ((e148 (d2 x0 x0) x0 x1) : (op (d1 (d2 x0 x0) x0) x1) = (d2 x0 x0)))
  have e171 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x0) = (d2 x1 (d1 x0 x2)) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e148 x0 x2 x1).symm) : (op (op x0 x0) x0) = (op (op x0 x0) (op (d1 x0 x2) x1))).trans ((congrArg (fun (h : M) => (op h (op (d1 x0 x2) x1))) (e102 x0 (op x1 (d1 x0 x2)))) : (op (op x0 x0) (op (d1 x0 x2) x1)) = (op (op x0 (op x1 (d1 x0 x2))) (op (d1 x0 x2) x1)))).trans ((congrArg (fun (h : M) => (op (op h (op x1 (d1 x0 x2))) (op (d1 x0 x2) x1))) (e148 x0 x2 x0).symm) : (op (op x0 (op x1 (d1 x0 x2))) (op (d1 x0 x2) x1)) = (op (op (op (d1 x0 x2) x0) (op x1 (d1 x0 x2))) (op (d1 x0 x2) x1)))).trans ((e33 (d1 x0 x2) x0 x1) : (op (op (op (d1 x0 x2) x0) (op x1 (d1 x0 x2))) (op (d1 x0 x2) x1)) = (d2 x1 (d1 x0 x2))))
  have e251 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e152 x0 x1 x0).symm : (d2 x0 x1) = (d1 (d1 x0 x1) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e149 x0 x2 x1).symm) : (d1 (d1 x0 x1) x0) = (d1 (d1 x0 x2) x0))).trans ((e152 x0 x2 x0) : (d1 (d1 x0 x2) x0) = (d2 x0 x2)))
  have e252 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e152 (d3 x0 x1) x2 x0).symm : (d2 (d3 x0 x1) x2) = (d1 (d1 (d3 x0 x1) x2) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e151 x0 x1 x2)) : (d1 (d1 (d3 x0 x1) x2) x0) = (d1 (op x0 x1) x0))).trans ((e146 x0 x1 x0) : (d1 (op x0 x1) x0) = x0))
  have e259 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1)) (e252 x0 x2 x1).symm) : (d3 x0 x1) = (d3 (d2 (d3 x0 x2) x1) x1)).trans ((e32 (d3 x0 x2) x1) : (d3 (d2 (d3 x0 x2) x1) x1) = (d3 x0 x2)))
  have e308 : ∀ (x0 x1 : M), (d2 (d2 x0 x0) x1) = (op x0 x0) := fun x0 x1 => ((((e152 (d2 x0 x0) x1 x0).symm : (d2 (d2 x0 x0) x1) = (d1 (d1 (d2 x0 x0) x1) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e155 x0 x1)) : (d1 (d1 (d2 x0 x0) x1) x0) = (d1 (d3 x0 x0) x0))).trans ((e151 x0 x0 x0) : (d1 (d3 x0 x0) x0) = (op x0 x0)))
  have e328 : ∀ (x0 x1 x2 : M), (d2 x0 x0) = (op (d3 x0 x1) x2) := fun x0 x1 x2 => (((e164 x0 x2).symm : (d2 x0 x0) = (op (d3 x0 x0) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e259 x0 x0 x1)) : (op (d3 x0 x0) x2) = (op (d3 x0 x1) x2)))
  have e474 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d2 (d2 x0 x1) x2) := fun x0 x1 x2 => (((e308 x0 x2).symm : (op x0 x0) = (d2 (d2 x0 x0) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e251 x0 x0 x1)) : (d2 (d2 x0 x0) x2) = (d2 (d2 x0 x1) x2)))
  have e602 : ∀ (x0 x1 x2 x3 : M), (op (d3 (d3 x0 x1) x2) x3) = x0 := fun x0 x1 x2 x3 => (((e328 (d3 x0 x1) x2 x3).symm : (op (d3 (d3 x0 x1) x2) x3) = (d2 (d3 x0 x1) (d3 x0 x1))).trans ((e252 x0 x1 (d3 x0 x1)) : (d2 (d3 x0 x1) (d3 x0 x1)) = x0))
  obtain ⟨d4, e1315⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d3 (d3 x0 x0) x0) := ⟨fun x0 => (d3 (d3 x0 x0) x0), fun x0 => rfl⟩
  have e1317 : ∀ (x0 x1 : M), (op (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e1315 x0)) : (op (d4 x0) x1) = (op (d3 (d3 x0 x0) x0) x1)).trans ((e602 x0 x0 x0 x1) : (op (d3 (d3 x0 x0) x0) x1) = x0))
  have e1327 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e1317 x0 x0).symm) : (d1 x0 x1) = (d1 (op (d4 x0) x0) x1)).trans ((e146 (d4 x0) x0 x1) : (d1 (op (d4 x0) x0) x1) = (d4 x0)))
  have e1328 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 (d4 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e1317 x0 x2).symm) : (op x0 x1) = (op (op (d4 x0) x2) x1)).trans ((e163 (d4 x0) x2 x1) : (op (op (d4 x0) x2) x1) = (d3 (d4 x0) x2)))
  have e1333 : ∀ (x0 x1 x2 : M), (d2 (d2 (d4 x0) x1) x2) = x0 := fun x0 x1 x2 => (((e474 (d4 x0) x1 x2).symm : (d2 (d2 (d4 x0) x1) x2) = (op (d4 x0) (d4 x0))).trans ((e1317 x0 (d4 x0)) : (op (d4 x0) (d4 x0)) = x0))
  have e1394 : ∀ (x0 x1 : M), (d3 (d4 (d4 x0)) x1) = x0 := fun x0 x1 => (((e1328 (d4 x0) x0 x1).symm : (d3 (d4 (d4 x0)) x1) = (op (d4 x0) x0)).trans ((e1317 x0 x0) : (op (d4 x0) x0) = x0))
  have e1400 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 (d4 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1394 x0 x0).symm) : (d2 x0 x1) = (d2 (d3 (d4 (d4 x0)) x0) x1)).trans ((e252 (d4 (d4 x0)) x0 x1) : (d2 (d3 (d4 (d4 x0)) x0) x1) = (d4 (d4 x0))))
  have e1412 : ∀ (x0 : M), (d4 (d4 (d4 (d4 (d4 x0))))) = x0 := fun x0 => ((((e1400 (d4 (d4 (d4 x0))) x0).symm : (d4 (d4 (d4 (d4 (d4 x0))))) = (d2 (d4 (d4 (d4 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e1400 (d4 x0) x0).symm) : (d2 (d4 (d4 (d4 x0))) x0) = (d2 (d2 (d4 x0) x0) x0))).trans ((e1333 x0 x0 x0) : (d2 (d2 (d4 x0) x0) x0) = x0))
  have e1413 : ∀ (x1 : M), (d4 (d4 (d4 (d4 (d4 x1))))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d4 h)) (fun (h : M) => ⟨(d4 (d4 (d4 (d4 h)))), (e1412 h)⟩) (d4 (d4 (d4 (d4 (d4 x1))))) x1 (e1412 (d4 x1))
  obtain ⟨d5, e1414⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (d4 (d4 (d4 (d4 x0)))) := ⟨fun x0 => (d4 (d4 (d4 (d4 x0)))), fun x0 => rfl⟩
  have e1415 : ∀ (x0 : M), (d4 (d4 (d4 (d4 x0)))) = (d5 x0) := fun x0 => ((e1414 x0).symm : (d4 (d4 (d4 (d4 x0)))) = (d5 x0))
  have e1416 : ∀ (x0 : M), (d4 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e1414 x0)) : (d4 (d5 x0)) = (d4 (d4 (d4 (d4 (d4 x0)))))).trans ((e1412 x0) : (d4 (d4 (d4 (d4 (d4 x0))))) = x0))
  have e1417 : ∀ (x0 : M), (d5 (d4 x0)) = x0 := fun x0 => (((e1414 (d4 x0)) : (d5 (d4 x0)) = (d4 (d4 (d4 (d4 (d4 x0)))))).trans ((e1413 x0) : (d4 (d4 (d4 (d4 (d4 x0))))) = x0))
  have e1422 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e1416 x0).symm) : (op x0 x1) = (op (d4 (d5 x0)) x1)).trans ((e1317 (d5 x0) x1) : (op (d4 (d5 x0)) x1) = (d5 x0)))
  have e1433 : ∀ (x0 : M), (d4 (d4 (d4 x0))) = (d5 (d5 x0)) := fun x0 => (((congrArg (fun (h : M) => (d4 (d4 (d4 h)))) (e1416 x0).symm) : (d4 (d4 (d4 x0))) = (d4 (d4 (d4 (d4 (d5 x0)))))).trans ((e1415 (d5 x0)) : (d4 (d4 (d4 (d4 (d5 x0))))) = (d5 (d5 x0))))
  have e1441 : ∀ (x0 x1 : M), (d4 (d4 x0)) = (d5 (d5 x1)) := fun x0 x1 => ((((((e1400 x0 (d4 x1)).symm : (d4 (d4 x0)) = (d2 x0 (d4 x1))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e1327 x1 x0).symm) : (d2 x0 (d4 x1)) = (d2 x0 (d1 x1 x0)))).trans ((e171 x1 x0 x0).symm : (d2 x0 (d1 x1 x0)) = (op (op x1 x1) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e1422 x1 x1)) : (op (op x1 x1) x1) = (op (d5 x1) x1))).trans ((e1422 (d5 x1) x1) : (op (d5 x1) x1) = (d5 (d5 x1))))
  have e1447 : ∀ (x0 x1 : M), (d5 x0) = x1 := fun x0 x1 => ((((((congrArg (fun (h : M) => (d5 h)) (e1417 x0).symm) : (d5 x0) = (d5 (d5 (d4 x0)))).trans ((e1433 (d4 x0)).symm : (d5 (d5 (d4 x0))) = (d4 (d4 (d4 (d4 x0)))))).trans ((congrArg (fun (h : M) => (d4 (d4 h))) (e1441 x0 x1)) : (d4 (d4 (d4 (d4 x0)))) = (d4 (d4 (d5 (d5 x1)))))).trans ((congrArg (fun (h : M) => (d4 h)) (e1416 (d5 x1))) : (d4 (d4 (d5 (d5 x1)))) = (d4 (d5 x1)))).trans ((e1416 x1) : (d4 (d5 x1)) = x1))
  intro ua ub
  exact (e1447 ua ua).symm.trans (e1447 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) (op x0 x1)) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
