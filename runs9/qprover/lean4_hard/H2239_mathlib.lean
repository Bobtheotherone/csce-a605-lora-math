import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x2)) (op x0 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x2)) (op x0 x3))) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op x1 x2)) (op x1 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op x1 x2)) (op x1 x3))) x0) x0) = x1)
  have e9 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op x4 x0) (op (op x4 x0) x2)) (op (op x4 x0) x3))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h (op h x2)) (op h x3))) x0), (e4 x0 h x2 x3)⟩) (op (op x0 (op (op (op x4 x0) (op (op x4 x0) x2)) (op (op x4 x0) x3))) x0) x4 (e4 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 (op x0 x0)) (op x0 x0))) x1) := ⟨fun x0 x1 => (op (op x1 (op (op x0 (op x0 x0)) (op x0 x0))) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e10 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 (op x0 x0)) (op x0 x0))) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op x1 (op (op x0 (op x0 x0)) (op x0 x0))) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e10 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1)))) x1)).trans ((e9 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) (op x0 x1)))) x1) = x0))
  have e15 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op (op x4 x0) x0) (op (op (op x4 x0) x0) x2)) (op (op (op x4 x0) x0) x3))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (op (op h (op h x2)) (op h x3))), (e4 x0 h x2 x3)⟩) (op x0 (op (op (op (op x4 x0) x0) (op (op (op x4 x0) x0) x2)) (op (op (op x4 x0) x0) x3))) x4 (e4 x0 (op (op x4 x0) x0) x2 x3)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op x0 (op x0 x0)) (op x0 x0))) := ⟨fun x0 x1 => (op x1 (op (op x0 (op x0 x0)) (op x0 x0))), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e16 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op x1 (op (op x0 (op x0 x0)) (op x0 x0))) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op x1 (op (op x0 (op x0 x0)) (op x0 x0))) x1) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e16 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op x1 (op (op (op (op x0 x1) x1) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op (op x0 x1) x1))))).trans ((e15 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op x1 (op (op (op (op x0 x1) x1) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) (op (op (op x0 x1) x1) (op (op x0 x1) x1)))) = x0))
  have e21 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op x0 x4) x0) x0) (op (op (op (op x0 x4) x0) x0) x2)) (op (op (op (op x0 x4) x0) x0) x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op h (op h x2)) (op h x3)), (e4 x0 h x2 x3)⟩) (op (op (op (op (op x0 x4) x0) x0) (op (op (op (op x0 x4) x0) x0) x2)) (op (op (op (op x0 x4) x0) x0) x3)) x4 (e4 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  obtain ⟨d3, e22⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 (op x0 x0)) (op x0 x0)) := ⟨fun x0 => (op (op x0 (op x0 x0)) (op x0 x0)), fun x0 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e22 x1)) : (op (op (op x0 (d3 x1)) x0) x0) = (op (op (op x0 (op (op x1 (op x1 x1)) (op x1 x1))) x0) x0)).trans ((e4 x0 x1 x1 x1) : (op (op (op x0 (op (op x1 (op x1 x1)) (op x1 x1))) x0) x0) = x1))
  have e25 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0)) = x1 := fun x0 x1 => (((e22 (op (op (op x0 x1) x0) x0)) : (d3 (op (op (op x0 x1) x0) x0)) = (op (op (op (op (op x0 x1) x0) x0) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)))).trans ((e21 x0 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op x0 x1) x0) x0) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) = x1))
  have e45 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e13 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e18 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e50 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e12 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e19 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e54 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h)), (e24 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0))) x2 (e24 x0 (op (op x2 x0) x0))
  have e55 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0))) = x1 := fun x0 x1 => ((e54 x0 x1) : (op x0 (d3 (op (op x1 x0) x0))) = x1)
  have e64 : ∀ (x0 x1 : M), (op x0 (d3 x1)) = (d2 x1 x0) := fun x0 x1 => (((e19 (op x0 (d3 x1)) x0).symm : (op x0 (d3 x1)) = (d2 (op (op (op x0 (d3 x1)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e24 x0 x1)) : (d2 (op (op (op x0 (d3 x1)) x0) x0) x0) = (d2 x1 x0)))
  obtain ⟨d4, e68⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op (op x0 x0) x0) x0) := ⟨fun x0 => (op (op (op x0 x0) x0) x0), fun x0 => rfl⟩
  have e69 : ∀ (x0 : M), (op (op (op x0 x0) x0) x0) = (d4 x0) := fun x0 => ((e68 x0).symm : (op (op (op x0 x0) x0) x0) = (d4 x0))
  have e70 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e68 x0)) : (d3 (d4 x0)) = (d3 (op (op (op x0 x0) x0) x0))).trans ((e25 x0 x0) : (d3 (op (op (op x0 x0) x0) x0)) = x0))
  have e73 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (op x0 x2)) = (d3 x0) := fun x0 x1 x2 => (((e25 x0 (op (op x0 (op x0 x1)) (op x0 x2))).symm : (op (op x0 (op x0 x1)) (op x0 x2)) = (d3 (op (op (op x0 (op (op x0 (op x0 x1)) (op x0 x2))) x0) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e4 x0 x0 x1 x2)) : (d3 (op (op (op x0 (op (op x0 (op x0 x1)) (op x0 x2))) x0) x0)) = (d3 x0)))
  have e86 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 (d4 x0) x0) := fun x0 => (((e13 (op (op x0 x0) x0) x0).symm : (op (op x0 x0) x0) = (d1 (op (op (op x0 x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e69 x0)) : (d1 (op (op (op x0 x0) x0) x0) x0) = (d1 (d4 x0) x0)))
  have e126 : ∀ (x0 x1 : M), (d1 x0 (d3 (op (op x0 x1) x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op (op x0 x1) x1)))) (e55 x1 x0).symm) : (d1 x0 (d3 (op (op x0 x1) x1))) = (d1 (op x1 (d3 (op (op x0 x1) x1))) (d3 (op (op x0 x1) x1)))).trans ((e13 x1 (d3 (op (op x0 x1) x1))) : (d1 (op x1 (d3 (op (op x0 x1) x1))) (d3 (op (op x0 x1) x1))) = x1))
  have e142 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) (d3 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 x0))) (e64 x1 x0).symm) : (d1 (d2 x0 x1) (d3 x0)) = (d1 (op x1 (d3 x0)) (d3 x0))).trans ((e13 x1 (d3 x0)) : (d1 (op x1 (d3 x0)) (d3 x0)) = x1))
  have e143 : ∀ (x0 x1 : M), (d2 x0 (d2 x0 (d2 x1 (d3 x0)))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 x0 h)) (e64 (d2 x1 (d3 x0)) x0).symm) : (d2 x0 (d2 x0 (d2 x1 (d3 x0)))) = (d2 x0 (op (d2 x1 (d3 x0)) (d3 x0)))).trans ((e64 (op (d2 x1 (d3 x0)) (d3 x0)) x0).symm : (d2 x0 (op (d2 x1 (d3 x0)) (d3 x0))) = (op (op (d2 x1 (d3 x0)) (d3 x0)) (d3 x0)))).trans ((e18 x1 (d3 x0)) : (op (op (d2 x1 (d3 x0)) (d3 x0)) (d3 x0)) = x1))
  have e146 : ∀ (x0 x1 : M), (d3 (d2 x0 (d2 x0 (op (d3 x0) x1)))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 (d2 x0 h))) (e64 (op (d3 x0) x1) x0).symm) : (d3 (d2 x0 (d2 x0 (op (d3 x0) x1)))) = (d3 (d2 x0 (op (op (d3 x0) x1) (d3 x0))))).trans ((congrArg (fun (h : M) => (d3 h)) (e64 (op (op (d3 x0) x1) (d3 x0)) x0).symm) : (d3 (d2 x0 (op (op (d3 x0) x1) (d3 x0)))) = (d3 (op (op (op (d3 x0) x1) (d3 x0)) (d3 x0))))).trans ((e25 (d3 x0) x1) : (d3 (op (op (op (d3 x0) x1) (d3 x0)) (d3 x0))) = x1))
  have e147 : ∀ (x0 x1 : M), (d2 (d4 x0) x1) = (op x1 x0) := fun x0 x1 => (((e64 x1 (d4 x0)).symm : (d2 (d4 x0) x1) = (op x1 (d3 (d4 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e70 x0)) : (op x1 (d3 (d4 x0))) = (op x1 x0)))
  have e165 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e45 x0 x1).symm) : (d1 (d1 x0 x1) x1) = (d1 (op (d2 x0 x1) x1) x1)).trans ((e13 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) x1) x1) = (d2 x0 x1)))
  have e169 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (d4 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e147 x1 x0).symm) : (op (op x0 x1) x0) = (op (d2 (d4 x1) x0) x0)).trans ((e45 (d4 x1) x0) : (op (d2 (d4 x1) x0) x0) = (d1 (d4 x1) x0)))
  have e186 : ∀ (x0 : M), (d2 (d1 (d4 x0) x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d2 h x0)) (e86 x0).symm) : (d2 (d1 (d4 x0) x0) x0) = (d2 (op (op x0 x0) x0) x0)).trans ((e50 (op x0 x0) x0) : (d2 (op (op x0 x0) x0) x0) = (d1 (op x0 x0) x0))).trans ((e13 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e189 : ∀ (x0 : M), (d1 x0 (d3 (d1 (d4 x0) x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h (d3 (d1 (d4 x0) x0)))) (e186 x0).symm) : (d1 x0 (d3 (d1 (d4 x0) x0))) = (d1 (d2 (d1 (d4 x0) x0) x0) (d3 (d1 (d4 x0) x0)))).trans ((e142 (d1 (d4 x0) x0) x0) : (d1 (d2 (d1 (d4 x0) x0) x0) (d3 (d1 (d4 x0) x0))) = x0))
  have e191 : ∀ (x0 : M), (d2 x0 (d3 (d1 (d4 x0) x0))) = x0 := fun x0 => ((((e165 x0 (d3 (d1 (d4 x0) x0))).symm : (d2 x0 (d3 (d1 (d4 x0) x0))) = (d1 (d1 x0 (d3 (d1 (d4 x0) x0))) (d3 (d1 (d4 x0) x0)))).trans ((congrArg (fun (h : M) => (d1 h (d3 (d1 (d4 x0) x0)))) (e189 x0)) : (d1 (d1 x0 (d3 (d1 (d4 x0) x0))) (d3 (d1 (d4 x0) x0))) = (d1 x0 (d3 (d1 (d4 x0) x0))))).trans ((e189 x0) : (d1 x0 (d3 (d1 (d4 x0) x0))) = x0))
  have e195 : ∀ (x0 x2 : M), (d3 (op (op x0 (d1 x0 x2)) (d1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d3 (op (op x0 h) h)), (e126 x0 h)⟩) (d3 (op (op x0 (d1 x0 x2)) (d1 x0 x2))) x2 (e126 x0 (d1 x0 x2))
  obtain ⟨d5, e196⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 x0) x0)) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e198 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e196 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op (op x0 x1) x1)))).trans ((e126 x0 x1) : (d1 x0 (d3 (op (op x0 x1) x1))) = x1))
  have e199 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e196 (d1 x0 x1) x0) : (d5 (d1 x0 x1) x0) = (d3 (op (op x0 (d1 x0 x1)) (d1 x0 x1)))).trans ((e195 x0 x1) : (d3 (op (op x0 (d1 x0 x1)) (d1 x0 x1))) = x1))
  have e207 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e198 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e12 x1 (d5 x0 x1)) : (op (d1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e214 : ∀ (x0 : M), (d3 (d1 (d4 x0) x0)) = (d5 x0 x0) := fun x0 => (((e199 x0 (d3 (d1 (d4 x0) x0))).symm : (d3 (d1 (d4 x0) x0)) = (d5 (d1 x0 (d3 (d1 (d4 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e189 x0)) : (d5 (d1 x0 (d3 (d1 (d4 x0) x0))) x0) = (d5 x0 x0)))
  have e251 : ∀ (x0 : M), (d2 x0 (d5 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 x0 h)) (e214 x0).symm) : (d2 x0 (d5 x0 x0)) = (d2 x0 (d3 (d1 (d4 x0) x0)))).trans ((e191 x0) : (d2 x0 (d3 (d1 (d4 x0) x0))) = x0))
  have e290 : ∀ (x0 x2 : M), (d2 x0 (d2 (d2 x0 x2) (d3 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d2 x0 (d2 h (d3 x0))), (e143 x0 h)⟩) (d2 x0 (d2 (d2 x0 x2) (d3 x0))) x2 (e143 x0 (d2 x0 x2))
  obtain ⟨d6, e291⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d2 x1 (d2 x0 (d3 x1))) := ⟨fun x0 x1 => (d2 x1 (d2 x0 (d3 x1))), fun x0 x1 => rfl⟩
  have e292 : ∀ (x0 x1 : M), (d2 x0 (d2 x1 (d3 x0))) = (d6 x1 x0) := fun x0 x1 => ((e291 x1 x0).symm : (d2 x0 (d2 x1 (d3 x0))) = (d6 x1 x0))
  have e293 : ∀ (x0 x1 : M), (d2 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e291 x1 x0)) : (d2 x0 (d6 x1 x0)) = (d2 x0 (d2 x0 (d2 x1 (d3 x0))))).trans ((e143 x0 x1) : (d2 x0 (d2 x0 (d2 x1 (d3 x0)))) = x1))
  have e294 : ∀ (x0 x1 : M), (d6 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e291 (d2 x0 x1) x0) : (d6 (d2 x0 x1) x0) = (d2 x0 (d2 (d2 x0 x1) (d3 x0)))).trans ((e290 x0 x1) : (d2 x0 (d2 (d2 x0 x1) (d3 x0))) = x1))
  have e312 : ∀ (x0 : M), (d5 x0 x0) = (d6 x0 x0) := fun x0 => (((e294 x0 (d5 x0 x0)).symm : (d5 x0 x0) = (d6 (d2 x0 (d5 x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d6 h x0)) (e251 x0)) : (d6 (d2 x0 (d5 x0 x0)) x0) = (d6 x0 x0)))
  have e313 : ∀ (x0 x1 : M), (d6 x0 (d4 x1)) = (d1 x0 x1) := fun x0 x1 => (((((e292 (d4 x1) x0).symm : (d6 x0 (d4 x1)) = (d2 (d4 x1) (d2 x0 (d3 (d4 x1))))).trans ((congrArg (fun (h : M) => (d2 (d4 x1) (d2 x0 h))) (e70 x1)) : (d2 (d4 x1) (d2 x0 (d3 (d4 x1)))) = (d2 (d4 x1) (d2 x0 x1)))).trans ((e147 x1 (d2 x0 x1)) : (d2 (d4 x1) (d2 x0 x1)) = (op (d2 x0 x1) x1))).trans ((e45 x0 x1) : (op (d2 x0 x1) x1) = (d1 x0 x1)))
  have e323 : ∀ (x0 : M), (op x0 (d6 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e312 x0).symm) : (op x0 (d6 x0 x0)) = (op x0 (d5 x0 x0))).trans ((e207 x0 x0) : (op x0 (d5 x0 x0)) = x0))
  have e522 : ∀ (x0 x2 : M), (d2 x0 (op (d3 x0) (d3 (d2 x0 x2)))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 (d2 x0 h))) (fun (h : M) => ⟨(d2 x0 (op (d3 x0) h)), (e146 x0 h)⟩) (d2 x0 (op (d3 x0) (d3 (d2 x0 x2)))) x2 (e146 x0 (d3 (d2 x0 x2)))
  obtain ⟨d7, e523⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d2 x1 (op (d3 x1) x0)) := ⟨fun x0 x1 => (d2 x1 (op (d3 x1) x0)), fun x0 x1 => rfl⟩
  have e524 : ∀ (x0 x1 : M), (d2 x0 (op (d3 x0) x1)) = (d7 x1 x0) := fun x0 x1 => ((e523 x1 x0).symm : (d2 x0 (op (d3 x0) x1)) = (d7 x1 x0))
  have e526 : ∀ (x0 x1 : M), (d7 (d3 (d2 x0 x1)) x0) = x1 := fun x0 x1 => (((e523 (d3 (d2 x0 x1)) x0) : (d7 (d3 (d2 x0 x1)) x0) = (d2 x0 (op (d3 x0) (d3 (d2 x0 x1))))).trans ((e522 x0 x1) : (d2 x0 (op (d3 x0) (d3 (d2 x0 x1)))) = x1))
  have e563 : ∀ (x0 x1 : M), (d7 (d3 x0) x1) = (d6 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d7 (d3 h) x1)) (e293 x1 x0).symm) : (d7 (d3 x0) x1) = (d7 (d3 (d2 x1 (d6 x0 x1))) x1)).trans ((e526 x1 (d6 x0 x1)) : (d7 (d3 (d2 x1 (d6 x0 x1))) x1) = (d6 x0 x1)))
  have e568 : ∀ (x0 x1 : M), (d1 (d4 x0) x1) = (d7 x0 (d4 x1)) := fun x0 x1 => (((((e169 x1 x0).symm : (d1 (d4 x0) x1) = (op (op x1 x0) x1)).trans ((e147 x1 (op x1 x0)).symm : (op (op x1 x0) x1) = (d2 (d4 x1) (op x1 x0)))).trans ((congrArg (fun (h : M) => (d2 (d4 x1) (op h x0))) (e70 x1).symm) : (d2 (d4 x1) (op x1 x0)) = (d2 (d4 x1) (op (d3 (d4 x1)) x0)))).trans ((e524 (d4 x1) x0) : (d2 (d4 x1) (op (d3 (d4 x1)) x0)) = (d7 x0 (d4 x1))))
  have e570 : ∀ (x0 x1 : M), (d7 (d5 (d3 x0) x1) x0) = (d2 x0 x1) := fun x0 x1 => (((e524 x0 (d5 (d3 x0) x1)).symm : (d7 (d5 (d3 x0) x1) x0) = (d2 x0 (op (d3 x0) (d5 (d3 x0) x1)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e207 (d3 x0) x1)) : (d2 x0 (op (d3 x0) (d5 (d3 x0) x1))) = (d2 x0 x1)))
  have e929 : ∀ (x0 x1 : M), (d7 (op x0 x1) (d4 x0)) = (d3 x0) := fun x0 x1 => (((((e568 (op x0 x1) x0).symm : (d7 (op x0 x1) (d4 x0)) = (d1 (d4 (op x0 x1)) x0)).trans ((e169 x0 (op x0 x1)).symm : (d1 (d4 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e323 x0).symm) : (op (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) (op x0 (d6 x0 x0))))).trans ((e73 x0 x1 (d6 x0 x0)) : (op (op x0 (op x0 x1)) (op x0 (d6 x0 x0))) = (d3 x0)))
  have e957 : ∀ (x0 x1 : M), (d7 x0 (d4 x1)) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d7 h (d4 x1))) (e207 x1 x0).symm) : (d7 x0 (d4 x1)) = (d7 (op x1 (d5 x1 x0)) (d4 x1))).trans ((e929 x1 (d5 x1 x0)) : (d7 (op x1 (d5 x1 x0)) (d4 x1)) = (d3 x1)))
  have e975 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x1) := fun x0 x1 => ((((e313 x0 x1).symm : (d1 x0 x1) = (d6 x0 (d4 x1))).trans ((e563 x0 (d4 x1)).symm : (d6 x0 (d4 x1)) = (d7 (d3 x0) (d4 x1)))).trans ((e957 (d3 x0) x1) : (d7 (d3 x0) (d4 x1)) = (d3 x1)))
  have e980 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x1) := fun x0 x1 => ((((e147 x1 x0).symm : (op x0 x1) = (d2 (d4 x1) x0)).trans ((e570 (d4 x1) x0).symm : (d2 (d4 x1) x0) = (d7 (d5 (d3 (d4 x1)) x0) (d4 x1)))).trans ((e957 (d5 (d3 (d4 x1)) x0) x1) : (d7 (d5 (d3 (d4 x1)) x0) (d4 x1)) = (d3 x1)))
  have e985 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => ((((e980 (d3 x0) x0).symm : (d3 x0) = (op (d3 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e975 x1 x0).symm) : (op (d3 x0) x0) = (op (d1 x1 x0) x0))).trans ((e12 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e985 ua ua).symm.trans (e985 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x2)) (op x0 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
