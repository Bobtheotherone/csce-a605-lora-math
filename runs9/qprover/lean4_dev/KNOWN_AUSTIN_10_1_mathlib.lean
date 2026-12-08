import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x2) x0) x0) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x2) x0) x0) x2) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x1) x2) x2) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) x1) x2) x2) x1) = x2)
  have e11 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x0) x1) (op x3 x1)) (op x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (op (op x0 x0) x1) h) h), (e6 x0 x1 h)⟩) (op (op (op (op x0 x0) x1) (op x3 x1)) (op x3 x1)) x3 (e6 x0 x1 (op x3 x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x0 x0) x1) x0) x0) := ⟨fun x0 x1 => (op (op (op (op x0 x0) x1) x0) x0), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op (op (op x0 x0) x1) x0) x0) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op (op (op (op x0 x0) x1) x0) x0) = (d1 x0 x1))
  have e14 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e12 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x0 x0) x1) x0) x0) x1)).trans ((e6 x0 x1 x0) : (op (op (op (op (op x0 x0) x1) x0) x0) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e12 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op (op x0 x1) (op x0 x1)) x1) (op x0 x1)) (op x0 x1))).trans ((e11 (op x0 x1) x1 x0) : (op (op (op (op (op x0 x1) (op x0 x1)) x1) (op x0 x1)) (op x0 x1)) = x0))
  have e17 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (op x0 x0))) (e6 x0 (op x0 x0) (op x0 x0)).symm) : (op (op x0 x0) (op x0 x0)) = (op (op (op (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) (op x0 x0)) (op x0 x0)) (op x0 x0))).trans ((e6 (op x0 x0) (op x0 x0) (op x0 x0)) : (op (op (op (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) (op x0 x0)) (op x0 x0)) (op x0 x0)) = (op x0 x0)))
  have e21 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) x2) x2) = (d1 x2 x1) := fun x0 x1 x2 => (((e15 (op (op (op (op x0 x0) x1) x2) x2) x1).symm : (op (op (op (op x0 x0) x1) x2) x2) = (d1 (op (op (op (op (op x0 x0) x1) x2) x2) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e6 x0 x1 x2)) : (d1 (op (op (op (op (op x0 x0) x1) x2) x2) x1) x1) = (d1 x2 x1)))
  have e23 : ∀ (x0 : M), (op (op (d1 x0 (op x0 x0)) x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op (op h x0) x0)) (e13 x0 (op x0 x0)).symm) : (op (op (d1 x0 (op x0 x0)) x0) x0) = (op (op (op (op (op (op x0 x0) (op x0 x0)) x0) x0) x0) x0)).trans ((e6 (op x0 x0) x0 x0) : (op (op (op (op (op (op x0 x0) (op x0 x0)) x0) x0) x0) x0) = x0))
  have e38 : ∀ (x0 : M), (op (d1 x0 (op x0 x0)) x0) = (d1 x0 x0) := fun x0 => (((e15 (op (d1 x0 (op x0 x0)) x0) x0).symm : (op (d1 x0 (op x0 x0)) x0) = (d1 (op (op (d1 x0 (op x0 x0)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e23 x0)) : (d1 (op (op (d1 x0 (op x0 x0)) x0) x0) x0) = (d1 x0 x0)))
  have e40 : ∀ (x0 : M), (d1 (d1 x0 x0) x0) = (d1 x0 (op x0 x0)) := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e38 x0).symm) : (d1 (d1 x0 x0) x0) = (d1 (op (d1 x0 (op x0 x0)) x0) x0)).trans ((e15 (d1 x0 (op x0 x0)) x0) : (d1 (op (d1 x0 (op x0 x0)) x0) x0) = (d1 x0 (op x0 x0))))
  have e44 : ∀ (x0 x1 : M), (op (d1 x0 (op x1 x1)) x0) = (d1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e21 x1 (op x1 x1) x0).symm) : (op (d1 x0 (op x1 x1)) x0) = (op (op (op (op (op x1 x1) (op x1 x1)) x0) x0) x0)).trans ((e21 (op x1 x1) x0 x0) : (op (op (op (op (op x1 x1) (op x1 x1)) x0) x0) x0) = (d1 x0 x0)))
  have e47 : ∀ (x0 x1 : M), (d1 x0 (op x0 x0)) = (d1 x0 (op x1 x1)) := fun x0 x1 => ((((e40 x0).symm : (d1 x0 (op x0 x0)) = (d1 (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e44 x0 x1).symm) : (d1 (d1 x0 x0) x0) = (d1 (op (d1 x0 (op x1 x1)) x0) x0))).trans ((e15 (d1 x0 (op x1 x1)) x0) : (d1 (op (d1 x0 (op x1 x1)) x0) x0) = (d1 x0 (op x1 x1))))
  have e49 : ∀ (x0 x1 : M), (op (d1 x0 (op x0 x0)) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e47 x0 x1)) : (op (d1 x0 (op x0 x0)) (op x1 x1)) = (op (d1 x0 (op x1 x1)) (op x1 x1))).trans ((e14 x0 (op x1 x1)) : (op (d1 x0 (op x1 x1)) (op x1 x1)) = x0))
  have e52 : ∀ (x1 x2 : M), (d1 (op x2 (op x1 x1)) (op (op x2 (op x1 x1)) (op x2 (op x1 x1)))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(d1 h (op h h)), (e49 h x1)⟩) (d1 (op x2 (op x1 x1)) (op (op x2 (op x1 x1)) (op x2 (op x1 x1)))) x2 (e49 (op x2 (op x1 x1)) x1)
  obtain ⟨d2, e53⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 x0 (op x0 x0)) := ⟨fun x0 => (d1 x0 (op x0 x0)), fun x0 => rfl⟩
  have e54 : ∀ (x0 : M), (d1 x0 (op x0 x0)) = (d2 x0) := fun x0 => ((e53 x0).symm : (d1 x0 (op x0 x0)) = (d2 x0))
  have e55 : ∀ (x0 x1 : M), (op (d2 x0) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e53 x0)) : (op (d2 x0) (op x1 x1)) = (op (d1 x0 (op x0 x0)) (op x1 x1))).trans ((e49 x0 x1) : (op (d1 x0 (op x0 x0)) (op x1 x1)) = x0))
  have e56 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1))) = x0 := fun x0 x1 => (((e53 (op x0 (op x1 x1))) : (d2 (op x0 (op x1 x1))) = (d1 (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1))))).trans ((e52 x1 x0) : (d1 (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))) = x0))
  have e61 : ∀ (x0 x1 : M), (d1 x0 (op x1 x1)) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e55 x0 x1).symm) : (d1 x0 (op x1 x1)) = (d1 (op (d2 x0) (op x1 x1)) (op x1 x1))).trans ((e15 (d2 x0) (op x1 x1)) : (d1 (op (d2 x0) (op x1 x1)) (op x1 x1)) = (d2 x0)))
  obtain ⟨d3, e63⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e64 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d3 x0) := fun x0 => ((e63 x0).symm : (op x0 (op x0 x0)) = (d3 x0))
  have e65 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e63 x0)) : (d2 (d3 x0)) = (d2 (op x0 (op x0 x0)))).trans ((e56 x0 x0) : (d2 (op x0 (op x0 x0))) = x0))
  have e67 : ∀ (x0 : M), (d2 (op x0 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e17 x0).symm) : (d2 (op x0 x0)) = (d2 (op (op x0 x0) (op x0 x0)))).trans ((e56 (op x0 x0) x0) : (d2 (op (op x0 x0) (op x0 x0))) = (op x0 x0)))
  have e72 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e65 x0).symm) : (op x0 (op x1 x1)) = (op (d2 (d3 x0)) (op x1 x1))).trans ((e55 (d3 x0) x1) : (op (d2 (d3 x0)) (op x1 x1)) = (d3 x0)))
  have e74 : ∀ (x0 : M), (op (d2 x0) x0) = (d1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e54 x0).symm) : (op (d2 x0) x0) = (op (d1 x0 (op x0 x0)) x0)).trans ((e44 x0 x0) : (op (d1 x0 (op x0 x0)) x0) = (d1 x0 x0)))
  have e76 : ∀ (x0 : M), (d3 (op x0 x0)) = (op x0 x0) := fun x0 => ((((e64 (op x0 x0)).symm : (d3 (op x0 x0)) = (op (op x0 x0) (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) (e17 x0)) : (op (op x0 x0) (op (op x0 x0) (op x0 x0))) = (op (op x0 x0) (op x0 x0)))).trans ((e17 x0) : (op (op x0 x0) (op x0 x0)) = (op x0 x0)))
  have e81 : ∀ (x0 x1 : M), (op (op (d3 (op x0 x0)) x1) x1) = (d2 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op h x1) x1)) (e72 (op x0 x0) x0).symm) : (op (op (d3 (op x0 x0)) x1) x1) = (op (op (op (op x0 x0) (op x0 x0)) x1) x1)).trans ((e21 x0 (op x0 x0) x1) : (op (op (op (op x0 x0) (op x0 x0)) x1) x1) = (d1 x1 (op x0 x0)))).trans ((e61 x1 x0) : (d1 x1 (op x0 x0)) = (d2 x1)))
  have e85 : ∀ (x0 : M), (d1 (d3 x0) (d3 x0)) = (op x0 (d3 x0)) := fun x0 => (((e74 (d3 x0)).symm : (d1 (d3 x0) (d3 x0)) = (op (d2 (d3 x0)) (d3 x0))).trans ((congrArg (fun (h : M) => (op h (d3 x0))) (e65 x0)) : (op (d2 (d3 x0)) (d3 x0)) = (op x0 (d3 x0))))
  have e86 : ∀ (x0 : M), (op (op x0 (d3 x0)) (d3 x0)) = (d3 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (d3 x0))) (e85 x0).symm) : (op (op x0 (d3 x0)) (d3 x0)) = (op (d1 (d3 x0) (d3 x0)) (d3 x0))).trans ((e14 (d3 x0) (d3 x0)) : (op (d1 (d3 x0) (d3 x0)) (d3 x0)) = (d3 x0)))
  have e88 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x1) = (d2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e76 x0).symm) : (op (op (op x0 x0) x1) x1) = (op (op (d3 (op x0 x0)) x1) x1)).trans ((e81 x0 x1) : (op (op (d3 (op x0 x0)) x1) x1) = (d2 x1)))
  have e89 : ∀ (x0 x1 : M), (d1 (d2 x0) x0) = (op (op x1 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e88 x1 x0).symm) : (d1 (d2 x0) x0) = (d1 (op (op (op x1 x1) x0) x0) x0)).trans ((e15 (op (op x1 x1) x0) x0) : (d1 (op (op (op x1 x1) x0) x0) x0) = (op (op x1 x1) x0)))
  have e91 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => (((((((e76 x0).symm : (op x0 x0) = (d3 (op x0 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e76 x0).symm) : (d3 (op x0 x0)) = (d3 (d3 (op x0 x0))))).trans ((congrArg (fun (h : M) => (d3 h)) (e72 (op x0 x0) x1).symm) : (d3 (d3 (op x0 x0))) = (d3 (op (op x0 x0) (op x1 x1))))).trans ((e72 (op (op x0 x0) (op x1 x1)) x1).symm : (d3 (op (op x0 x0) (op x1 x1))) = (op (op (op x0 x0) (op x1 x1)) (op x1 x1)))).trans ((e88 x0 (op x1 x1)) : (op (op (op x0 x0) (op x1 x1)) (op x1 x1)) = (d2 (op x1 x1)))).trans ((e67 x1) : (d2 (op x1 x1)) = (op x1 x1)))
  have e94 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (d1 (d2 x1) x1) x1) := fun x0 x1 => (((e15 (op x0 x0) x1).symm : (op x0 x0) = (d1 (op (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e89 x1 x0).symm) : (d1 (op (op x0 x0) x1) x1) = (d1 (d1 (d2 x1) x1) x1)))
  have e98 : ∀ (x0 x1 : M), (d1 (d1 (d1 (d2 x0) x0) x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e94 x1 x0).symm) : (d1 (d1 (d1 (d2 x0) x0) x0) x1) = (d1 (op x1 x1) x1)).trans ((e15 x1 x1) : (d1 (op x1 x1) x1) = x1))
  have e105 : ∀ (x0 x1 : M), (op x0 (d1 (d1 (d2 x1) x1) x1)) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e94 x0 x1).symm) : (op x0 (d1 (d1 (d2 x1) x1) x1)) = (op x0 (op x0 x0))).trans ((e72 x0 x0) : (op x0 (op x0 x0)) = (d3 x0)))
  have e145 : ∀ (x0 x1 : M), (d3 (d3 (op (op x0 x0) x1))) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (d3 h)) (e105 (op (op x0 x0) x1) x0).symm) : (d3 (d3 (op (op x0 x0) x1))) = (d3 (op (op (op x0 x0) x1) (d1 (d1 (d2 x0) x0) x0)))).trans ((e105 (op (op (op x0 x0) x1) (d1 (d1 (d2 x0) x0) x0)) x0).symm : (d3 (op (op (op x0 x0) x1) (d1 (d1 (d2 x0) x0) x0))) = (op (op (op (op x0 x0) x1) (d1 (d1 (d2 x0) x0) x0)) (d1 (d1 (d2 x0) x0) x0)))).trans ((e21 x0 x1 (d1 (d1 (d2 x0) x0) x0)) : (op (op (op (op x0 x0) x1) (d1 (d1 (d2 x0) x0) x0)) (d1 (d1 (d2 x0) x0) x0)) = (d1 (d1 (d1 (d2 x0) x0) x0) x1))).trans ((e98 x0 x1) : (d1 (d1 (d1 (d2 x0) x0) x0) x1) = x1))
  have e159 : ∀ (x0 x2 : M), (d3 (op (op x0 x0) (d3 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d3 (op (op x0 x0) h)), (e145 x0 h)⟩) (d3 (op (op x0 x0) (d3 x2))) x2 (e145 x0 (d3 x2))
  obtain ⟨d4, e160⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d3 (op (op x0 x0) x0)) := ⟨fun x0 => (d3 (op (op x0 x0) x0)), fun x0 => rfl⟩
  have e162 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e160 x0)) : (d3 (d4 x0)) = (d3 (d3 (op (op x0 x0) x0)))).trans ((e145 x0 x0) : (d3 (d3 (op (op x0 x0) x0))) = x0))
  have e163 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e160 (d3 x0)) : (d4 (d3 x0)) = (d3 (op (op (d3 x0) (d3 x0)) (d3 x0)))).trans ((e159 (d3 x0) x0) : (d3 (op (op (d3 x0) (d3 x0)) (d3 x0))) = x0))
  have e164 : ∀ (x0 x1 : M), (d3 (op (op x0 x0) (d3 x1))) = x1 := fun x0 x1 => ((e159 x0 x1) : (d3 (op (op x0 x0) (d3 x1))) = x1)
  have e165 : ∀ (x0 x2 : M), (op (op x0 x0) (d3 (d3 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 (d3 h))) (fun (h : M) => ⟨(op (op x0 x0) h), (e145 x0 h)⟩) (op (op x0 x0) (d3 (d3 x2))) x2 (e145 x0 (d3 (d3 x2)))
  obtain ⟨d5, e166⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e167 : ∀ (x0 : M), (d1 (d2 x0) x0) = (d5 x0) := fun x0 => (((e89 x0 x0) : (d1 (d2 x0) x0) = (op (op x0 x0) x0)).trans ((e166 x0).symm : (op (op x0 x0) x0) = (d5 x0)))
  have e169 : ∀ (x0 : M), (d5 (d3 (d3 x0))) = x0 := fun x0 => (((e166 (d3 (d3 x0))) : (d5 (d3 (d3 x0))) = (op (op (d3 (d3 x0)) (d3 (d3 x0))) (d3 (d3 x0)))).trans ((e165 (d3 (d3 x0)) x0) : (op (op (d3 (d3 x0)) (d3 (d3 x0))) (d3 (d3 x0))) = x0))
  have e186 : ∀ (x0 : M), (d2 x0) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e162 x0).symm) : (d2 x0) = (d2 (d3 (d4 x0)))).trans ((e65 (d4 x0)) : (d2 (d3 (d4 x0))) = (d4 x0)))
  have e208 : ∀ (x0 : M), (d5 (d3 x0)) = (d4 x0) := fun x0 => (((congrArg (fun (h : M) => (d5 (d3 h))) (e162 x0).symm) : (d5 (d3 x0)) = (d5 (d3 (d3 (d4 x0))))).trans ((e169 (d4 x0)) : (d5 (d3 (d3 (d4 x0)))) = (d4 x0)))
  have e221 : ∀ (x0 : M), (d1 x0 (d3 x0)) = x0 := fun x0 => ((((((e21 x0 (d3 x0) x0).symm : (d1 x0 (d3 x0)) = (op (op (op (op x0 x0) (d3 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x0) (d3 x0)) x0) h)) (e164 x0 x0).symm) : (op (op (op (op x0 x0) (d3 x0)) x0) x0) = (op (op (op (op x0 x0) (d3 x0)) x0) (d3 (op (op x0 x0) (d3 x0)))))).trans ((congrArg (fun (h : M) => (op (op (op (op x0 x0) (d3 x0)) h) (d3 (op (op x0 x0) (d3 x0))))) (e164 x0 x0).symm) : (op (op (op (op x0 x0) (d3 x0)) x0) (d3 (op (op x0 x0) (d3 x0)))) = (op (op (op (op x0 x0) (d3 x0)) (d3 (op (op x0 x0) (d3 x0)))) (d3 (op (op x0 x0) (d3 x0)))))).trans ((e86 (op (op x0 x0) (d3 x0))) : (op (op (op (op x0 x0) (d3 x0)) (d3 (op (op x0 x0) (d3 x0)))) (d3 (op (op x0 x0) (d3 x0)))) = (d3 (op (op x0 x0) (d3 x0))))).trans ((e164 x0 x0) : (d3 (op (op x0 x0) (d3 x0))) = x0))
  have e256 : ∀ (x0 : M), (d1 (d4 x0) x0) = (d5 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e186 x0).symm) : (d1 (d4 x0) x0) = (d1 (d2 x0) x0)).trans ((e167 x0) : (d1 (d2 x0) x0) = (d5 x0)))
  have e258 : ∀ (x0 : M), (d4 x0) = x0 := fun x0 => (((((e208 x0).symm : (d4 x0) = (d5 (d3 x0))).trans ((e256 (d3 x0)).symm : (d5 (d3 x0)) = (d1 (d4 (d3 x0)) (d3 x0)))).trans ((congrArg (fun (h : M) => (d1 h (d3 x0))) (e163 x0)) : (d1 (d4 (d3 x0)) (d3 x0)) = (d1 x0 (d3 x0)))).trans ((e221 x0) : (d1 x0 (d3 x0)) = x0))
  have e260 : ∀ (x0 : M), (d3 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e258 x0).symm) : (d3 x0) = (d3 (d4 x0))).trans ((e162 x0) : (d3 (d4 x0)) = x0))
  have e262 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 x0 h)) (e260 x0).symm) : (d1 x0 x0) = (d1 x0 (d3 x0))).trans ((e221 x0) : (d1 x0 (d3 x0)) = x0))
  have e263 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e262 x0).symm) : (op x0 x0) = (op (d1 x0 x0) x0)).trans ((e14 x0 x0) : (op (d1 x0 x0) x0) = x0))
  have e264 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e263 x0).symm : x0 = (op x0 x0)).trans ((e91 x0 x1) : (op x0 x0) = (op x1 x1))).trans ((e263 x1) : (op x1 x1) = x1))
  intro ua ub
  exact (e264 ua ua).symm.trans (e264 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x2) x0) x0) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
