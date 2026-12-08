import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x0) (op x0 (op x2 x3))) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x0) (op x0 (op x2 x3))) x0) x1) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x1 (op x2 x3))) x1) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x1) (op x1 (op x2 x3))) x1) x0) x0) = x1)
  have e7 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op x0 (op x4 x0)) (op (op x4 x0) (op x2 x3))) (op x4 x0)) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) (op h (op x2 x3))) h) x0), (e4 x0 h x2 x3)⟩) (op (op (op (op x0 (op x4 x0)) (op (op x4 x0) (op x2 x3))) (op x4 x0)) x0) x4 (e4 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) (op x0 (op x0 x0))) x0) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x0 (op x0 x0))) x0) x1), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) (op x0 (op x0 x0))) x0) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op (op (op x1 x0) (op x0 (op x0 x0))) x0) x1) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) (op x0 x1)) x1)).trans ((e7 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) (op x0 x1)) x1) = x0))
  have e13 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op (op x4 x0) x0)) (op (op (op x4 x0) x0) (op x2 x3))) (op (op x4 x0) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 h) (op h (op x2 x3))) h), (e4 x0 h x2 x3)⟩) (op (op (op x0 (op (op x4 x0) x0)) (op (op (op x4 x0) x0) (op x2 x3))) (op (op x4 x0) x0)) x4 (e4 x0 (op (op x4 x0) x0) x2 x3)
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) (op x0 (op x0 x0))) x0) := ⟨fun x0 x1 => (op (op (op x1 x0) (op x0 (op x0 x0))) x0), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e14 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op x1 x0) (op x0 (op x0 x0))) x0) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op (op (op x1 x0) (op x0 (op x0 x0))) x0) x1) x1) = x0))
  have e17 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e14 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op (op x0 x1) x1) (op (op x0 x1) x1)))) (op (op x0 x1) x1))).trans ((e13 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op (op x0 x1) x1) (op (op x0 x1) x1)))) (op (op x0 x1) x1)) = x0))
  have e20 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x1 x2)) x1) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) (op x1 h)) x1) x0) x0)) (e4 x0 x2 x0 x0).symm) : (op (op (op (op (op x0 x1) (op x1 x2)) x1) x0) x0) = (op (op (op (op (op x0 x1) (op x1 (op (op (op (op (op x0 x2) (op x2 (op x0 x0))) x2) x0) x0))) x1) x0) x0)).trans ((e4 x0 x1 (op (op (op (op x0 x2) (op x2 (op x0 x0))) x2) x0) x0) : (op (op (op (op (op x0 x1) (op x1 (op (op (op (op (op x0 x2) (op x2 (op x0 x0))) x2) x0) x0))) x1) x0) x0) = x1))
  have e31 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e11 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e16 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e35 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e10 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e17 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e53 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e31 x0 x1).symm) : (d1 (d1 x0 x1) x1) = (d1 (op (d2 x0 x1) x1) x1)).trans ((e11 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) x1) x1) = (d2 x0 x1)))
  have e69 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 x2)) x1) = (d2 x1 x0) := fun x0 x1 x2 => ((((e11 (op (op (op x0 x1) (op x1 x2)) x1) x0).symm : (op (op (op x0 x1) (op x1 x2)) x1) = (d1 (op (op (op (op x0 x1) (op x1 x2)) x1) x0) x0)).trans ((e35 (op (op (op (op x0 x1) (op x1 x2)) x1) x0) x0).symm : (d1 (op (op (op (op x0 x1) (op x1 x2)) x1) x0) x0) = (d2 (op (op (op (op (op x0 x1) (op x1 x2)) x1) x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e20 x0 x1 x2)) : (d2 (op (op (op (op (op x0 x1) (op x1 x2)) x1) x0) x0) x0) = (d2 x1 x0)))
  have e71 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (d2 x1 (d1 x0 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e10 x0 x1).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (d1 x0 x1) x1) (op x1 x2)) x1)).trans ((e69 (d1 x0 x1) x1 x2) : (op (op (op (d1 x0 x1) x1) (op x1 x2)) x1) = (d2 x1 (d1 x0 x1))))
  have e79 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (d1 x1 (op x0 x2)) x0)) = (op x1 x0) := fun x0 x1 x2 => (((e71 (d1 x1 (op x0 x2)) x0 x2).symm : (d2 x0 (d1 (d1 x1 (op x0 x2)) x0)) = (op (op (d1 x1 (op x0 x2)) (op x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e10 x1 (op x0 x2))) : (op (op (d1 x1 (op x0 x2)) (op x0 x2)) x0) = (op x1 x0)))
  have e81 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d2 x1 (d1 x0 x1)) x1) := fun x0 x1 x2 => (((e11 (op x0 (op x1 x2)) x1).symm : (op x0 (op x1 x2)) = (d1 (op (op x0 (op x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e71 x0 x1 x2)) : (d1 (op (op x0 (op x1 x2)) x1) x1) = (d1 (d2 x1 (d1 x0 x1)) x1)))
  have e104 : ∀ (x0 x1 x2 : M), (d1 (d1 (d2 x0 (d1 x1 x0)) x0) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x2))) (e81 x1 x0 x2).symm) : (d1 (d1 (d2 x0 (d1 x1 x0)) x0) (op x0 x2)) = (d1 (op x1 (op x0 x2)) (op x0 x2))).trans ((e11 x1 (op x0 x2)) : (d1 (op x1 (op x0 x2)) (op x0 x2)) = x1))
  have e113 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 (op x1 x2)) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => ((((e81 (d1 x0 (op x1 x2)) x1 x3) : (op (d1 x0 (op x1 x2)) (op x1 x3)) = (d1 (d2 x1 (d1 (d1 x0 (op x1 x2)) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e79 x1 x0 x2)) : (d1 (d2 x1 (d1 (d1 x0 (op x1 x2)) x1)) x1) = (d1 (op x0 x1) x1))).trans ((e11 x0 x1) : (d1 (op x0 x1) x1) = x0))
  have e116 : ∀ (x1 x2 x3 x4 : M), (d1 (op x4 (op x1 x3)) (op x1 x2)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x1 x3))) (fun (h : M) => ⟨(d1 h (op x1 x2)), (e113 h x1 x2 x3)⟩) (d1 (op x4 (op x1 x3)) (op x1 x2)) x4 (e113 (op x4 (op x1 x3)) x1 x2 x3)
  have e117 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x1 x2)) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => ((e116 x1 x3 x2 x0) : (d1 (op x0 (op x1 x2)) (op x1 x3)) = x0)
  have e118 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1) (op (d1 x1 x2) x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d1 x0 h) (op (d1 x1 x2) x3))) (e10 x1 x2).symm) : (op (d1 x0 x1) (op (d1 x1 x2) x3)) = (op (d1 x0 (op (d1 x1 x2) x2)) (op (d1 x1 x2) x3))).trans ((e113 x0 (d1 x1 x2) x2 x3) : (op (d1 x0 (op (d1 x1 x2) x2)) (op (d1 x1 x2) x3)) = x0))
  have e143 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op (d1 x1 x2) x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 (op x0 (op (d1 x1 x2) x3)) h)) (e10 x1 x2).symm) : (d1 (op x0 (op (d1 x1 x2) x3)) x1) = (d1 (op x0 (op (d1 x1 x2) x3)) (op (d1 x1 x2) x2))).trans ((e117 x0 (d1 x1 x2) x3 x2) : (d1 (op x0 (op (d1 x1 x2) x3)) (op (d1 x1 x2) x2)) = x0))
  have e160 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (op (d1 x1 x2) x3)) = (d1 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h (op (d1 x1 x2) x3))) (e118 x0 x1 x2 x3).symm) : (d1 x0 (op (d1 x1 x2) x3)) = (d1 (op (d1 x0 x1) (op (d1 x1 x2) x3)) (op (d1 x1 x2) x3))).trans ((e11 (d1 x0 x1) (op (d1 x1 x2) x3)) : (d1 (op (d1 x0 x1) (op (d1 x1 x2) x3)) (op (d1 x1 x2) x3)) = (d1 x0 x1)))
  obtain ⟨d3, e220⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (d1 x1 x0) x0)) := ⟨fun x0 x1 => (op x0 (op (d1 x1 x0) x0)), fun x0 x1 => rfl⟩
  have e221 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e10 x1 x0).symm) : (op x0 x1) = (op x0 (op (d1 x1 x0) x0))).trans ((e220 x0 x1).symm : (op x0 (op (d1 x1 x0) x0)) = (d3 x0 x1)))
  have e222 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e220 x0 x1)) : (d1 (d3 x0 x1) x1) = (d1 (op x0 (op (d1 x1 x0) x0)) x1)).trans ((e143 x0 x1 x0 x0) : (d1 (op x0 (op (d1 x1 x0) x0)) x1) = x0))
  have e236 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e53 (d3 x0 x1) x1).symm : (d2 (d3 x0 x1) x1) = (d1 (d1 (d3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e222 x0 x1)) : (d1 (d1 (d3 x0 x1) x1) x1) = (d1 x0 x1)))
  have e281 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (d3 (d1 x1 x2) x3)) = (d1 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 x0 h)) (e221 (d1 x1 x2) x3).symm) : (d1 x0 (d3 (d1 x1 x2) x3)) = (d1 x0 (op (d1 x1 x2) x3))).trans ((e160 x0 x1 x2 x3) : (d1 x0 (op (d1 x1 x2) x3)) = (d1 x0 x1)))
  have e282 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d3 (d1 x1 x2) x3)) = (d2 x0 x1) := fun x0 x1 x2 x3 => (((((e53 x0 (d3 (d1 x1 x2) x3)).symm : (d2 x0 (d3 (d1 x1 x2) x3)) = (d1 (d1 x0 (d3 (d1 x1 x2) x3)) (d3 (d1 x1 x2) x3))).trans ((e281 (d1 x0 (d3 (d1 x1 x2) x3)) x1 x2 x3) : (d1 (d1 x0 (d3 (d1 x1 x2) x3)) (d3 (d1 x1 x2) x3)) = (d1 (d1 x0 (d3 (d1 x1 x2) x3)) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e281 x0 x1 x2 x3)) : (d1 (d1 x0 (d3 (d1 x1 x2) x3)) x1) = (d1 (d1 x0 x1) x1))).trans ((e53 x0 x1) : (d1 (d1 x0 x1) x1) = (d2 x0 x1)))
  have e337 : ∀ (x0 x1 x2 : M), (d1 (d1 (d2 x0 (d1 x1 x0)) x0) (d3 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d1 (d2 x0 (d1 x1 x0)) x0) h)) (e221 x0 x2).symm) : (d1 (d1 (d2 x0 (d1 x1 x0)) x0) (d3 x0 x2)) = (d1 (d1 (d2 x0 (d1 x1 x0)) x0) (op x0 x2))).trans ((e104 x0 x1 x2) : (d1 (d1 (d2 x0 (d1 x1 x0)) x0) (op x0 x2)) = x1))
  have e344 : ∀ (x0 x2 x3 : M), (d2 x0 (d1 (d1 (d1 x3 x0) (d3 x0 x2)) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 (d1 h x0) (d3 x0 x2))) (fun (h : M) => ⟨(d2 x0 (d1 h x0)), (e337 x0 h x2)⟩) (d2 x0 (d1 (d1 (d1 x3 x0) (d3 x0 x2)) x0)) x3 (e337 x0 (d1 (d1 x3 x0) (d3 x0 x2)) x2)
  have e345 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (d1 (d1 x1 x0) (d3 x0 x2)) x0)) = x1 := fun x0 x1 x2 => ((e344 x0 x2 x1) : (d2 x0 (d1 (d1 (d1 x1 x0) (d3 x0 x2)) x0)) = x1)
  obtain ⟨d5, e400⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (d1 x0 x1) (d3 x1 x0)) := ⟨fun x0 x1 => (d1 (d1 x0 x1) (d3 x1 x0)), fun x0 x1 => rfl⟩
  have e402 : ∀ (x0 x1 : M), (d2 x0 (d1 (d5 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 (d1 h x0))) (e400 x1 x0)) : (d2 x0 (d1 (d5 x1 x0) x0)) = (d2 x0 (d1 (d1 (d1 x1 x0) (d3 x0 x1)) x0))).trans ((e345 x0 x1 x1) : (d2 x0 (d1 (d1 (d1 x1 x0) (d3 x0 x1)) x0)) = x1))
  have e418 : ∀ (x0 x2 : M), (d1 (d5 (d2 x0 x2) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (d5 h x0) x0), (e402 x0 h)⟩) (d1 (d5 (d2 x0 x2) x0) x0) x2 (e402 x0 (d2 x0 x2))
  have e419 : ∀ (x0 x1 : M), (d1 (d5 (d2 x0 x1) x0) x0) = x1 := fun x0 x1 => ((e418 x0 x1) : (d1 (d5 (d2 x0 x1) x0) x0) = x1)
  have e467 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e419 x0 (d3 (d1 x0 x1) x2)).symm : (d3 (d1 x0 x1) x2) = (d1 (d5 (d2 x0 (d3 (d1 x0 x1) x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 (d5 h x0) x0)) (e282 x0 x0 x1 x2)) : (d1 (d5 (d2 x0 (d3 (d1 x0 x1) x2)) x0) x0) = (d1 (d5 (d2 x0 x0) x0) x0))).trans ((e419 x0 x0) : (d1 (d5 (d2 x0 x0) x0) x0) = x0))
  have e478 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e467 x0 x2 x1).symm) : (d1 x0 x1) = (d1 (d3 (d1 x0 x2) x1) x1)).trans ((e222 (d1 x0 x2) x1) : (d1 (d3 (d1 x0 x2) x1) x1) = (d1 x0 x2)))
  have e479 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 x0 x2) := fun x0 x1 x2 => (((e236 (d1 x0 x1) x2).symm : (d1 (d1 x0 x1) x2) = (d2 (d3 (d1 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e467 x0 x1 x2)) : (d2 (d3 (d1 x0 x1) x2) x2) = (d2 x0 x2)))
  have e568 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e479 x0 x0 x1).symm : (d2 x0 x1) = (d1 (d1 x0 x0) x1)).trans ((e478 (d1 x0 x0) x2 x1).symm : (d1 (d1 x0 x0) x1) = (d1 (d1 x0 x0) x2))).trans ((e479 x0 x0 x2) : (d1 (d1 x0 x0) x2) = (d2 x0 x2)))
  have e575 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => (((e568 x0 (d1 (d5 x2 x0) x0) x1).symm : (d2 x0 x1) = (d2 x0 (d1 (d5 x2 x0) x0))).trans ((e402 x0 x2) : (d2 x0 (d1 (d5 x2 x0) x0)) = x2))
  intro ua ub
  exact (e575 ua ua ua).symm.trans (e575 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x0) (op x0 (op x2 x3))) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
