import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op x2 x1) (op x1 x1))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op x2 x1) (op x1 x1))) x1)) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op (op x2 x0) (op x0 x0))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op (op x2 x0) (op x0 x0))) x0)) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) x3) (op (op x2 x0) (op x0 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op h (op (op x2 x0) (op x0 x0))) x0), (e2 x0 h x2)⟩) (op (op (op (op x0 x0) x3) (op (op x2 x0) (op x0 x0))) x0) x3 (e2 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op x0 x1) (op x1 x1))) x1) := ⟨fun x0 x1 => (op (op x0 (op (op x0 x1) (op x1 x1))) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e4 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op x1 (op (op x1 x0) (op x0 x0))) x0))).trans ((e2 x0 x1 x1) : (op (op x0 x0) (op (op x1 (op (op x1 x0) (op x0 x0))) x0)) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e4 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op (op (op x0 x0) x1) (op (op (op (op x0 x0) x1) x0) (op x0 x0))) x0)).trans ((e3 x0 (op (op x0 x0) x1) x1) : (op (op (op (op x0 x0) x1) (op (op (op (op x0 x0) x1) x0) (op x0 x0))) x0) = x1))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op (op x2 x0) (op x0 x0))) x0) = x1 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (op (op (op (op x0 x0) x1) (op (op x2 x0) (op x0 x0))) x0) = x1)
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op x0 x0) (op x3 x0)) (op (op x2 x0) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op h x0))) (fun (h : M) => ⟨(op h (op (op x2 x0) (op x0 x0))), (e2 x0 h x2)⟩) (op (op (op x0 x0) (op x3 x0)) (op (op x2 x0) (op x0 x0))) x3 (e2 x0 (op (op x0 x0) (op x3 x0)) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 x1) (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) (op x1 x1))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) (op x1 x1))) = (d2 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op x0 (op (op x0 x1) (op x1 x1))) = (d2 x0 x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) (op x1 x0)) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) (op x1 x0)) x0) : (d2 (op (op x0 x0) (op x1 x0)) x0) = (op (op (op x0 x0) (op x1 x0)) (op (op (op (op x0 x0) (op x1 x0)) x0) (op x0 x0)))).trans ((e9 x0 (op (op x0 x0) (op x1 x0)) x1) : (op (op (op x0 x0) (op x1 x0)) (op (op (op (op x0 x0) (op x1 x0)) x0) (op x0 x0))) = x1))
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x1) (op x0 x1)) := ⟨fun x0 x1 => (op (op x1 x1) (op x0 x1)), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = (d3 x1 x0) := fun x0 x1 => ((e25 x1 x0).symm : (op (op x0 x0) (op x1 x0)) = (d3 x1 x0))
  have e27 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e25 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 x1) (op x0 x1)) x1)).trans ((e13 x1 x0) : (d2 (op (op x1 x1) (op x0 x1)) x1) = x0))
  have e38 : ∀ (x0 x1 : M), (d1 (op (d3 x0 x0) x1) (op x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h x1) (op x0 x0))) (e26 x0 x0).symm) : (d1 (op (d3 x0 x0) x1) (op x0 x0)) = (d1 (op (op (op x0 x0) (op x0 x0)) x1) (op x0 x0))).trans ((e7 (op x0 x0) x1) : (d1 (op (op (op x0 x0) (op x0 x0)) x1) (op x0 x0)) = x1))
  have e43 : ∀ (x0 : M), (d3 (op (d3 x0 x0) x0) (op x0 x0)) = x0 := fun x0 => ((((((congrArg (fun (h : M) => (d3 (op h x0) (op x0 x0))) (e26 x0 x0).symm) : (d3 (op (d3 x0 x0) x0) (op x0 x0)) = (d3 (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0))).trans ((e26 (op x0 x0) (op (op (op x0 x0) (op x0 x0)) x0)).symm : (d3 (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0)) = (op (op (op x0 x0) (op x0 x0)) (op (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0))))).trans ((e11 (op (op x0 x0) (op x0 x0)) x0) : (op (op (op x0 x0) (op x0 x0)) (op (op (op (op x0 x0) (op x0 x0)) x0) (op x0 x0))) = (d2 (op (op x0 x0) (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e26 x0 x0)) : (d2 (op (op x0 x0) (op x0 x0)) x0) = (d2 (d3 x0 x0) x0))).trans ((e27 x0 x0) : (d2 (d3 x0 x0) x0) = x0))
  have e64 : ∀ (x0 : M), (op (d3 x0 x0) x0) = (d2 x0 (op x0 x0)) := fun x0 => (((e27 (op (d3 x0 x0) x0) (op x0 x0)).symm : (op (d3 x0 x0) x0) = (d2 (d3 (op (d3 x0 x0) x0) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e43 x0)) : (d2 (d3 (op (d3 x0 x0) x0) (op x0 x0)) (op x0 x0)) = (d2 x0 (op x0 x0))))
  have e70 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op x3 (op (op x2 x0) (op x0 x0))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h (op (op x2 x0) (op x0 x0))) x0)) (fun (h : M) => ⟨(op (op x0 x0) h), (e8 x0 h x2)⟩) (op (op x0 x0) (op (op x3 (op (op x2 x0) (op x0 x0))) x0)) x3 (e8 x0 (op (op x3 (op (op x2 x0) (op x0 x0))) x0) x2)
  have e71 : ∀ (x0 x1 x2 : M), (d3 (op x0 (op (op x1 x2) (op x2 x2))) x2) = x0 := fun x0 x1 x2 => (((e26 x2 (op x0 (op (op x1 x2) (op x2 x2)))).symm : (d3 (op x0 (op (op x1 x2) (op x2 x2))) x2) = (op (op x2 x2) (op (op x0 (op (op x1 x2) (op x2 x2))) x2))).trans ((e70 x2 x1 x0) : (op (op x2 x2) (op (op x0 (op (op x1 x2) (op x2 x2))) x2)) = x0))
  have e89 : ∀ (x1 x2 x3 : M), (op (d3 x3 x2) (op (op x1 x2) (op x2 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x2)) (fun (h : M) => ⟨(op h (op (op x1 x2) (op x2 x2))), (e71 h x1 x2)⟩) (op (d3 x3 x2) (op (op x1 x2) (op x2 x2))) x3 (e71 (d3 x3 x2) x1 x2)
  obtain ⟨d4, e90⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x0 (op (op x0 x1) (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op (op x0 x1) (op x1 x1))), fun x0 x1 => rfl⟩
  have e91 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 x0 x1) := fun x0 x1 => (((e11 x0 x1).symm : (d2 x0 x1) = (op x0 (op (op x0 x1) (op x1 x1)))).trans ((e90 x0 x1).symm : (op x0 (op (op x0 x1) (op x1 x1))) = (d4 x0 x1)))
  have e92 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e90 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op x0 (op (op x0 x1) (op x1 x1))) x1)).trans ((e71 x0 x0 x1) : (d3 (op x0 (op (op x0 x1) (op x1 x1))) x1) = x0))
  have e93 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e90 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (d3 x0 x1) (op (op (d3 x0 x1) x1) (op x1 x1)))).trans ((e89 (d3 x0 x1) x1 x0) : (op (d3 x0 x1) (op (op (d3 x0 x1) x1) (op x1 x1))) = x0))
  have e94 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) (op (op x2 x1) (op x1 x1))) = x0 := fun x0 x1 x2 => ((e89 x2 x1 x0) : (op (d3 x0 x1) (op (op x2 x1) (op x1 x1))) = x0)
  have e97 : ∀ (x0 x1 : M), (d3 (op x0 (d3 x1 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 h) x1)) (e26 x1 x1).symm) : (d3 (op x0 (d3 x1 x1)) x1) = (d3 (op x0 (op (op x1 x1) (op x1 x1))) x1)).trans ((e71 x0 x1 x1) : (d3 (op x0 (op (op x1 x1) (op x1 x1))) x1) = x0))
  have e107 : ∀ (x0 x1 x2 : M), (d3 (op x0 (op x1 (op x2 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op x0 (op h (op x2 x2))) x2)) (e8 x2 x1 x0).symm) : (d3 (op x0 (op x1 (op x2 x2))) x2) = (d3 (op x0 (op (op (op (op (op x2 x2) x1) (op (op x0 x2) (op x2 x2))) x2) (op x2 x2))) x2)).trans ((e71 x0 (op (op (op x2 x2) x1) (op (op x0 x2) (op x2 x2))) x2) : (d3 (op x0 (op (op (op (op (op x2 x2) x1) (op (op x0 x2) (op x2 x2))) x2) (op x2 x2))) x2) = x0))
  have e116 : ∀ (x0 x1 : M), (op (d3 x0 x1) (d3 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e26 x1 x1).symm) : (op (d3 x0 x1) (d3 x1 x1)) = (op (d3 x0 x1) (op (op x1 x1) (op x1 x1)))).trans ((e94 x0 x1 x1) : (op (d3 x0 x1) (op (op x1 x1) (op x1 x1))) = x0))
  have e134 : ∀ (x0 x1 : M), (op x0 (d3 x1 x1)) = (d4 x0 x1) := fun x0 x1 => (((e93 (op x0 (d3 x1 x1)) x1).symm : (op x0 (d3 x1 x1)) = (d4 (d3 (op x0 (d3 x1 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e97 x0 x1)) : (d4 (d3 (op x0 (d3 x1 x1)) x1) x1) = (d4 x0 x1)))
  have e142 : ∀ (x0 x1 : M), (d1 (op x0 x1) (d3 x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h x1) (d3 x0 x0))) (e116 x0 x0).symm) : (d1 (op x0 x1) (d3 x0 x0)) = (d1 (op (op (d3 x0 x0) (d3 x0 x0)) x1) (d3 x0 x0))).trans ((e7 (d3 x0 x0) x1) : (d1 (op (op (d3 x0 x0) (d3 x0 x0)) x1) (d3 x0 x0)) = x1))
  have e148 : ∀ (x0 : M), (d1 x0 (op x0 x0)) = (d3 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e116 x0 x0).symm) : (d1 x0 (op x0 x0)) = (d1 (op (d3 x0 x0) (d3 x0 x0)) (op x0 x0))).trans ((e38 x0 (d3 x0 x0)) : (d1 (op (d3 x0 x0) (d3 x0 x0)) (op x0 x0)) = (d3 x0 x0)))
  have e184 : ∀ (x0 : M), (d3 (op x0 x0) (op x0 x0)) = x0 := fun x0 => ((((e148 (op x0 x0)).symm : (d3 (op x0 x0) (op x0 x0)) = (d1 (op x0 x0) (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d1 (op x0 x0) h)) (e26 x0 x0)) : (d1 (op x0 x0) (op (op x0 x0) (op x0 x0))) = (d1 (op x0 x0) (d3 x0 x0)))).trans ((e142 x0 x0) : (d1 (op x0 x0) (d3 x0 x0)) = x0))
  have e189 : ∀ (x0 x1 : M), (d4 x0 (op x1 x1)) = (op x0 x1) := fun x0 x1 => (((e134 x0 (op x1 x1)).symm : (d4 x0 (op x1 x1)) = (op x0 (d3 (op x1 x1) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e184 x1)) : (op x0 (d3 (op x1 x1) (op x1 x1))) = (op x0 x1)))
  have e192 : ∀ (x0 x1 : M), (d3 (op x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x1 x1))) (e189 x0 x1).symm) : (d3 (op x0 x1) (op x1 x1)) = (d3 (d4 x0 (op x1 x1)) (op x1 x1))).trans ((e92 x0 (op x1 x1)) : (d3 (d4 x0 (op x1 x1)) (op x1 x1)) = x0))
  have e201 : ∀ (x0 : M), (d3 x0 x0) = x0 := fun x0 => ((((((e192 (d3 x0 x0) x0).symm : (d3 x0 x0) = (d3 (op (d3 x0 x0) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (d3 h (op x0 x0))) (e64 x0)) : (d3 (op (d3 x0 x0) x0) (op x0 x0)) = (d3 (d2 x0 (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h (op x0 x0))) (e91 x0 (op x0 x0))) : (d3 (d2 x0 (op x0 x0)) (op x0 x0)) = (d3 (d4 x0 (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d3 h (op x0 x0))) (e189 x0 x0)) : (d3 (d4 x0 (op x0 x0)) (op x0 x0)) = (d3 (op x0 x0) (op x0 x0)))).trans ((e192 x0 x0) : (d3 (op x0 x0) (op x0 x0)) = x0))
  have e208 : ∀ (x0 : M), (d4 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h x0)) (e201 x0).symm) : (d4 x0 x0) = (d4 (d3 x0 x0) x0)).trans ((e93 x0 x0) : (d4 (d3 x0 x0) x0) = x0))
  have e210 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((e201 (op x0 x0)).symm : (op x0 x0) = (d3 (op x0 x0) (op x0 x0))).trans ((e192 x0 x0) : (d3 (op x0 x0) (op x0 x0)) = x0))
  have e213 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1 x0))) (e210 x0).symm) : (op x0 (d1 x1 x0)) = (op (op x0 x0) (d1 x1 x0))).trans ((e6 x0 x1) : (op (op x0 x0) (d1 x1 x0)) = x1))
  have e219 : ∀ (x0 x1 : M), (op x0 x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e201 x1).symm) : (op x0 x1) = (op x0 (d3 x1 x1))).trans ((e134 x0 x1) : (op x0 (d3 x1 x1)) = (d4 x0 x1)))
  have e220 : ∀ (x0 x1 : M), (d4 x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((e219 x0 (d1 x1 x0)).symm : (d4 x0 (d1 x1 x0)) = (op x0 (d1 x1 x0))).trans ((e213 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  have e221 : ∀ (x0 x2 : M), (d1 (d4 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d1 h x0), (e220 x0 h)⟩) (d1 (d4 x0 x2) x0) x2 (e220 x0 (d4 x0 x2))
  have e222 : ∀ (x0 x1 : M), (d1 (d4 x0 x1) x0) = x1 := fun x0 x1 => ((e221 x0 x1) : (d1 (d4 x0 x1) x0) = x1)
  have e226 : ∀ (x0 x1 : M), (d1 x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 x0 x1))) (e93 x0 x1).symm) : (d1 x0 (d3 x0 x1)) = (d1 (d4 (d3 x0 x1) x1) (d3 x0 x1))).trans ((e222 (d3 x0 x1) x1) : (d1 (d4 (d3 x0 x1) x1) (d3 x0 x1)) = x1))
  have e272 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 (d4 x1 x2)) x2) = x0 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d3 h x2)) (e219 x0 (d4 x1 x2)).symm) : (d3 (d4 x0 (d4 x1 x2)) x2) = (d3 (op x0 (d4 x1 x2)) x2)).trans ((congrArg (fun (h : M) => (d3 (op x0 h) x2)) (e219 x1 x2).symm) : (d3 (op x0 (d4 x1 x2)) x2) = (d3 (op x0 (op x1 x2)) x2))).trans ((congrArg (fun (h : M) => (d3 (op x0 (op x1 h)) x2)) (e208 x2).symm) : (d3 (op x0 (op x1 x2)) x2) = (d3 (op x0 (op x1 (d4 x2 x2))) x2))).trans ((congrArg (fun (h : M) => (d3 (op x0 (op x1 h)) x2)) (e219 x2 x2).symm) : (d3 (op x0 (op x1 (d4 x2 x2))) x2) = (d3 (op x0 (op x1 (op x2 x2))) x2))).trans ((e107 x0 x1 x2) : (d3 (op x0 (op x1 (op x2 x2))) x2) = x0))
  have e279 : ∀ (x0 x1 : M), (d4 x0 x1) = x0 := fun x0 x1 => ((((e272 (d4 x0 x1) x0 x1).symm : (d4 x0 x1) = (d3 (d4 (d4 x0 x1) (d4 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e208 (d4 x0 x1))) : (d3 (d4 (d4 x0 x1) (d4 x0 x1)) x1) = (d3 (d4 x0 x1) x1))).trans ((e92 x0 x1) : (d3 (d4 x0 x1) x1) = x0))
  have e281 : ∀ (x0 x1 : M), (d4 x0 x1) = x1 := fun x0 x1 => ((((e222 x0 (d4 x0 x1)).symm : (d4 x0 x1) = (d1 (d4 x0 (d4 x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d1 (d4 x0 (d4 x0 x1)) h)) (e272 x0 x0 x1).symm) : (d1 (d4 x0 (d4 x0 x1)) x0) = (d1 (d4 x0 (d4 x0 x1)) (d3 (d4 x0 (d4 x0 x1)) x1)))).trans ((e226 (d4 x0 (d4 x0 x1)) x1) : (d1 (d4 x0 (d4 x0 x1)) (d3 (d4 x0 (d4 x0 x1)) x1)) = x1))
  have e310 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e279 x0 x1).symm : x0 = (d4 x0 x1)).trans ((e281 x0 x1) : (d4 x0 x1) = x1))
  intro ua ub
  exact (e310 ua ua).symm.trans (e310 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op x2 x1) (op x1 x1))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
