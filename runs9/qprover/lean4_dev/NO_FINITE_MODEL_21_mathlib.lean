import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x0 x1) (op x1 (op x2 x3))) x0)) (op x2 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x0 x1) (op x1 (op x2 x3))) x0)) (op x2 x1)) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x0) (op x0 (op x2 x3))) x1)) (op x2 x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op (op (op x1 x0) (op x0 (op x2 x3))) x1)) (op x2 x0)) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op (op x4 (op x2 x0)) x0) (op x0 (op x2 x3))) (op x4 (op x2 x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x2 x0))) (fun (h : M) => ⟨(op x0 (op (op (op h x0) (op x0 (op x2 x3))) h)), (e2 x0 h x2 x3)⟩) (op x0 (op (op (op (op x4 (op x2 x0)) x0) (op x0 (op x2 x3))) (op x4 (op x2 x0)))) x4 (e2 x0 (op x4 (op x2 x0)) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x1 (op (op (op x0 x1) (op x1 (op x2 x0))) x0)) := ⟨fun x0 x1 x2 => (op x1 (op (op (op x0 x1) (op x1 (op x2 x0))) x0)), fun x0 x1 x2 => rfl⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x1))) (e4 x0 x1 x2)) : (op (d1 x0 x1 x2) (op x2 x1)) = (op (op x1 (op (op (op x0 x1) (op x1 (op x2 x0))) x0)) (op x2 x1))).trans ((e2 x1 x0 x2 x0) : (op (op x1 (op (op (op x0 x1) (op x1 (op x2 x0))) x0)) (op x2 x1)) = x0))
  have e7 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x2)) x2 x1) = x0 := fun x0 x1 x2 => (((e4 (op x0 (op x1 x2)) x2 x1) : (d1 (op x0 (op x1 x2)) x2 x1) = (op x2 (op (op (op (op x0 (op x1 x2)) x2) (op x2 (op x1 (op x0 (op x1 x2))))) (op x0 (op x1 x2))))).trans ((e3 x2 x1 (op x0 (op x1 x2)) x0) : (op x2 (op (op (op (op x0 (op x1 x2)) x2) (op x2 (op x1 (op x0 (op x1 x2))))) (op x0 (op x1 x2)))) = x0))
  have e9 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op x0 x4) (op x2 x0)) x0) (op x0 (op x2 x3))) (op (op x0 x4) (op x2 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op x0 h) (op x2 x0))) (fun (h : M) => ⟨(op (op (op h x0) (op x0 (op x2 x3))) h), (e2 x0 h x2 x3)⟩) (op (op (op (op (op x0 x4) (op x2 x0)) x0) (op x0 (op x2 x3))) (op (op x0 x4) (op x2 x0))) x4 (e2 x0 (op (op x0 x4) (op x2 x0)) x2 x3)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op (op x0 x1) (op x1 (op x2 x0))) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 x1) (op x1 (op x2 x0))) x0), fun x0 x1 x2 => rfl⟩
  have e12 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 x0))) (e10 x1 x0 x2)) : (op (op x0 (d2 x1 x0 x2)) (op x2 x0)) = (op (op x0 (op (op (op x1 x0) (op x0 (op x2 x1))) x1)) (op x2 x0))).trans ((e2 x0 x1 x2 x1) : (op (op x0 (op (op (op x1 x0) (op x0 (op x2 x1))) x1)) (op x2 x0)) = x1))
  have e13 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) (op x2 x0)) x0 x2) = x1 := fun x0 x1 x2 => (((e10 (op (op x0 x1) (op x2 x0)) x0 x2) : (d2 (op (op x0 x1) (op x2 x0)) x0 x2) = (op (op (op (op (op x0 x1) (op x2 x0)) x0) (op x0 (op x2 (op (op x0 x1) (op x2 x0))))) (op (op x0 x1) (op x2 x0)))).trans ((e9 x0 x2 (op (op x0 x1) (op x2 x0)) x1) : (op (op (op (op (op x0 x1) (op x2 x0)) x0) (op x0 (op x2 (op (op x0 x1) (op x2 x0))))) (op (op x0 x1) (op x2 x0))) = x1))
  have e23 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 (op x1 x2) (d1 x3 x2 x1)) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d1 x0 (op x1 x2) (d1 x3 x2 x1)) h)) (e6 x3 x2 x1).symm) : (op (d1 x0 (op x1 x2) (d1 x3 x2 x1)) x3) = (op (d1 x0 (op x1 x2) (d1 x3 x2 x1)) (op (d1 x3 x2 x1) (op x1 x2)))).trans ((e6 x0 (op x1 x2) (d1 x3 x2 x1)) : (op (d1 x0 (op x1 x2) (d1 x3 x2 x1)) (op (d1 x3 x2 x1) (op x1 x2))) = x0))
  have e38 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x0 x2)) = (d1 x1 x0 x2) := fun x0 x1 x2 => (((e7 (op x0 (d2 x1 x0 x2)) x2 x0).symm : (op x0 (d2 x1 x0 x2)) = (d1 (op (op x0 (d2 x1 x0 x2)) (op x2 x0)) x0 x2)).trans ((congrArg (fun (h : M) => (d1 h x0 x2)) (e12 x0 x1 x2)) : (d1 (op (op x0 (d2 x1 x0 x2)) (op x2 x0)) x0 x2) = (d1 x1 x0 x2)))
  have e41 : ∀ (x0 x2 x3 : M), (op (op x0 (d2 x3 x0 x2)) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 h x0 x2)) (fun (h : M) => ⟨(op (op x0 h) (op x2 x0)), (e13 x0 h x2)⟩) (op (op x0 (d2 x3 x0 x2)) (op x2 x0)) x3 (e13 x0 (d2 x3 x0 x2) x2)
  obtain ⟨d3, e42⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op x1 x0) (op x2 x1)) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op x2 x1)), fun x0 x1 x2 => rfl⟩
  have e43 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (d3 x1 x0 x2) := fun x0 x1 x2 => ((e42 x1 x0 x2).symm : (op (op x0 x1) (op x2 x0)) = (d3 x1 x0 x2))
  have e45 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e42 (d2 x0 x1 x2) x1 x2) : (d3 (d2 x0 x1 x2) x1 x2) = (op (op x1 (d2 x0 x1 x2)) (op x2 x1))).trans ((e41 x1 x2 x0) : (op (op x1 (d2 x0 x1 x2)) (op x2 x1)) = x0))
  have e46 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x1 (op x2 x3))) x0) = (d2 x0 x1 x2) := fun x0 x1 x2 x3 => (((e13 x1 (op (op (op x0 x1) (op x1 (op x2 x3))) x0) x2).symm : (op (op (op x0 x1) (op x1 (op x2 x3))) x0) = (d2 (op (op x1 (op (op (op x0 x1) (op x1 (op x2 x3))) x0)) (op x2 x1)) x1 x2)).trans ((congrArg (fun (h : M) => (d2 h x1 x2)) (e2 x1 x0 x2 x3)) : (d2 (op (op x1 (op (op (op x0 x1) (op x1 (op x2 x3))) x0)) (op x2 x1)) x1 x2) = (d2 x0 x1 x2)))
  have e93 : ∀ (x1 x2 x3 x4 : M), (d1 (op x4 x3) (op x1 x2) (d1 x3 x2 x1)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x3)) (fun (h : M) => ⟨(d1 h (op x1 x2) (d1 x3 x2 x1)), (e23 h x1 x2 x3)⟩) (d1 (op x4 x3) (op x1 x2) (d1 x3 x2 x1)) x4 (e23 (op x4 x3) x1 x2 x3)
  obtain ⟨d4, e94⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (op x0 x0) (d1 x1 x0 x0)) := ⟨fun x0 x1 => (d1 x0 (op x0 x0) (d1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e96 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e94 x0 x1)) : (op (d4 x0 x1) x1) = (op (d1 x0 (op x0 x0) (d1 x1 x0 x0)) x1)).trans ((e23 x0 x0 x0 x1) : (op (d1 x0 (op x0 x0) (d1 x1 x0 x0)) x1) = x0))
  have e97 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = x0 := fun x0 x1 => (((e94 (op x0 x1) x1) : (d4 (op x0 x1) x1) = (d1 (op x0 x1) (op (op x0 x1) (op x0 x1)) (d1 x1 (op x0 x1) (op x0 x1)))).trans ((e93 (op x0 x1) (op x0 x1) x1 x0) : (d1 (op x0 x1) (op (op x0 x1) (op x0 x1)) (d1 x1 (op x0 x1) (op x0 x1))) = x0))
  have e112 : ∀ (x0 x1 x2 : M), (d4 x0 (op x1 x2)) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((e7 (d4 x0 (op x1 x2)) x1 x2).symm : (d4 x0 (op x1 x2)) = (d1 (op (d4 x0 (op x1 x2)) (op x1 x2)) x2 x1)).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e96 x0 (op x1 x2))) : (d1 (op (d4 x0 (op x1 x2)) (op x1 x2)) x2 x1) = (d1 x0 x2 x1)))
  have e123 : ∀ (x0 x1 x2 : M), (d4 (d1 x0 x1 x2) (d2 x0 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (d2 x0 x1 x2))) (e38 x1 x0 x2).symm) : (d4 (d1 x0 x1 x2) (d2 x0 x1 x2)) = (d4 (op x1 (d2 x0 x1 x2)) (d2 x0 x1 x2))).trans ((e97 x1 (d2 x0 x1 x2)) : (d4 (op x1 (d2 x0 x1 x2)) (d2 x0 x1 x2)) = x1))
  have e150 : ∀ (x0 x1 x2 : M), (d4 x0 (d2 (op x0 (op x1 x2)) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (d2 (op x0 (op x1 x2)) x2 x1))) (e7 x0 x1 x2).symm) : (d4 x0 (d2 (op x0 (op x1 x2)) x2 x1)) = (d4 (d1 (op x0 (op x1 x2)) x2 x1) (d2 (op x0 (op x1 x2)) x2 x1))).trans ((e123 (op x0 (op x1 x2)) x2 x1) : (d4 (d1 (op x0 (op x1 x2)) x2 x1) (d2 (op x0 (op x1 x2)) x2 x1)) = x2))
  have e154 : ∀ (x0 x1 x3 : M), (d2 (op x0 (op x1 (d4 x0 x3))) (d4 x0 x3) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d2 (op x0 (op x1 h)) h x1), (e150 x0 x1 h)⟩) (d2 (op x0 (op x1 (d4 x0 x3))) (d4 x0 x3) x1) x3 (e150 x0 x1 (d4 x0 x3))
  obtain ⟨d5, e155⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d2 (op x1 (op x0 x0)) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 (op x0 x0)) x0 x0), fun x0 x1 => rfl⟩
  have e157 : ∀ (x0 x1 : M), (d4 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e155 x1 x0)) : (d4 x0 (d5 x1 x0)) = (d4 x0 (d2 (op x0 (op x1 x1)) x1 x1))).trans ((e150 x0 x1 x1) : (d4 x0 (d2 (op x0 (op x1 x1)) x1 x1)) = x1))
  have e158 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e155 (d4 x0 x1) x0) : (d5 (d4 x0 x1) x0) = (d2 (op x0 (op (d4 x0 x1) (d4 x0 x1))) (d4 x0 x1) (d4 x0 x1))).trans ((e154 x0 (d4 x0 x1) x1) : (d2 (op x0 (op (d4 x0 x1) (d4 x0 x1))) (d4 x0 x1) (d4 x0 x1)) = x1))
  have e170 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e157 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d4 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e96 x1 (d5 x0 x1)) : (op (d4 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e174 : ∀ (x0 x1 : M), (d5 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x0 x1))) (e97 x0 x1).symm) : (d5 x0 (op x0 x1)) = (d5 (d4 (op x0 x1) x1) (op x0 x1))).trans ((e158 (op x0 x1) x1) : (d5 (d4 (op x0 x1) x1) (op x0 x1)) = x1))
  have e175 : ∀ (x0 x1 x2 : M), (d5 (d1 x0 x1 x2) x0) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x0)) (e112 x0 x2 x1).symm) : (d5 (d1 x0 x1 x2) x0) = (d5 (d4 x0 (op x2 x1)) x0)).trans ((e158 x0 (op x2 x1)) : (d5 (d4 x0 (op x2 x1)) x0) = (op x2 x1)))
  have e192 : ∀ (x0 x1 x2 : M), (d5 (op x0 x1) (d3 x1 x0 x2)) = (op x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 (op x0 x1) h)) (e43 x0 x1 x2).symm) : (d5 (op x0 x1) (d3 x1 x0 x2)) = (d5 (op x0 x1) (op (op x0 x1) (op x2 x0)))).trans ((e174 (op x0 x1) (op x2 x0)) : (d5 (op x0 x1) (op (op x0 x1) (op x2 x0))) = (op x2 x0)))
  have e988 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 x2) = (op (op (op x0 x1) (op x1 x3)) x0) := fun x0 x1 x2 x3 => (((e46 x0 x1 x2 (d5 x2 x3)).symm : (d2 x0 x1 x2) = (op (op (op x0 x1) (op x1 (op x2 (d5 x2 x3)))) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 x1) (op x1 h)) x0)) (e170 x2 x3)) : (op (op (op x0 x1) (op x1 (op x2 (d5 x2 x3)))) x0) = (op (op (op x0 x1) (op x1 x3)) x0)))
  have e1083 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 x2) = (d2 x0 x1 x3) := fun x0 x1 x2 x3 => (((e46 x0 x1 x2 x0).symm : (d2 x0 x1 x2) = (op (op (op x0 x1) (op x1 (op x2 x0))) x0)).trans ((e988 x0 x1 x3 (op x2 x0)).symm : (op (op (op x0 x1) (op x1 (op x2 x0))) x0) = (d2 x0 x1 x3)))
  have e1095 : ∀ (x0 x1 x2 x3 : M), (d3 (d2 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d3 h x1 x3)) (e1083 x0 x1 x3 x2).symm) : (d3 (d2 x0 x1 x2) x1 x3) = (d3 (d2 x0 x1 x3) x1 x3)).trans ((e45 x0 x1 x3) : (d3 (d2 x0 x1 x3) x1 x3) = x0))
  have e1134 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((((e175 x0 x1 x0).symm : (op x0 x1) = (d5 (d1 x0 x1 x0) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e38 x1 x0 x0).symm) : (d5 (d1 x0 x1 x0) x0) = (d5 (op x1 (d2 x0 x1 x0)) x0))).trans ((congrArg (fun (h : M) => (d5 (op x1 (d2 x0 x1 x0)) h)) (e1095 x0 x1 x0 x2).symm) : (d5 (op x1 (d2 x0 x1 x0)) x0) = (d5 (op x1 (d2 x0 x1 x0)) (d3 (d2 x0 x1 x0) x1 x2)))).trans ((e192 x1 (d2 x0 x1 x0) x2) : (d5 (op x1 (d2 x0 x1 x0)) (d3 (d2 x0 x1 x0) x1 x2)) = (op x2 x1)))
  have e1141 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = x3 := fun x0 x1 x2 x3 => (((e1134 (d1 x3 x2 x1) (op x1 x2) x0).symm : (op x0 (op x1 x2)) = (op (d1 x3 x2 x1) (op x1 x2))).trans ((e6 x3 x2 x1) : (op (d1 x3 x2 x1) (op x1 x2)) = x3))
  intro ua ub
  exact (e1141 ua ua ua ua).symm.trans (e1141 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x0 x1) (op x1 (op x2 x3))) x0)) (op x2 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
