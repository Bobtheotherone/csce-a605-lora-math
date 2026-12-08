import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op (op x0 x2) x0)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op (op x0 x2) x0)) x1)) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op x3 x0) (op (op x0 x2) x0)) (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op (op h (op (op x0 x2) x0)) h)), (e2 x0 h x2)⟩) (op (op x0 x0) (op (op (op x3 x0) (op (op x0 x2) x0)) (op x3 x0))) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) x0)) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 x1) (op (op (op x0 x1) (op (op x1 (op x0 x1)) x1)) (op x0 x1)))).trans ((e3 x1 (op x0 x1) x0) : (op (op x1 x1) (op (op (op x0 x1) (op (op x1 (op x0 x1)) x1)) (op x0 x1))) = x0))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x0) x3) x0) (op (op x0 x2) x0)) (op (op (op x0 x0) x3) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) h) x0)) (fun (h : M) => ⟨(op (op h (op (op x0 x2) x0)) h), (e2 x0 h x2)⟩) (op (op (op (op (op x0 x0) x3) x0) (op (op x0 x2) x0)) (op (op (op x0 x0) x3) x0)) x3 (e2 x0 (op (op (op x0 x0) x3) x0) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op (op x1 x0) x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op (op x1 x0) x1)) x0), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op (op x0 x0) (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e10 x1 x0)) : (op (op (op x0 x0) (d2 x1 x0)) x0) = (op (op (op x0 x0) (op (op x1 (op (op x0 x1) x0)) x1)) x0)).trans ((e2 x0 x1 x1) : (op (op (op x0 x0) (op (op x1 (op (op x0 x1) x0)) x1)) x0) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op (op x0 x0) x1) x0) x0) = x1 := fun x0 x1 => (((e10 (op (op (op x0 x0) x1) x0) x0) : (d2 (op (op (op x0 x0) x1) x0) x0) = (op (op (op (op (op x0 x0) x1) x0) (op (op x0 (op (op (op x0 x0) x1) x0)) x0)) (op (op (op x0 x0) x1) x0))).trans ((e9 x0 (op (op (op x0 x0) x1) x0) x1) : (op (op (op (op (op x0 x0) x1) x0) (op (op x0 (op (op (op x0 x0) x1) x0)) x0)) (op (op (op x0 x0) x1) x0)) = x1))
  have e24 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e7 (op (op x0 x0) (d2 x1 x0)) x0).symm : (op (op x0 x0) (d2 x1 x0)) = (d1 (op (op (op x0 x0) (d2 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e12 x0 x1)) : (d1 (op (op (op x0 x0) (d2 x1 x0)) x0) x0) = (d1 x1 x0)))
  have e25 : ∀ (x0 x2 : M), (op (op (op x0 x0) (d2 x2 x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op (op x0 x0) h) x0), (e13 x0 h)⟩) (op (op (op x0 x0) (d2 x2 x0)) x0) x2 (e13 x0 (d2 x2 x0))
  obtain ⟨d3, e26⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 x1) x0) x1), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = (d3 x1 x0) := fun x0 x1 => ((e26 x1 x0).symm : (op (op (op x0 x0) x1) x0) = (d3 x1 x0))
  have e28 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e26 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op (op x1 x1) x0) x1) x1)).trans ((e13 x1 x0) : (d2 (op (op (op x1 x1) x0) x1) x1) = x0))
  have e29 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e26 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op (op x1 x1) (d2 x0 x1)) x1)).trans ((e25 x1 x0) : (op (op (op x1 x1) (d2 x0 x1)) x1) = x0))
  have e30 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x1)) x0) = (d2 x0 x1) := fun x0 x1 x2 => (((e13 x1 (op (op x0 (op (op x1 x2) x1)) x0)).symm : (op (op x0 (op (op x1 x2) x1)) x0) = (d2 (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) x0)) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e2 x1 x0 x2)) : (d2 (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) x0)) x1) x1) = (d2 x0 x1)))
  have e33 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 (d3 x1 x0) x0) := fun x0 x1 => (((e7 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d1 (op (op (op x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e27 x0 x1)) : (d1 (op (op (op x0 x0) x1) x0) x0) = (d1 (d3 x1 x0) x0)))
  have e44 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (d2 x0 x1)) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 x0 x1))) (e24 x1 x0).symm) : (d1 (d1 x0 x1) (d2 x0 x1)) = (d1 (op (op x1 x1) (d2 x0 x1)) (d2 x0 x1))).trans ((e7 (op x1 x1) (d2 x0 x1)) : (d1 (op (op x1 x1) (d2 x0 x1)) (d2 x0 x1)) = (op x1 x1)))
  have e64 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x2)) x0) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e30 x1 x2 x0).symm) : (op (op x0 (d2 x1 x2)) x0) = (op (op x0 (op (op x1 (op (op x2 x0) x2)) x1)) x0)).trans ((e30 x0 x1 (op (op x2 x0) x2)) : (op (op x0 (op (op x1 (op (op x2 x0) x2)) x1)) x0) = (d2 x0 x1)))
  have e67 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = (d1 (d2 x0 x1) x0) := fun x0 x1 x2 => (((e7 (op x0 (d2 x1 x2)) x0).symm : (op x0 (d2 x1 x2)) = (d1 (op (op x0 (d2 x1 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e64 x0 x1 x2)) : (d1 (op (op x0 (d2 x1 x2)) x0) x0) = (d1 (d2 x0 x1) x0)))
  have e68 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d2 x0 (d3 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e28 x1 x2).symm) : (op (op x0 x1) x0) = (op (op x0 (d2 (d3 x1 x2) x2)) x0)).trans ((e64 x0 (d3 x1 x2) x2) : (op (op x0 (d2 (d3 x1 x2) x2)) x0) = (d2 x0 (d3 x1 x2))))
  have e82 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) x0) (d3 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (d3 x1 x2))) (e68 x0 x1 x2)) : (d3 (op (op x0 x1) x0) (d3 x1 x2)) = (d3 (d2 x0 (d3 x1 x2)) (d3 x1 x2))).trans ((e29 x0 (d3 x1 x2)) : (d3 (d2 x0 (d3 x1 x2)) (d3 x1 x2)) = x0))
  have e94 : ∀ (x0 x1 x2 x3 : M), (op x0 (d2 (d3 x1 x2) x3)) = (op x0 x1) := fun x0 x1 x2 x3 => ((((e67 x0 (d3 x1 x2) x3) : (op x0 (d2 (d3 x1 x2) x3)) = (d1 (d2 x0 (d3 x1 x2)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e68 x0 x1 x2).symm) : (d1 (d2 x0 (d3 x1 x2)) x0) = (d1 (op (op x0 x1) x0) x0))).trans ((e7 (op x0 x1) x0) : (d1 (op (op x0 x1) x0) x0) = (op x0 x1)))
  have e104 : ∀ (x1 x2 x3 : M), (op (op (d3 x3 (d3 x1 x2)) x1) (d3 x3 (d3 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h (d3 x1 x2))) (fun (h : M) => ⟨(op (op h x1) h), (e82 h x1 x2)⟩) (op (op (d3 x3 (d3 x1 x2)) x1) (d3 x3 (d3 x1 x2))) x3 (e82 (d3 x3 (d3 x1 x2)) x1 x2)
  have e105 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 (d3 x1 x2)) x1) (d3 x0 (d3 x1 x2))) = x0 := fun x0 x1 x2 => ((e104 x1 x2 x0) : (op (op (d3 x0 (d3 x1 x2)) x1) (d3 x0 (d3 x1 x2))) = x0)
  have e128 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 (d2 (d3 x1 x2) x3)) x1) = x0 := fun x0 x1 x2 x3 => (((e94 (d1 x0 (d2 (d3 x1 x2) x3)) x1 x2 x3).symm : (op (d1 x0 (d2 (d3 x1 x2) x3)) x1) = (op (d1 x0 (d2 (d3 x1 x2) x3)) (d2 (d3 x1 x2) x3))).trans ((e6 x0 (d2 (d3 x1 x2) x3)) : (op (d1 x0 (d2 (d3 x1 x2) x3)) (d2 (d3 x1 x2) x3)) = x0))
  have e237 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1) = (d1 (d3 x0 x2) x1) := fun x0 x1 x2 => ((((e33 x1 x0).symm : (d1 (d3 x0 x1) x1) = (op (op x1 x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e44 (d3 x0 x2) x1).symm) : (op (op x1 x1) x0) = (op (d1 (d1 (d3 x0 x2) x1) (d2 (d3 x0 x2) x1)) x0))).trans ((e128 (d1 (d3 x0 x2) x1) x0 x2 x1) : (op (d1 (d1 (d3 x0 x2) x1) (d2 (d3 x0 x2) x1)) x0) = (d1 (d3 x0 x2) x1)))
  have e308 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => ((((e6 (d3 x0 x1) x2).symm : (d3 x0 x1) = (op (d1 (d3 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e237 x0 x2 x1).symm) : (op (d1 (d3 x0 x1) x2) x2) = (op (d1 (d3 x0 x2) x2) x2))).trans ((e6 (d3 x0 x2) x2) : (op (d1 (d3 x0 x2) x2) x2) = (d3 x0 x2)))
  have e328 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e308 x0 x2 x1).symm) : (d2 (d3 x0 x1) x2) = (d2 (d3 x0 x2) x2)).trans ((e28 x0 x2) : (d2 (d3 x0 x2) x2) = x0))
  have e330 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) x0) x2) = x0 := fun x0 x1 x2 => (((e308 (op (op x0 x1) x0) (d3 x1 x0) x2).symm : (d3 (op (op x0 x1) x0) x2) = (d3 (op (op x0 x1) x0) (d3 x1 x0))).trans ((e82 x0 x1 x0) : (d3 (op (op x0 x1) x0) (d3 x1 x0)) = x0))
  have e379 : ∀ (x1 x2 x3 : M), (op (op (d3 x3 x2) x1) (d3 x3 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x2)) (fun (h : M) => ⟨(op (op h x1) h), (e330 h x1 x2)⟩) (op (op (d3 x3 x2) x1) (d3 x3 x2)) x3 (e330 (d3 x3 x2) x1 x2)
  obtain ⟨d4, e380⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e381 : ∀ (x0 : M), (d1 (d3 x0 x0) x0) = (d4 x0) := fun x0 => (((e33 x0 x0).symm : (d1 (d3 x0 x0) x0) = (op (op x0 x0) x0)).trans ((e380 x0).symm : (op (op x0 x0) x0) = (d4 x0)))
  have e382 : ∀ (x0 x1 : M), (d3 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e380 x0)) : (d3 (d4 x0) x1) = (d3 (op (op x0 x0) x0) x1)).trans ((e330 x0 x0 x1) : (d3 (op (op x0 x0) x0) x1) = x0))
  have e383 : ∀ (x0 x1 : M), (d4 (d3 x0 x1)) = x0 := fun x0 x1 => (((e380 (d3 x0 x1)) : (d4 (d3 x0 x1)) = (op (op (d3 x0 x1) (d3 x0 x1)) (d3 x0 x1))).trans ((e379 (d3 x0 x1) x1 x0) : (op (op (d3 x0 x1) (d3 x0 x1)) (d3 x0 x1)) = x0))
  have e403 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d4 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e382 x0 (d3 x1 x0)).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (d3 (d4 x0) (d3 x1 x0)))).trans ((congrArg (fun (h : M) => (op (op h x1) (d3 (d4 x0) (d3 x1 x0)))) (e382 x0 (d3 x1 x0)).symm) : (op (op x0 x1) (d3 (d4 x0) (d3 x1 x0))) = (op (op (d3 (d4 x0) (d3 x1 x0)) x1) (d3 (d4 x0) (d3 x1 x0))))).trans ((e105 (d4 x0) x1 x0) : (op (op (d3 (d4 x0) (d3 x1 x0)) x1) (d3 (d4 x0) (d3 x1 x0))) = (d4 x0)))
  have e410 : ∀ (x0 : M), (d1 (d4 x0) x0) = (op x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (d1 (d4 x0) h)) (e328 x0 x0 x0).symm) : (d1 (d4 x0) x0) = (d1 (d4 x0) (d2 (d3 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h (d2 (d3 x0 x0) x0))) (e381 x0).symm) : (d1 (d4 x0) (d2 (d3 x0 x0) x0)) = (d1 (d1 (d3 x0 x0) x0) (d2 (d3 x0 x0) x0)))).trans ((e44 (d3 x0 x0) x0) : (d1 (d1 (d3 x0 x0) x0) (d2 (d3 x0 x0) x0)) = (op x0 x0)))
  have e420 : ∀ (x0 : M), (d1 x0 (d4 x0)) = (d4 (d4 x0)) := fun x0 => (((congrArg (fun (h : M) => (d1 h (d4 x0))) (e382 x0 (d4 x0)).symm) : (d1 x0 (d4 x0)) = (d1 (d3 (d4 x0) (d4 x0)) (d4 x0))).trans ((e381 (d4 x0)) : (d1 (d3 (d4 x0) (d4 x0)) (d4 x0)) = (d4 (d4 x0))))
  have e422 : ∀ (x0 x1 : M), (op x0 x1) = (d1 (d4 x0) x0) := fun x0 x1 => (((e7 (op x0 x1) x0).symm : (op x0 x1) = (d1 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e403 x0 x1)) : (d1 (op (op x0 x1) x0) x0) = (d1 (d4 x0) x0)))
  have e434 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => (((e410 x0).symm : (op x0 x0) = (d1 (d4 x0) x0)).trans ((e422 x0 x1).symm : (d1 (d4 x0) x0) = (op x0 x1)))
  have e436 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e434 x0 x1)) : (d1 (op x0 x0) x1) = (d1 (op x0 x1) x1)).trans ((e7 x0 x1) : (d1 (op x0 x1) x1) = x0))
  have e443 : ∀ (x1 x2 : M), (op (d1 x2 x1) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h h), (e436 h x1)⟩) (op (d1 x2 x1) (d1 x2 x1)) x2 (e436 (d1 x2 x1) x1)
  have e444 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d1 x0 x1)) = x0 := fun x0 x1 => ((e443 x1 x0) : (op (d1 x0 x1) (d1 x0 x1)) = x0)
  have e446 : ∀ (x0 : M), (d4 (d4 (op x0 x0))) = x0 := fun x0 => (((e420 (op x0 x0)).symm : (d4 (d4 (op x0 x0))) = (d1 (op x0 x0) (d4 (op x0 x0)))).trans ((e436 x0 (d4 (op x0 x0))) : (d1 (op x0 x0) (d4 (op x0 x0))) = x0))
  have e447 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e434 x0 x1).symm) : (d1 (op x0 x1) x2) = (d1 (op x0 x0) x2)).trans ((e436 x0 x2) : (d1 (op x0 x0) x2) = x0))
  have e467 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 (d4 x0)) := fun x0 x1 => (((e446 (d1 x0 x1)).symm : (d1 x0 x1) = (d4 (d4 (op (d1 x0 x1) (d1 x0 x1))))).trans ((congrArg (fun (h : M) => (d4 (d4 h))) (e444 x0 x1)) : (d4 (d4 (op (d1 x0 x1) (d1 x0 x1)))) = (d4 (d4 x0))))
  have e473 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e447 x0 x2 x1).symm) : (op x0 x1) = (op (d1 (op x0 x2) x1) x1)).trans ((e6 (op x0 x2) x1) : (op (d1 (op x0 x2) x1) x1) = (op x0 x2)))
  have e499 : ∀ (x0 x1 : M), (d4 x0) = (d4 x1) := fun x0 x1 => ((((((((congrArg (fun (h : M) => (d4 h)) (e383 x0 x0).symm) : (d4 x0) = (d4 (d4 (d3 x0 x0)))).trans ((e467 (d3 x0 x0) x0).symm : (d4 (d4 (d3 x0 x0))) = (d1 (d3 x0 x0) x0))).trans ((e33 x0 x0).symm : (d1 (d3 x0 x0) x0) = (op (op x0 x0) x0))).trans ((e473 (op x0 x0) x0 x1) : (op (op x0 x0) x0) = (op (op x0 x0) x1))).trans ((e33 x0 x1) : (op (op x0 x0) x1) = (d1 (d3 x1 x0) x0))).trans ((e467 (d3 x1 x0) x0) : (d1 (d3 x1 x0) x0) = (d4 (d4 (d3 x1 x0))))).trans ((congrArg (fun (h : M) => (d4 h)) (e383 x1 x0)) : (d4 (d4 (d3 x1 x0))) = (d4 x1)))
  have e503 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e382 x0 x0).symm : x0 = (d3 (d4 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e499 x1 x0).symm) : (d3 (d4 x0) x0) = (d3 (d4 x1) x0))).trans ((e382 x1 x0) : (d3 (d4 x1) x0) = x1))
  intro ua ub
  exact (e503 ua ua).symm.trans (e503 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op (op x1 x2) x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
