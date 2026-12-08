import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x0) x1) (op (op x0 x0) x1))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x0) x1) (op (op x0 x0) x1))) x1)) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op (op x2 x1) x0) (op (op x1 x1) x0))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op (op x2 x1) x0) (op (op x1 x1) x0))) x0)) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op (op (op x2 (op x0 x3)) x0) (op (op (op x0 x3) (op x0 x3)) x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op (op (op x2 h) x0) (op (op h h) x0))) x0), (e2 x0 h x2)⟩) (op (op (op x0 x3) (op (op (op x2 (op x0 x3)) x0) (op (op (op x0 x3) (op x0 x3)) x0))) x0) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op (op x0 x0) x1) (op (op x0 x0) x1))) x1) := ⟨fun x0 x1 => (op (op x0 (op (op (op x0 x0) x1) (op (op x0 x0) x1))) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op (op (op x1 x1) x0) (op (op x1 x1) x0))) x0))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 (op (op (op x1 x1) x0) (op (op x1 x1) x0))) x0)) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op (op x0 x1) (op x0 x1)) x0))) x0)).trans ((e3 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op (op x0 x1) (op x0 x1)) x0))) x0) = x1))
  have e9 : ∀ (x0 x2 x3 : M), (op (op x0 (op x3 x0)) (op (op (op x2 (op x0 (op x3 x0))) x0) (op (op (op x0 (op x3 x0)) (op x0 (op x3 x0))) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(op h (op (op (op x2 h) x0) (op (op h h) x0))), (e2 x0 h x2)⟩) (op (op x0 (op x3 x0)) (op (op (op x2 (op x0 (op x3 x0))) x0) (op (op (op x0 (op x3 x0)) (op x0 (op x3 x0))) x0))) x3 (e2 x0 (op x0 (op x3 x0)) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op (op x0 x0) x1) (op (op x0 x0) x1))) := ⟨fun x0 x1 => (op x0 (op (op (op x0 x0) x1) (op (op x0 x0) x1))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (op (op (op x0 x0) x1) (op (op x0 x0) x1))) = (d2 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op x0 (op (op (op x0 x0) x1) (op (op x0 x0) x1))) = (d2 x0 x1))
  have e12 : ∀ (x0 x1 : M), (op x0 (op (d2 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e10 x1 x0)) : (op x0 (op (d2 x1 x0) x0)) = (op x0 (op (op x1 (op (op (op x1 x1) x0) (op (op x1 x1) x0))) x0))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 (op (op (op x1 x1) x0) (op (op x1 x1) x0))) x0)) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x0)) x0) = x1 := fun x0 x1 => (((e10 (op x0 (op x1 x0)) x0) : (d2 (op x0 (op x1 x0)) x0) = (op (op x0 (op x1 x0)) (op (op (op (op x0 (op x1 x0)) (op x0 (op x1 x0))) x0) (op (op (op x0 (op x1 x0)) (op x0 (op x1 x0))) x0)))).trans ((e9 x0 (op x0 (op x1 x0)) x1) : (op (op x0 (op x1 x0)) (op (op (op (op x0 (op x1 x0)) (op x0 (op x1 x0))) x0) (op (op (op x0 (op x1 x0)) (op x0 (op x1 x0))) x0))) = x1))
  have e21 : ∀ (x0 x2 : M), (op (d2 (op x0 x2) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x0) x0), (e12 x0 h)⟩) (op (d2 (op x0 x2) x0) x0) x2 (e12 x0 (op x0 x2))
  have e22 : ∀ (x0 x1 : M), (op (d2 (op x0 x1) x0) x0) = x1 := fun x0 x1 => ((e21 x0 x1) : (op (d2 (op x0 x1) x0) x0) = x1)
  have e27 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 x1 (op (d2 x0 x1) x1)).symm : (op (d2 x0 x1) x1) = (d1 (op x1 (op (d2 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x1 x0)) : (d1 (op x1 (op (d2 x0 x1) x1)) x1) = (d1 x0 x1)))
  have e34 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 x0) (op (op x1 x1) x0))) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op (op h x0) (op (op x1 x1) x0))) x0))) (e22 x1 x2).symm) : (op x0 (op (op x1 (op (op x2 x0) (op (op x1 x1) x0))) x0)) = (op x0 (op (op x1 (op (op (op (d2 (op x1 x2) x1) x1) x0) (op (op x1 x1) x0))) x0))).trans ((e2 x0 x1 (d2 (op x1 x2) x1)) : (op x0 (op (op x1 (op (op (op (d2 (op x1 x2) x1) x1) x0) (op (op x1 x1) x0))) x0)) = x1))
  have e35 : ∀ (x0 x1 : M), (d1 x0 (d2 (op x1 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 (op x1 x0) x1))) (e22 x1 x0).symm) : (d1 x0 (d2 (op x1 x0) x1)) = (d1 (op (d2 (op x1 x0) x1) x1) (d2 (op x1 x0) x1))).trans ((e7 (d2 (op x1 x0) x1) x1) : (d1 (op (d2 (op x1 x0) x1) x1) (d2 (op x1 x0) x1)) = x1))
  have e44 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 (d1 x1 (op x0 x0))) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e6 (op x0 x0) x1).symm) : (op x0 (op x1 x1)) = (op x0 (op x1 (op (op x0 x0) (d1 x1 (op x0 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) (d1 x1 (op x0 x0)))))) (e6 (op x0 x0) x1).symm) : (op x0 (op x1 (op (op x0 x0) (d1 x1 (op x0 x0))))) = (op x0 (op (op (op x0 x0) (d1 x1 (op x0 x0))) (op (op x0 x0) (d1 x1 (op x0 x0))))))).trans ((e11 x0 (d1 x1 (op x0 x0))) : (op x0 (op (op (op x0 x0) (d1 x1 (op x0 x0))) (op (op x0 x0) (d1 x1 (op x0 x0))))) = (d2 x0 (d1 x1 (op x0 x0)))))
  have e58 : ∀ (x0 x1 : M), (d1 (op x0 x0) (d2 (d2 x1 (d1 x0 (op x1 x1))) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 x0) (d2 h x1))) (e44 x1 x0).symm) : (d1 (op x0 x0) (d2 (d2 x1 (d1 x0 (op x1 x1))) x1)) = (d1 (op x0 x0) (d2 (op x1 (op x0 x0)) x1))).trans ((e35 (op x0 x0) x1) : (d1 (op x0 x0) (d2 (op x1 (op x0 x0)) x1)) = x1))
  have e93 : ∀ (x0 x2 : M), (d2 (d2 (d1 (op x0 x0) x2) (d1 x0 (op (d1 (op x0 x0) x2) (d1 (op x0 x0) x2)))) (d1 (op x0 x0) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 (op x0 x0) h)) (fun (h : M) => ⟨(d2 (d2 h (d1 x0 (op h h))) h), (e58 x0 h)⟩) (d2 (d2 (d1 (op x0 x0) x2) (d1 x0 (op (d1 (op x0 x0) x2) (d1 (op x0 x0) x2)))) (d1 (op x0 x0) x2)) x2 (e58 x0 (d1 (op x0 x0) x2))
  obtain ⟨d3, e94⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (d2 x0 (d1 x1 (op x0 x0))) x0) := ⟨fun x0 x1 => (d2 (d2 x0 (d1 x1 (op x0 x0))) x0), fun x0 x1 => rfl⟩
  have e96 : ∀ (x0 x1 : M), (d1 (op x0 x0) (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 x0) h)) (e94 x1 x0)) : (d1 (op x0 x0) (d3 x1 x0)) = (d1 (op x0 x0) (d2 (d2 x1 (d1 x0 (op x1 x1))) x1))).trans ((e58 x0 x1) : (d1 (op x0 x0) (d2 (d2 x1 (d1 x0 (op x1 x1))) x1)) = x1))
  have e97 : ∀ (x0 x1 : M), (d3 (d1 (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e94 (d1 (op x0 x0) x1) x0) : (d3 (d1 (op x0 x0) x1) x0) = (d2 (d2 (d1 (op x0 x0) x1) (d1 x0 (op (d1 (op x0 x0) x1) (d1 (op x0 x0) x1)))) (d1 (op x0 x0) x1))).trans ((e93 x0 x1) : (d2 (d2 (d1 (op x0 x0) x1) (d1 x0 (op (d1 (op x0 x0) x1) (d1 (op x0 x0) x1)))) (d1 (op x0 x0) x1)) = x1))
  have e105 : ∀ (x0 x1 : M), (op x0 x0) = (op (d3 x1 x0) x1) := fun x0 x1 => (((e6 (d3 x1 x0) (op x0 x0)).symm : (op x0 x0) = (op (d3 x1 x0) (d1 (op x0 x0) (d3 x1 x0)))).trans ((congrArg (fun (h : M) => (op (d3 x1 x0) h)) (e96 x0 x1)) : (op (d3 x1 x0) (d1 (op x0 x0) (d3 x1 x0))) = (op (d3 x1 x0) x1)))
  have e144 : ∀ (x0 x1 x2 : M), (d3 (d1 (op (d3 x0 x1) x0) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d1 h x2) x1)) (e105 x1 x0).symm) : (d3 (d1 (op (d3 x0 x1) x0) x2) x1) = (d3 (d1 (op x1 x1) x2) x1)).trans ((e97 x1 x2) : (d3 (d1 (op x1 x1) x2) x1) = x2))
  obtain ⟨d4, e163⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op (d3 x0 x1) x0) x0) := ⟨fun x0 x1 => (d1 (op (d3 x0 x1) x0) x0), fun x0 x1 => rfl⟩
  have e164 : ∀ (x0 x1 : M), (d1 (op (d3 x0 x1) x0) x0) = (d4 x0 x1) := fun x0 x1 => ((e163 x0 x1).symm : (d1 (op (d3 x0 x1) x0) x0) = (d4 x0 x1))
  have e165 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e163 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (d1 (op (d3 x0 x1) x0) x0) x1)).trans ((e144 x0 x1 x0) : (d3 (d1 (op (d3 x0 x1) x0) x0) x1) = x0))
  have e173 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 (d4 x1 x0)) := fun x0 x1 => (((e105 x0 (d4 x1 x0)) : (op x0 x0) = (op (d3 (d4 x1 x0) x0) (d4 x1 x0))).trans ((congrArg (fun (h : M) => (op h (d4 x1 x0))) (e165 x1 x0)) : (op (d3 (d4 x1 x0) x0) (d4 x1 x0)) = (op x1 (d4 x1 x0))))
  have e182 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = (op x0 (d4 x0 x1)) := fun x0 x1 => (((e6 x0 (op (d3 x0 x1) x0)).symm : (op (d3 x0 x1) x0) = (op x0 (d1 (op (d3 x0 x1) x0) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e164 x0 x1)) : (op x0 (d1 (op (d3 x0 x1) x0) x0)) = (op x0 (d4 x0 x1))))
  have e216 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d4 x1 x2))) = (d2 x0 (d1 x2 (op x0 x0))) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e173 x2 x1).symm) : (op x0 (op x1 (d4 x1 x2))) = (op x0 (op x2 x2))).trans ((e44 x0 x2) : (op x0 (op x2 x2)) = (d2 x0 (d1 x2 (op x0 x0)))))
  have e10673 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op (op x0 x0) x2))) = (d2 x0 x2) := fun x0 x1 x2 => (((e13 x2 (op x0 (op (op x1 x2) (op (op x0 x0) x2)))).symm : (op x0 (op (op x1 x2) (op (op x0 x0) x2))) = (d2 (op x2 (op (op x0 (op (op x1 x2) (op (op x0 x0) x2))) x2)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e34 x2 x0 x1)) : (d2 (op x2 (op (op x0 (op (op x1 x2) (op (op x0 x0) x2))) x2)) x2) = (d2 x0 x2)))
  have e10783 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2) (op (op x0 x0) x2))) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) x2)))) (e27 x1 x2).symm) : (op x0 (op (d1 x1 x2) (op (op x0 x0) x2))) = (op x0 (op (op (d2 x1 x2) x2) (op (op x0 x0) x2)))).trans ((e10673 x0 (d2 x1 x2) x2) : (op x0 (op (op (d2 x1 x2) x2) (op (op x0 x0) x2))) = (d2 x0 x2)))
  have e11015 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x0 x0) x2))) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) x2)))) (e7 x2 x1).symm) : (op x0 (op x1 (op (op x0 x0) x2))) = (op x0 (op (d1 (op x2 x1) x2) (op (op x0 x0) x2)))).trans ((e10783 x0 (op x2 x1) x2) : (op x0 (op (d1 (op x2 x1) x2) (op (op x0 x0) x2))) = (d2 x0 x2)))
  have e11108 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 (d1 x2 (op x0 x0))) := fun x0 x1 x2 => ((((e11015 x0 (d3 (op (op x0 x0) x1) x2) x1).symm : (d2 x0 x1) = (op x0 (op (d3 (op (op x0 x0) x1) x2) (op (op x0 x0) x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e182 (op (op x0 x0) x1) x2)) : (op x0 (op (d3 (op (op x0 x0) x1) x2) (op (op x0 x0) x1))) = (op x0 (op (op (op x0 x0) x1) (d4 (op (op x0 x0) x1) x2))))).trans ((e216 x0 (op (op x0 x0) x1) x2) : (op x0 (op (op (op x0 x0) x1) (d4 (op (op x0 x0) x1) x2))) = (d2 x0 (d1 x2 (op x0 x0)))))
  have e11164 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h)) (e7 (op x0 x0) x1).symm) : (d2 x0 x1) = (d2 x0 (d1 (op (op x0 x0) x1) (op x0 x0)))).trans ((e11108 x0 x2 (op (op x0 x0) x1)).symm : (d2 x0 (d1 (op (op x0 x0) x1) (op x0 x0))) = (d2 x0 x2)))
  have e11274 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 x0)) x2) = x1 := fun x0 x1 x2 => (((e11164 (op x0 (op x1 x0)) x0 x2).symm : (d2 (op x0 (op x1 x0)) x2) = (d2 (op x0 (op x1 x0)) x0)).trans ((e13 x0 x1) : (d2 (op x0 (op x1 x0)) x0) = x1))
  have e11476 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 x3) x2) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 (op x0 h) x2)) (fun (h : M) => ⟨(op h x0), (e11274 x0 h x2)⟩) (op (d2 (op x0 x3) x2) x0) x3 (e11274 x0 (d2 (op x0 x3) x2) x2)
  have e11477 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x2) x0) = x1 := fun x0 x1 x2 => ((e11476 x0 x2 x1) : (op (d2 (op x0 x1) x2) x0) = x1)
  have e11510 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e11477 (op (op x0 x0) x2) x1 x0).symm) : (op x0 x1) = (op x0 (op (d2 (op (op (op x0 x0) x2) x1) x0) (op (op x0 x0) x2)))).trans ((e11015 x0 (d2 (op (op (op x0 x0) x2) x1) x0) x2) : (op x0 (op (d2 (op (op (op x0 x0) x2) x1) x0) (op (op x0 x0) x2))) = (d2 x0 x2)))
  have e11523 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => (((e11510 x0 (d1 x2 x0) x1).symm : (d2 x0 x1) = (op x0 (d1 x2 x0))).trans ((e6 x0 x2) : (op x0 (d1 x2 x0)) = x2))
  intro ua ub
  exact (e11523 ua ua ua).symm.trans (e11523 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 (op x0 x0)) (op x1 (op x0 x2))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 (op x0 x0)) (op x1 (op x0 x2))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
