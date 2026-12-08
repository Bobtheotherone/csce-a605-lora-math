import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x2 x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x2 x1) (op x0 x0)) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op (op c900 c900) (op c900 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op c900 c900) h) c900)))) s2_4) : (op c900 (op c900 (op (op (op c900 c900) (op c900 c900)) c900))) = (op c900 (op c900 (op (op (op c900 c900) (op c901 c901)) c900))))).trans ((s2_3 c900 c900 c901) : (op c900 (op c900 (op (op (op c900 c900) (op c901 c901)) c900))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 x2)) x0))) = x2)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e15 : ∀ (x0 x1 x3 : M), (op x0 (op (op (op x1 x0) (op (op x0 x3) (op x0 x3))) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op x1 x0) (op h h)) x0)), (e6 x0 x1 h)⟩) (op x0 (op (op (op x1 x0) (op (op x0 x3) (op x0 x3))) x0)) x3 (e6 x0 x1 (op x0 x3))
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x0 x1) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op x0 x1) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op x1 x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1) : (op x0 (op x0 (op (op (op x1 x0) (op x1 x1)) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op x0 x1) x0) (op (op x0 x1) (op x0 x1))) x0))).trans ((e15 x0 (op x0 x1) x1) : (op x0 (op (op (op (op x0 x1) x0) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e21 : ∀ (x0 x1 x3 : M), (op (op (op x1 x0) (op (op x0 (op x0 x3)) (op x0 (op x0 x3)))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op (op x1 x0) (op h h)) x0), (e6 x0 x1 h)⟩) (op (op (op x1 x0) (op (op x0 (op x0 x3)) (op x0 (op x0 x3)))) x0) x3 (e6 x0 x1 (op x0 (op x0 x3)))
  obtain ⟨d2, e22⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) (op x0 x0)) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e22 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op (op (op x1 x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1) : (op x0 (op x0 (op (op (op x1 x0) (op x1 x1)) x0))) = x1))
  have e25 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e22 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op (op (op x0 (op x0 x1)) x0) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) x0)).trans ((e21 x0 (op x0 (op x0 x1)) x1) : (op (op (op (op x0 (op x0 x1)) x0) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) x0) = x1))
  have e27 : ∀ (x0 x1 x3 : M), (op (op x1 x0) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op (op x1 x0) (op h h)), (e6 x0 x1 h)⟩) (op (op x1 x0) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) x3 (e6 x0 x1 (op x0 (op x0 (op x3 x0))))
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d3 x0 x1) := fun x0 x1 => ((e28 x0 x1).symm : (op (op x0 x1) (op x0 x0)) = (d3 x0 x1))
  have e30 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1 x0) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e28 x1 x0)) : (op x0 (op x0 (op (d3 x1 x0) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1) : (op x0 (op x0 (op (op (op x1 x0) (op x1 x1)) x0))) = x1))
  have e31 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0))) x0) = x1 := fun x0 x1 => (((e28 (op x0 (op x0 (op x1 x0))) x0) : (d3 (op x0 (op x0 (op x1 x0))) x0) = (op (op (op x0 (op x0 (op x1 x0))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))).trans ((e27 x0 (op x0 (op x0 (op x1 x0))) x1) : (op (op (op x0 (op x0 (op x1 x0))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) = x1))
  have e50 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e19 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e24 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e56 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e18 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e25 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e66 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e25 x1 (op (d3 x0 x1) x1)).symm : (op (d3 x0 x1) x1) = (d2 (op x1 (op x1 (op (d3 x0 x1) x1))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e30 x1 x0)) : (d2 (op x1 (op x1 (op (d3 x0 x1) x1))) x1) = (d2 x0 x1)))
  have e68 : ∀ (x0 x2 : M), (op x0 (op x0 (op (d3 x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op x0 (op x0 (op h x0))), (e31 x0 h)⟩) (op x0 (op x0 (op (d3 x2 x0) x0))) x2 (e31 x0 (d3 x2 x0))
  obtain ⟨d4, e69⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d4 x1 x0) := fun x0 x1 => ((e69 x1 x0).symm : (op x0 (op x0 (op x1 x0))) = (d4 x1 x0))
  have e71 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e69 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op x1 (op x1 (op x0 x1))) x1)).trans ((e31 x1 x0) : (d3 (op x1 (op x1 (op x0 x1))) x1) = x0))
  have e72 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e69 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op x1 (op x1 (op (d3 x0 x1) x1)))).trans ((e68 x1 x0) : (op x1 (op x1 (op (d3 x0 x1) x1))) = x0))
  have e75 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x2)) = (d3 x2 x1) := fun x0 x1 x2 => (((e31 x1 (op (op x0 x1) (op x2 x2))).symm : (op (op x0 x1) (op x2 x2)) = (d3 (op x1 (op x1 (op (op (op x0 x1) (op x2 x2)) x1))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e6 x1 x0 x2)) : (d3 (op x1 (op x1 (op (op (op x0 x1) (op x2 x2)) x1))) x1) = (d3 x2 x1)))
  have e82 : ∀ (x0 : M), (i1 (d3 x0 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e29 x0 x0).symm) : (i1 (d3 x0 x0)) = (i1 (op (op x0 x0) (op x0 x0)))).trans ((e8 (op x0 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (op x0 x0)))
  have e111 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e70 x1 x0).symm) : (d2 (d4 x0 x1) x1) = (d2 (op x1 (op x1 (op x0 x1))) x1)).trans ((e25 x1 (op x0 x1)) : (d2 (op x1 (op x1 (op x0 x1))) x1) = (op x0 x1)))
  have e136 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e50 x1 x0).symm) : (d1 (d1 x0 x1) x1) = (d1 (op x1 (d2 x0 x1)) x1)).trans ((e19 x1 (d2 x0 x1)) : (d1 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e140 : ∀ (x0 : M), (d1 (i1 x0) (i1 x0)) = (d2 x0 (i1 x0)) := fun x0 => (((e56 (i1 x0) (i1 x0)).symm : (d1 (i1 x0) (i1 x0)) = (d2 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((congrArg (fun (h : M) => (d2 h (i1 x0))) (e7 x0)) : (d2 (op (i1 x0) (i1 x0)) (i1 x0)) = (d2 x0 (i1 x0))))
  have e158 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x1 (i1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e7 x0).symm) : (op x0 (op x1 x1)) = (op (op (i1 x0) (i1 x0)) (op x1 x1))).trans ((e75 (i1 x0) (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (op x1 x1)) = (d3 x1 (i1 x0))))
  have e159 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 (i1 x2) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e7 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (i1 x2) (i1 x2)))).trans ((e75 x0 x1 (i1 x2)) : (op (op x0 x1) (op (i1 x2) (i1 x2))) = (d3 (i1 x2) x1)))
  have e171 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (d3 x0 (i1 x1)) x1) := fun x0 x1 => (((e19 x1 (op x0 x0)).symm : (op x0 x0) = (d1 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e158 x1 x0)) : (d1 (op x1 (op x0 x0)) x1) = (d1 (d3 x0 (i1 x1)) x1)))
  have e206 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = (d3 (i1 x2) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e66 x0 x1).symm) : (op (d2 x0 x1) x2) = (op (op (d3 x0 x1) x1) x2)).trans ((e159 (d3 x0 x1) x1 x2) : (op (op (d3 x0 x1) x1) x2) = (d3 (i1 x2) x1)))
  have e213 : ∀ (x0 x1 : M), (d1 (d1 (d3 x0 (i1 x1)) x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e171 x0 x1).symm) : (d1 (d1 (d3 x0 (i1 x1)) x1) x0) = (d1 (op x0 x0) x0)).trans ((e19 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e299 : ∀ (x0 : M), (d2 (d3 x0 (i1 x0)) x0) = x0 := fun x0 => (((e136 (d3 x0 (i1 x0)) x0).symm : (d2 (d3 x0 (i1 x0)) x0) = (d1 (d1 (d3 x0 (i1 x0)) x0) x0)).trans ((e213 x0 x0) : (d1 (d1 (d3 x0 (i1 x0)) x0) x0) = x0))
  have e307 : ∀ (x0 x1 : M), (d3 (i1 x0) x1) = (op x1 x0) := fun x0 x1 => (((e206 (d3 x1 (i1 x1)) x1 x0).symm : (d3 (i1 x0) x1) = (op (d2 (d3 x1 (i1 x1)) x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e299 x1)) : (op (d2 (d3 x1 (i1 x1)) x1) x0) = (op x1 x0)))
  have e309 : ∀ (x0 x1 : M), (d3 x0 (i1 x1)) = (d3 x0 x1) := fun x0 x1 => ((((e158 x1 x0).symm : (d3 x0 (i1 x1)) = (op x1 (op x0 x0))).trans ((e307 (op x0 x0) x1).symm : (op x1 (op x0 x0)) = (d3 (i1 (op x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d3 h x1)) (e8 x0)) : (d3 (i1 (op x0 x0)) x1) = (d3 x0 x1)))
  have e313 : ∀ (x0 x1 : M), (d2 (i1 x0) x1) = (op x0 x1) := fun x0 x1 => (((((e66 (i1 x0) x1).symm : (d2 (i1 x0) x1) = (op (d3 (i1 x0) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e307 x0 x1)) : (op (d3 (i1 x0) x1) x1) = (op (op x1 x0) x1))).trans ((e159 x1 x0 x1) : (op (op x1 x0) x1) = (d3 (i1 x1) x0))).trans ((e307 x1 x0) : (d3 (i1 x1) x0) = (op x0 x1)))
  have e354 : ∀ (x0 : M), (d2 (d3 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e309 x0 x0).symm) : (d2 (d3 x0 x0) x0) = (d2 (d3 x0 (i1 x0)) x0)).trans ((e299 x0) : (d2 (d3 x0 (i1 x0)) x0) = x0))
  have e365 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0 x1) := fun x0 x1 => (((((e307 x1 x0).symm : (op x0 x1) = (d3 (i1 x1) x0)).trans ((e159 x0 x0 x1).symm : (d3 (i1 x1) x0) = (op (op x0 x0) x1))).trans ((e313 (op x0 x0) x1).symm : (op (op x0 x0) x1) = (d2 (i1 (op x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e8 x0)) : (d2 (i1 (op x0 x0)) x1) = (d2 x0 x1)))
  have e370 : ∀ (x0 : M), (i1 (d2 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e365 x0 x0).symm) : (i1 (d2 x0 x0)) = (i1 (op x0 x0))).trans ((e8 x0) : (i1 (op x0 x0)) = x0))
  have e371 : ∀ (x1 : M), (d2 (i1 x1) (i1 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(d2 h h), (e370 h)⟩) (d2 (i1 x1) (i1 x1)) x1 (e370 (i1 x1))
  have e372 : ∀ (x0 : M), (d2 x0 (i1 x0)) = x0 := fun x0 => ((((e365 x0 (i1 x0)).symm : (d2 x0 (i1 x0)) = (op x0 (i1 x0))).trans ((e313 x0 (i1 x0)).symm : (op x0 (i1 x0)) = (d2 (i1 x0) (i1 x0)))).trans ((e371 x0) : (d2 (i1 x0) (i1 x0)) = x0))
  have e385 : ∀ (x0 x1 : M), (d2 x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((e365 x0 (d1 x1 x0)).symm : (d2 x0 (d1 x1 x0)) = (op x0 (d1 x1 x0))).trans ((e18 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  have e391 : ∀ (x0 : M), (d2 x0 x0) = (i1 x0) := fun x0 => ((((((e365 x0 x0).symm : (d2 x0 x0) = (op x0 x0)).trans ((e313 x0 x0).symm : (op x0 x0) = (d2 (i1 x0) x0))).trans ((congrArg (fun (h : M) => (d2 (i1 x0) h)) (e372 x0).symm) : (d2 (i1 x0) x0) = (d2 (i1 x0) (d2 x0 (i1 x0))))).trans ((congrArg (fun (h : M) => (d2 (i1 x0) h)) (e140 x0).symm) : (d2 (i1 x0) (d2 x0 (i1 x0))) = (d2 (i1 x0) (d1 (i1 x0) (i1 x0))))).trans ((e385 (i1 x0) (i1 x0)) : (d2 (i1 x0) (d1 (i1 x0) (i1 x0))) = (i1 x0)))
  have e401 : ∀ (x0 : M), (i1 (i1 x0)) = x0 := fun x0 => (((((e391 (i1 x0)).symm : (i1 (i1 x0)) = (d2 (i1 x0) (i1 x0))).trans ((e313 x0 (i1 x0)) : (d2 (i1 x0) (i1 x0)) = (op x0 (i1 x0)))).trans ((e365 x0 (i1 x0)) : (op x0 (i1 x0)) = (d2 x0 (i1 x0)))).trans ((e372 x0) : (d2 x0 (i1 x0)) = x0))
  have e404 : ∀ (x0 : M), (d3 x0 x0) = x0 := fun x0 => ((((((e401 (d3 x0 x0)).symm : (d3 x0 x0) = (i1 (i1 (d3 x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e82 x0)) : (i1 (i1 (d3 x0 x0))) = (i1 (op x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e365 x0 x0)) : (i1 (op x0 x0)) = (i1 (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e391 x0)) : (i1 (d2 x0 x0)) = (i1 (i1 x0)))).trans ((e401 x0) : (i1 (i1 x0)) = x0))
  have e407 : ∀ (x0 : M), (d4 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h x0)) (e404 x0).symm) : (d4 x0 x0) = (d4 (d3 x0 x0) x0)).trans ((e72 x0 x0) : (d4 (d3 x0 x0) x0) = x0))
  have e413 : ∀ (x0 : M), (i1 x0) = x0 := fun x0 => ((((e391 x0).symm : (i1 x0) = (d2 x0 x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e404 x0).symm) : (d2 x0 x0) = (d2 (d3 x0 x0) x0))).trans ((e354 x0) : (d2 (d3 x0 x0) x0) = x0))
  have e414 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 x1 x0) := fun x0 x1 => ((((e365 x0 x1).symm : (d2 x0 x1) = (op x0 x1)).trans ((e307 x1 x0).symm : (op x0 x1) = (d3 (i1 x1) x0))).trans ((congrArg (fun (h : M) => (d3 h x0)) (e413 x1)) : (d3 (i1 x1) x0) = (d3 x1 x0)))
  have e415 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e414 x1 (d1 x0 x1)).symm : (d3 (d1 x0 x1) x1) = (d2 x1 (d1 x0 x1))).trans ((e385 x1 x0) : (d2 x1 (d1 x0 x1)) = x0))
  have e418 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 x0 x1) := fun x0 x1 => (((e72 (d1 x0 x1) x1).symm : (d1 x0 x1) = (d4 (d3 (d1 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e415 x0 x1)) : (d4 (d3 (d1 x0 x1) x1) x1) = (d4 x0 x1)))
  have e426 : ∀ (x0 x1 : M), (d3 x0 (d3 x1 x0)) = (d4 x1 x0) := fun x0 x1 => ((((((e414 (d3 x1 x0) x0).symm : (d3 x0 (d3 x1 x0)) = (d2 (d3 x1 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e414 x0 x1).symm) : (d2 (d3 x1 x0) x0) = (d2 (d2 x0 x1) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e365 x0 x1).symm) : (d2 (d2 x0 x1) x0) = (d2 (op x0 x1) x0))).trans ((e56 x0 x1) : (d2 (op x0 x1) x0) = (d1 x1 x0))).trans ((e418 x1 x0) : (d1 x1 x0) = (d4 x1 x0)))
  have e430 : ∀ (x0 x1 : M), (d3 x0 x1) = (d4 x1 x0) := fun x0 x1 => ((((((e414 x1 x0).symm : (d3 x0 x1) = (d2 x1 x0)).trans ((e66 x1 x0).symm : (d2 x1 x0) = (op (d3 x1 x0) x0))).trans ((e365 (d3 x1 x0) x0) : (op (d3 x1 x0) x0) = (d2 (d3 x1 x0) x0))).trans ((e414 (d3 x1 x0) x0) : (d2 (d3 x1 x0) x0) = (d3 x0 (d3 x1 x0)))).trans ((e426 x0 x1) : (d3 x0 (d3 x1 x0)) = (d4 x1 x0)))
  have e431 : ∀ (x0 x1 : M), (d4 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((e430 (d4 x1 x0) x0).symm : (d4 x0 (d4 x1 x0)) = (d3 (d4 x1 x0) x0)).trans ((e71 x1 x0) : (d3 (d4 x1 x0) x0) = x1))
  have e432 : ∀ (x0 x2 : M), (d4 (d4 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d4 h x0), (e431 x0 h)⟩) (d4 (d4 x0 x2) x0) x2 (e431 x0 (d4 x0 x2))
  have e433 : ∀ (x0 x1 : M), (d4 (d4 x0 x1) x0) = x1 := fun x0 x1 => ((e432 x0 x1) : (d4 (d4 x0 x1) x0) = x1)
  have e435 : ∀ (x0 x1 : M), (d4 (d4 x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((((((e430 x1 (d4 x0 x1)).symm : (d4 (d4 x0 x1) x1) = (d3 x1 (d4 x0 x1))).trans ((e414 (d4 x0 x1) x1).symm : (d3 x1 (d4 x0 x1)) = (d2 (d4 x0 x1) x1))).trans ((e111 x0 x1) : (d2 (d4 x0 x1) x1) = (op x0 x1))).trans ((e365 x0 x1) : (op x0 x1) = (d2 x0 x1))).trans ((e414 x0 x1) : (d2 x0 x1) = (d3 x1 x0))).trans ((e430 x1 x0) : (d3 x1 x0) = (d4 x0 x1)))
  have e437 : ∀ (x0 x1 : M), (d4 x0 x1) = x0 := fun x0 x1 => ((((e431 x1 (d4 x0 x1)).symm : (d4 x0 x1) = (d4 x1 (d4 (d4 x0 x1) x1))).trans ((congrArg (fun (h : M) => (d4 x1 h)) (e435 x0 x1)) : (d4 x1 (d4 (d4 x0 x1) x1)) = (d4 x1 (d4 x0 x1)))).trans ((e431 x1 x0) : (d4 x1 (d4 x0 x1)) = x0))
  have e438 : ∀ (x0 x1 : M), (d4 x0 x1) = x1 := fun x0 x1 => ((((e407 (d4 x0 x1)).symm : (d4 x0 x1) = (d4 (d4 x0 x1) (d4 x0 x1))).trans ((congrArg (fun (h : M) => (d4 h (d4 x0 x1))) (e435 x0 x1).symm) : (d4 (d4 x0 x1) (d4 x0 x1)) = (d4 (d4 (d4 x0 x1) x1) (d4 x0 x1)))).trans ((e433 (d4 x0 x1) x1) : (d4 (d4 (d4 x0 x1) x1) (d4 x0 x1)) = x1))
  have e439 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e437 x0 x1).symm : x0 = (d4 x0 x1)).trans ((e438 x0 x1) : (d4 x0 x1) = x1))
  intro ua ub
  exact (e439 ua ua).symm.trans (e439 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x2 x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
