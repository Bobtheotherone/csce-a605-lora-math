import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x1 x2) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x1 x2) (op x0 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) (op x1 x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c910 c900) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op h (op (op c910 c900) (op c900 c910)))))) s2_4) : (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c910 c900) (op c900 c910))))) = (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c910 c900) (op c900 c910))))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c910 c900) h))))) s2_4) : (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c910 c900) (op c900 c910))))) = (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c910 c900) (op c901 c910))))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c910 c900) (op c901 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) (op x1 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) (op x1 x0))))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op (op x1 x2) (op x0 x1))) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op (op x1 x2) (op x0 x1))), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x1 x2) (op x0 x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e14 x0 x1 x2).symm : (op (op x0 x1) (op (op x1 x2) (op x0 x1))) = (d1 x0 x1 x2))
  have e22 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x1 x2) = (op x0 (op (op x1 x2) x0)) := fun x0 x1 x2 => ((((e15 (i1 x0 x1) x1 x2).symm : (d1 (i1 x0 x1) x1 x2) = (op (op (i1 x0 x1) x1) (op (op x1 x2) (op (i1 x0 x1) x1)))).trans ((congrArg (fun (h : M) => (op h (op (op x1 x2) (op (i1 x0 x1) x1)))) (e7 x0 x1)) : (op (op (i1 x0 x1) x1) (op (op x1 x2) (op (i1 x0 x1) x1))) = (op x0 (op (op x1 x2) (op (i1 x0 x1) x1))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x2) h))) (e7 x0 x1)) : (op x0 (op (op x1 x2) (op (i1 x0 x1) x1))) = (op x0 (op (op x1 x2) x0))))
  have e82 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (d1 h x0 x2)))) (e8 x1 x0).symm) : (op (op x0 x0) (op x0 (d1 x1 x0 x2))) = (op (op x0 x0) (op x0 (d1 (i1 (op x1 x0) x0) x0 x2)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (e22 (op x1 x0) x0 x2)) : (op (op x0 x0) (op x0 (d1 (i1 (op x1 x0) x0) x0 x2))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) (op x1 x0))))))).trans ((e6 x0 x1 x2) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x0 x2) (op x1 x0))))) = x1))
  have e83 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op (op x0 x0) x3) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e82 x0 h x2)⟩) (op x0 (d1 (op (op x0 x0) x3) x0 x2)) x3 (e82 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d2, e84⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e86 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e84 x1 x0)) : (op (op x0 x0) (d2 x1 x0)) = (op (op x0 x0) (op x0 (d1 x1 x0 x1)))).trans ((e82 x0 x1 x1) : (op (op x0 x0) (op x0 (d1 x1 x0 x1))) = x1))
  have e87 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e84 (op (op x0 x0) x1) x0) : (d2 (op (op x0 x0) x1) x0) = (op x0 (d1 (op (op x0 x0) x1) x0 (op (op x0 x0) x1)))).trans ((e83 x0 (op (op x0 x0) x1) x1) : (op x0 (d1 (op (op x0 x0) x1) x0 (op (op x0 x0) x1))) = x1))
  have e110 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x1 (d2 x1 x0)) := fun x0 x1 => (((e8 (op x0 x0) (d2 x1 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (d2 x1 x0)) (d2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (d2 x1 x0))) (e86 x0 x1)) : (i1 (op (op x0 x0) (d2 x1 x0)) (d2 x1 x0)) = (i1 x1 (d2 x1 x0))))
  have e129 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((e87 x0 (op x0 (d1 x1 x0 x2))).symm : (op x0 (d1 x1 x0 x2)) = (d2 (op (op x0 x0) (op x0 (d1 x1 x0 x2))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e82 x0 x1 x2)) : (d2 (op (op x0 x0) (op x0 (d1 x1 x0 x2))) x0) = (d2 x1 x0)))
  have e207 : ∀ (x0 x1 x2 : M), (d2 (op (i1 x0 (d2 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op h x2) x1)) (e110 x1 x0).symm) : (d2 (op (i1 x0 (d2 x0 x1)) x2) x1) = (d2 (op (op x1 x1) x2) x1)).trans ((e87 x1 x2) : (d2 (op (op x1 x1) x2) x1) = x2))
  have e240 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) (d1 x0 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d1 x0 x1 x2))) (e129 x1 x0 x2).symm) : (i1 (d2 x0 x1) (d1 x0 x1 x2)) = (i1 (op x1 (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e8 x1 (d1 x0 x1 x2)) : (i1 (op x1 (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x1))
  have e283 : ∀ (x0 x1 x3 : M), (op (i1 x0 (d2 x0 x1)) (d2 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(op (i1 x0 (d2 x0 x1)) h), (e207 x0 x1 h)⟩) (op (i1 x0 (d2 x0 x1)) (d2 x3 x1)) x3 (e207 x0 x1 (d2 x3 x1))
  obtain ⟨d3, e284⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (i1 x0 (d2 x0 x1)) x0) := ⟨fun x0 x1 => (op (i1 x0 (d2 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e286 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e284 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (i1 x0 (d2 x0 x1)) x0) x1)).trans ((e207 x0 x1 x0) : (d2 (op (i1 x0 (d2 x0 x1)) x0) x1) = x0))
  have e287 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e284 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1)) (d2 x0 x1))).trans ((e283 (d2 x0 x1) x1 x0) : (op (i1 (d2 x0 x1) (d2 (d2 x0 x1) x1)) (d2 x0 x1)) = x0))
  have e296 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e286 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d2 (d3 x1 x0) x0))).trans ((e86 x0 (d3 x1 x0)) : (op (op x0 x0) (d2 (d3 x1 x0) x0)) = (d3 x1 x0)))
  have e299 : ∀ (x0 x1 x2 : M), (i1 x0 (d1 (d3 x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (d1 (d3 x0 x1) x1 x2))) (e286 x0 x1).symm) : (i1 x0 (d1 (d3 x0 x1) x1 x2)) = (i1 (d2 (d3 x0 x1) x1) (d1 (d3 x0 x1) x1 x2))).trans ((e240 (d3 x0 x1) x1 x2) : (i1 (d2 (d3 x0 x1) x1) (d1 (d3 x0 x1) x1 x2)) = x1))
  have e375 : ∀ (x0 x2 x3 : M), (d1 (d3 x0 (i1 x0 x3)) (i1 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d1 (d3 x0 h) h x2), (e299 x0 h x2)⟩) (d1 (d3 x0 (i1 x0 x3)) (i1 x0 x3) x2) x3 (e299 x0 (i1 x0 x3) x2)
  obtain ⟨d4, e376⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (d3 x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (d3 x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e377 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1 x1) = (d4 x1 x0) := fun x0 x1 => ((e376 x1 x0).symm : (d1 (d3 x0 x1) x1 x1) = (d4 x1 x0))
  have e378 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e376 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (d1 (d3 x0 x1) x1 x1))).trans ((e299 x0 x1 x1) : (i1 x0 (d1 (d3 x0 x1) x1 x1)) = x1))
  have e379 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e376 (i1 x0 x1) x0) : (d4 (i1 x0 x1) x0) = (d1 (d3 x0 (i1 x0 x1)) (i1 x0 x1) (i1 x0 x1))).trans ((e375 x0 (i1 x0 x1) x1) : (d1 (d3 x0 (i1 x0 x1)) (i1 x0 x1) (i1 x0 x1)) = x1))
  have e389 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e378 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (i1 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e7 x1 (d4 x0 x1)) : (op (i1 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e398 : ∀ (x0 x1 : M), (d4 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x0 x1))) (e8 x0 x1).symm) : (d4 x0 (op x0 x1)) = (d4 (i1 (op x0 x1) x1) (op x0 x1))).trans ((e379 (op x0 x1) x1) : (d4 (i1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e404 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 x1 (d2 x0 x1)) := fun x0 x1 x2 => (((e379 (d2 x0 x1) (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d4 (i1 (d2 x0 x1) (d1 x0 x1 x2)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d4 h (d2 x0 x1))) (e240 x0 x1 x2)) : (d4 (i1 (d2 x0 x1) (d1 x0 x1 x2)) (d2 x0 x1)) = (d4 x1 (d2 x0 x1))))
  have e410 : ∀ (x0 x1 : M), (d4 x0 (d2 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((e377 (d2 x1 x0) x0).symm : (d4 x0 (d2 x1 x0)) = (d1 (d3 (d2 x1 x0) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e287 x1 x0)) : (d1 (d3 (d2 x1 x0) x0) x0 x0) = (d1 x1 x0 x0)))
  have e460 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e410 x1 x0).symm : (d1 x0 x1 x1) = (d4 x1 (d2 x0 x1))).trans ((e404 x0 x1 x2).symm : (d4 x1 (d2 x0 x1)) = (d1 x0 x1 x2)))
  have e461 : ∀ (x0 x1 x2 : M), (op x0 (d3 x0 x1)) = (d1 (i1 x0 x1) x1 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 h)) (e296 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op x0 (op (op x1 x1) x0))).trans ((e22 x0 x1 x1).symm : (op x0 (op (op x1 x1) x0)) = (d1 (i1 x0 x1) x1 x1))).trans ((e460 (i1 x0 x1) x1 x2) : (d1 (i1 x0 x1) x1 x1) = (d1 (i1 x0 x1) x1 x2)))
  have e705 : ∀ (x0 x1 x2 : M), (d4 x0 (d1 (i1 x0 x1) x1 x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 x0 h)) (e461 x0 x1 x2).symm) : (d4 x0 (d1 (i1 x0 x1) x1 x2)) = (d4 x0 (op x0 (d3 x0 x1)))).trans ((e398 x0 (d3 x0 x1)) : (d4 x0 (op x0 (d3 x0 x1))) = (d3 x0 x1)))
  have e835 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x2 x0) := fun x0 x1 x2 => ((((e398 x2 (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d4 x2 (op x2 (op (op x0 x1) x2)))).trans ((congrArg (fun (h : M) => (d4 x2 h)) (e22 x2 x0 x1).symm) : (d4 x2 (op x2 (op (op x0 x1) x2))) = (d4 x2 (d1 (i1 x2 x0) x0 x1)))).trans ((e705 x2 x0 x1) : (d4 x2 (d1 (i1 x2 x0) x0 x1)) = (d3 x2 x0)))
  have e862 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e389 x2 x0).symm) : (op x0 x1) = (op (op x2 (d4 x2 x0)) x1)).trans ((e835 x2 (d4 x2 x0) x1) : (op (op x2 (d4 x2 x0)) x1) = (d3 x1 x2)))
  have e878 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((e862 (i1 x2 x0) x0 x1).symm : (d3 x0 x1) = (op (i1 x2 x0) x0)).trans ((e7 x2 x0) : (op (i1 x2 x0) x0) = x2))
  intro ua ub
  exact (e878 ua ua ua).symm.trans (e878 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x1 x2) (op x0 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
