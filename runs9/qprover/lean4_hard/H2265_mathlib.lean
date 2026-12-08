import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x0 x1) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x0 x1) x1)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c900) (op (op c900 c910) c910)) = (op (op (op c910 c911) c901) (op (op c901 c910) c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op (op x2 x0) x0)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op (op x2 x0) x0)) x0) x0) = x2)
    have s2_4 : (op (op (op c910 c911) c900) (op (op c900 c910) c910)) = (op (op (op c910 c911) c901) (op (op c901 c910) c910)) := (hyp : (op (op (op c910 c911) c900) (op (op c900 c910) c910)) = (op (op (op c910 c911) c901) (op (op c901 c910) c910)))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op (op c910 c911) c900) (op (op c900 c910) c910)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s2_4) : (op (op (op (op (op c910 c911) c900) (op (op c900 c910) c910)) c910) c910) = (op (op (op (op (op c910 c911) c901) (op (op c901 c910) c910)) c910) c910))).trans ((s2_3 c910 c911 c901) : (op (op (op (op (op c910 c911) c901) (op (op c901 c910) c910)) c910) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) (i1 x3 x1 x2)) (op (op (i1 x3 x1 x2) x1) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) (op (op x0 x1) x1))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) (op (op x0 x1) x1))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x2) x0) (op (op x0 x1) x1)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x2) x0) (op (op x0 x1) x1)) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x2) x0) (op (op x0 x1) x1)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op (op x2 x0) x0)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op (op x2 x0) x0)) x0) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x2) (op (op x2 x0) x0)) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 x1) x2) (op (op x2 x0) x0)) x0 x1) = x2)
  have e7 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (i1 x3 x0 x1)) (op (op (i1 x3 x0 x1) x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) h) (op (op h x0) x0)), (e6 x0 x1 h)⟩) (op (op (op x0 x1) (i1 x3 x0 x1)) (op (op (i1 x3 x0 x1) x0) x0)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x0) (op (op x0 x1) x1)) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) (op (op x0 x1) x1)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op (op x2 x0) x0)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op x0 x1) x2) (op (op x2 x0) x0)) = (d1 x2 x0 x1))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x2) x0) (op (op x0 x1) x1)) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op (op x1 x2) x0) (op (op x0 x1) x1)) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 x2) (i1 x0 x1 x2)) (op (op (i1 x0 x1 x2) x1) x1))).trans ((e7 x1 x2 x0) : (op (op (op x1 x2) (i1 x0 x1 x2)) (op (op (i1 x0 x1 x2) x1) x1)) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e9 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op (op x1 x2) x0) (op (op x0 x1) x1)) x1) x1)).trans ((e4 x1 x2 x0) : (op (op (op (op (op x1 x2) x0) (op (op x0 x1) x1)) x1) x1) = x0))
  have e18 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e17 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e17 (op x3 x1) x1 x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e18 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e18 x1 x2 x0) : (op (d1 (op x0 x1) x1 x2) x1) = x0)
  have e24 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e17 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e17 (op (op x3 x1) x1) x1 x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e24 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e26 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e17 (i1 x0 x1 x2) x1 x2).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e11 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e36 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e22 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e17 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) x1) x1) = (d2 x0 x1)))
  have e45 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e22 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d2 (op (d1 (op x0 x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e23 x0 x1 x2)) : (d2 (op (d1 (op x0 x1) x1 x2) x1) x1) = (d2 x0 x1)))
  have e49 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e25 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e52 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e49 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e53 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e49 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e61 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1 x2) (op (op x1 x0) x0)) = (d1 x1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 x0) x0))) (e26 x0 x1 x2)) : (op (i1 x0 x1 x2) (op (op x1 x0) x0)) = (op (op (op x0 x1) x1) (op (op x1 x0) x0))).trans ((e9 x0 x1 x1) : (op (op (op x0 x1) x1) (op (op x1 x0) x0)) = (d1 x1 x0 x1)))
  have e63 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x2) (i1 x2 x0 x3)) = (d1 x2 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x2) h)) (e26 x2 x0 x3)) : (op (op (op x0 x1) x2) (i1 x2 x0 x3)) = (op (op (op x0 x1) x2) (op (op x2 x0) x0))).trans ((e9 x0 x1 x2) : (op (op (op x0 x1) x2) (op (op x2 x0) x0)) = (d1 x2 x0 x1)))
  have e200 : ∀ (x0 x1 x2 x3 : M), (op (i1 x0 x1 x2) (i1 x1 x0 x3)) = (d1 x1 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (i1 x0 x1 x2) h)) (e26 x1 x0 x3)) : (op (i1 x0 x1 x2) (i1 x1 x0 x3)) = (op (i1 x0 x1 x2) (op (op x1 x0) x0))).trans ((e61 x0 x1 x2) : (op (i1 x0 x1 x2) (op (op x1 x0) x0)) = (d1 x1 x0 x1)))
  have e219 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (d2 (d1 x1 x0 x1) (i1 x1 x0 x3)) := fun x0 x1 x2 x3 => (((e22 (i1 x0 x1 x2) (i1 x1 x0 x3)).symm : (i1 x0 x1 x2) = (d2 (op (i1 x0 x1 x2) (i1 x1 x0 x3)) (i1 x1 x0 x3))).trans ((congrArg (fun (h : M) => (d2 h (i1 x1 x0 x3))) (e200 x0 x1 x2 x3)) : (d2 (op (i1 x0 x1 x2) (i1 x1 x0 x3)) (i1 x1 x0 x3)) = (d2 (d1 x1 x0 x1) (i1 x1 x0 x3))))
  have e236 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 (d1 x0 x1 x0) (i1 x0 x1 x2)) x0 x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0 x3)) (e219 x1 x0 x0 x2).symm) : (d1 (d2 (d1 x0 x1 x0) (i1 x0 x1 x2)) x0 x3) = (d1 (i1 x1 x0 x0) x0 x3)).trans ((e53 x1 x0 x0 x3) : (d1 (i1 x1 x0 x0) x0 x3) = x1))
  obtain ⟨d3, e297⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (d1 x1 x0 x1) (i1 x1 x0 x0)) := ⟨fun x0 x1 => (d2 (d1 x1 x0 x1) (i1 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e298 : ∀ (x0 x1 : M), (d2 (d1 x0 x1 x0) (i1 x0 x1 x1)) = (d3 x1 x0) := fun x0 x1 => ((e297 x1 x0).symm : (d2 (d1 x0 x1 x0) (i1 x0 x1 x1)) = (d3 x1 x0))
  have e299 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e297 x0 x1)) : (d1 (d3 x0 x1) x1 x2) = (d1 (d2 (d1 x1 x0 x1) (i1 x1 x0 x0)) x1 x2)).trans ((e236 x1 x0 x0 x2) : (d1 (d2 (d1 x1 x0 x1) (i1 x1 x0 x0)) x1 x2) = x0))
  have e321 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e299 x0 x1 x0).symm) : (i1 x0 x1 x2) = (i1 (d1 (d3 x0 x1) x1 x0) x1 x2)).trans ((e52 (d3 x0 x1) x1 x0 x2) : (i1 (d1 (d3 x0 x1) x1 x0) x1 x2) = (d3 x0 x1)))
  have e322 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e36 (d3 x0 x1) x1 x0).symm : (d2 (d3 x0 x1) x1) = (op (d1 (d3 x0 x1) x1 x0) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e299 x0 x1 x0)) : (op (d1 (d3 x0 x1) x1 x0) x1) = (op x0 x1)))
  have e369 : ∀ (x0 x1 : M), (d2 (d1 x0 x1 x0) (d3 x0 x1)) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d1 x0 x1 x0) h)) (e321 x0 x1 x1).symm) : (d2 (d1 x0 x1 x0) (d3 x0 x1)) = (d2 (d1 x0 x1 x0) (i1 x0 x1 x1))).trans ((e298 x0 x1) : (d2 (d1 x0 x1 x0) (i1 x0 x1 x1)) = (d3 x1 x0)))
  have e371 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) (d3 x0 x1)) = (d3 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d3 x0 x1))) (e49 x0 x1 x0 x2).symm) : (d2 (d1 x0 x1 x2) (d3 x0 x1)) = (d2 (d1 x0 x1 x0) (d3 x0 x1))).trans ((e369 x0 x1) : (d2 (d1 x0 x1 x0) (d3 x0 x1)) = (d3 x1 x0)))
  have e379 : ∀ (x0 x1 : M), (d2 x0 (d3 (d3 x0 x1) x1)) = (d3 x1 (d3 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d3 (d3 x0 x1) x1))) (e299 x0 x1 (d3 x0 x1)).symm) : (d2 x0 (d3 (d3 x0 x1) x1)) = (d2 (d1 (d3 x0 x1) x1 (d3 x0 x1)) (d3 (d3 x0 x1) x1))).trans ((e369 (d3 x0 x1) x1) : (d2 (d1 (d3 x0 x1) x1 (d3 x0 x1)) (d3 (d3 x0 x1) x1)) = (d3 x1 (d3 x0 x1))))
  have e416 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (d3 x2 x0)) = (d1 x2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x2) h)) (e321 x2 x0 x0).symm) : (op (op (op x0 x1) x2) (d3 x2 x0)) = (op (op (op x0 x1) x2) (i1 x2 x0 x0))).trans ((e63 x0 x1 x2 x0) : (op (op (op x0 x1) x2) (i1 x2 x0 x0)) = (d1 x2 x0 x1)))
  have e418 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x0 x2) := fun x0 x1 x2 => ((((e22 (op (op x0 x1) x2) (d3 x2 x0)).symm : (op (op x0 x1) x2) = (d2 (op (op (op x0 x1) x2) (d3 x2 x0)) (d3 x2 x0))).trans ((congrArg (fun (h : M) => (d2 h (d3 x2 x0))) (e416 x0 x1 x2)) : (d2 (op (op (op x0 x1) x2) (d3 x2 x0)) (d3 x2 x0)) = (d2 (d1 x2 x0 x1) (d3 x2 x0)))).trans ((e371 x2 x0 x1) : (d2 (d1 x2 x0 x1) (d3 x2 x0)) = (d3 x0 x2)))
  have e428 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e322 x0 x1).symm : (op x0 x1) = (d2 (d3 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e418 x0 x2 x1).symm) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 x2) x1) x1))).trans ((e22 (op x0 x2) x1) : (d2 (op (op x0 x2) x1) x1) = (op x0 x2)))
  have e430 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e45 (op x0 x1) x2 x0).symm : (d2 (op x0 x1) x2) = (d1 (op (op x0 x1) x2) x2 x0)).trans ((congrArg (fun (h : M) => (d1 h x2 x0)) (e418 x0 x1 x2)) : (d1 (op (op x0 x1) x2) x2 x0) = (d1 (d3 x0 x2) x2 x0))).trans ((e299 x0 x2 x0) : (d1 (d3 x0 x2) x2 x0) = x0))
  have e439 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => ((((e418 x0 x0 x1).symm : (d3 x0 x1) = (op (op x0 x0) x1)).trans ((e428 (op x0 x0) x1 x2) : (op (op x0 x0) x1) = (op (op x0 x0) x2))).trans ((e418 x0 x0 x2) : (op (op x0 x0) x2) = (d3 x0 x2)))
  have e451 : ∀ (x0 x1 x2 : M), (d3 x0 (d3 (op x1 x2) x0)) = x1 := fun x0 x1 x2 => (((e379 (op x1 x2) x0).symm : (d3 x0 (d3 (op x1 x2) x0)) = (d2 (op x1 x2) (d3 (d3 (op x1 x2) x0) x0))).trans ((e430 x1 x2 (d3 (d3 (op x1 x2) x0) x0)) : (d2 (op x1 x2) (d3 (d3 (op x1 x2) x0) x0)) = x1))
  have e546 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((e439 x0 (d3 (op x2 x0) x0) x1).symm : (d3 x0 x1) = (d3 x0 (d3 (op x2 x0) x0))).trans ((e451 x0 x2 x0) : (d3 x0 (d3 (op x2 x0) x0)) = x2))
  intro ua ub
  exact (e546 ua ua ua).symm.trans (e546 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op (op x0 x1) x1)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
