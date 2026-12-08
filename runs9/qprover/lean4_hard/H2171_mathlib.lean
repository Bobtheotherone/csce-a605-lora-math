import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) (op x0 x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) (op x0 x2)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c900) (op c900 c911)) = (op (op c910 c901) (op c901 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) (op x1 x2)) x0) x0) = x1)
    have s2_4 : (op (op c910 c900) (op c900 c911)) = (op (op c910 c901) (op c901 c911)) := (hyp : (op (op c910 c900) (op c900 c911)) = (op (op c910 c901) (op c901 c911)))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op (op (op c910 c900) (op c900 c911)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s2_4) : (op (op (op (op c910 c900) (op c900 c911)) c910) c910) = (op (op (op (op c910 c901) (op c901 c911)) c910) c910))).trans ((s2_3 c910 c901 c911) : (op (op (op (op c910 c901) (op c901 c911)) c910) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (i1 x3 x1 x2)) (op (i1 x3 x1 x2) x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op x0 x2))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op x0 x2))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 x0) (op x0 x2)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 x0) (op x0 x2)) x1 x2) x0 (e2 x1 x2 (op (op x1 x0) (op x0 x2)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x1 x2)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) (op x1 x2)) x0) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) (op x1 x2)) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op x0 x1) (op x1 x2)) x0 x2) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op x0 (i1 x3 x0 x2)) (op (i1 x3 x0 x2) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x0 x2)) (fun (h : M) => ⟨(op (op x0 h) (op h x2)), (e6 x0 h x2)⟩) (op (op x0 (i1 x3 x0 x2)) (op (i1 x3 x0 x2) x2)) x3 (e6 x0 (i1 x3 x0 x2) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 x0) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x1 x2)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op x0 x1) (op x1 x2)) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 x0) (op x0 x2)) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op x1 x0) (op x0 x2)) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op x1 (i1 x0 x1 x2)) (op (i1 x0 x1 x2) x2))).trans ((e7 x1 x2 x0) : (op (op x1 (i1 x0 x1 x2)) (op (i1 x0 x1 x2) x2)) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e9 x1 x0 x2).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op x1 x0) (op x0 x2)) x1) x1)).trans ((e4 x1 x0 x2) : (op (op (op (op x1 x0) (op x0 x2)) x1) x1) = x0))
  have e17 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e16 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e16 (op x3 x1) x1 x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d2 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d2 x0 x1))
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e16 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e17 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e23 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e16 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e16 (op (op x3 x1) x1) x1 x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e23 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e25 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e16 (i1 x0 x1 x2) x1 x2).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e11 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e29 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 x0) x2) = (op x1 (op x0 x2)) := fun x0 x1 x2 => (((e9 (d2 x1 x0) x0 x2).symm : (d1 x0 (d2 x1 x0) x2) = (op (op (d2 x1 x0) x0) (op x0 x2))).trans ((congrArg (fun (h : M) => (op h (op x0 x2))) (e20 x1 x0)) : (op (op (d2 x1 x0) x0) (op x0 x2)) = (op x1 (op x0 x2))))
  have e32 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) (op x0 x2)) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x0 x2))) (e9 x1 x0 x2).symm) : (d2 (d1 x0 x1 x2) (op x0 x2)) = (d2 (op (op x1 x0) (op x0 x2)) (op x0 x2))).trans ((e21 (op x1 x0) (op x0 x2)) : (d2 (op (op x1 x0) (op x0 x2)) (op x0 x2)) = (op x1 x0)))
  have e36 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e21 (d1 x0 x1 x0) x1).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e19 x0 x1)) : (d2 (op (d1 x0 x1 x0) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e46 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e24 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e49 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e46 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e72 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => ((((e29 x1 x0 x2).symm : (op x0 (op x1 x2)) = (d1 x1 (d2 x0 x1) x2)).trans ((e46 x1 (d2 x0 x1) x3 x2).symm : (d1 x1 (d2 x0 x1) x2) = (d1 x1 (d2 x0 x1) x3))).trans ((e29 x1 x0 x3) : (d1 x1 (d2 x0 x1) x3) = (op x0 (op x1 x3))))
  have e74 : ∀ (x0 x1 x2 x3 : M), (i1 (op x0 (op x1 x2)) (d2 x0 x1) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (d2 x0 x1) x3)) (e29 x1 x0 x2).symm) : (i1 (op x0 (op x1 x2)) (d2 x0 x1) x3) = (i1 (d1 x1 (d2 x0 x1) x2) (d2 x0 x1) x3)).trans ((e49 x1 (d2 x0 x1) x2 x3) : (i1 (d1 x1 (d2 x0 x1) x2) (d2 x0 x1) x3) = x1))
  have e79 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (op x1 x2)) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => (((e72 (d2 x0 (op x1 x2)) x1 x2 x3).symm : (op (d2 x0 (op x1 x2)) (op x1 x3)) = (op (d2 x0 (op x1 x2)) (op x1 x2))).trans ((e20 x0 (op x1 x2)) : (op (d2 x0 (op x1 x2)) (op x1 x2)) = x0))
  have e118 : ∀ (x0 x1 x2 x3 : M), (op (d2 x0 (op (d2 x1 x2) x3)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (d2 x0 (op (d2 x1 x2) x3)) h)) (e20 x1 x2).symm) : (op (d2 x0 (op (d2 x1 x2) x3)) x1) = (op (d2 x0 (op (d2 x1 x2) x3)) (op (d2 x1 x2) x2))).trans ((e79 x0 (d2 x1 x2) x3 x2) : (op (d2 x0 (op (d2 x1 x2) x3)) (op (d2 x1 x2) x2)) = x0))
  have e155 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (op (d2 x1 x2) x3)) = (d2 x0 x1) := fun x0 x1 x2 x3 => (((e21 (d2 x0 (op (d2 x1 x2) x3)) x1).symm : (d2 x0 (op (d2 x1 x2) x3)) = (d2 (op (d2 x0 (op (d2 x1 x2) x3)) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e118 x0 x1 x2 x3)) : (d2 (op (d2 x0 (op (d2 x1 x2) x3)) x1) x1) = (d2 x0 x1)))
  have e199 : ∀ (x0 x1 : M), (d2 (d2 (d2 x0 x1) x1) (op x0 x0)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e36 x0 x1).symm) : (d2 (d2 (d2 x0 x1) x1) (op x0 x0)) = (d2 (d1 x0 x1 x0) (op x0 x0))).trans ((e32 x0 x1 x0) : (d2 (d1 x0 x1 x0) (op x0 x0)) = (op x1 x0)))
  have e209 : ∀ (x0 x1 x2 x3 : M), (i1 x0 (d2 (d2 x0 (op x1 x2)) x1) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (d2 (d2 x0 (op x1 x2)) x1) x3)) (e20 x0 (op x1 x2)).symm) : (i1 x0 (d2 (d2 x0 (op x1 x2)) x1) x3) = (i1 (op (d2 x0 (op x1 x2)) (op x1 x2)) (d2 (d2 x0 (op x1 x2)) x1) x3)).trans ((e74 (d2 x0 (op x1 x2)) x1 x2 x3) : (i1 (op (d2 x0 (op x1 x2)) (op x1 x2)) (d2 (d2 x0 (op x1 x2)) x1) x3) = x1))
  have e233 : ∀ (x0 x2 x3 x4 : M), (d2 (d2 x0 (op (i1 x0 x4 x3) x2)) (i1 x0 x4 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (i1 x0 h x3)) (fun (h : M) => ⟨(d2 (d2 x0 (op h x2)) h), (e209 x0 h x2 x3)⟩) (d2 (d2 x0 (op (i1 x0 x4 x3) x2)) (i1 x0 x4 x3)) x4 (e209 x0 (i1 x0 x4 x3) x2 x3)
  have e234 : ∀ (x0 x1 x2 x3 : M), (d2 (d2 x0 (op (i1 x0 x1 x2) x3)) (i1 x0 x1 x2)) = x1 := fun x0 x1 x2 x3 => ((e233 x0 x3 x2 x1) : (d2 (d2 x0 (op (i1 x0 x1 x2) x3)) (i1 x0 x1 x2)) = x1)
  have e1253 : ∀ (x0 x1 x2 x3 : M), (op (op (d2 x0 x1) x2) x3) = (op x0 x3) := fun x0 x1 x2 x3 => (((((e199 x3 (op (d2 x0 x1) x2)).symm : (op (op (d2 x0 x1) x2) x3) = (d2 (d2 (d2 x3 (op (d2 x0 x1) x2)) (op (d2 x0 x1) x2)) (op x3 x3))).trans ((congrArg (fun (h : M) => (d2 h (op x3 x3))) (e155 (d2 x3 (op (d2 x0 x1) x2)) x0 x1 x2)) : (d2 (d2 (d2 x3 (op (d2 x0 x1) x2)) (op (d2 x0 x1) x2)) (op x3 x3)) = (d2 (d2 (d2 x3 (op (d2 x0 x1) x2)) x0) (op x3 x3)))).trans ((congrArg (fun (h : M) => (d2 (d2 h x0) (op x3 x3))) (e155 x3 x0 x1 x2)) : (d2 (d2 (d2 x3 (op (d2 x0 x1) x2)) x0) (op x3 x3)) = (d2 (d2 (d2 x3 x0) x0) (op x3 x3)))).trans ((e199 x3 x0) : (d2 (d2 (d2 x3 x0) x0) (op x3 x3)) = (op x0 x3)))
  have e1299 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((e21 (op (d2 x0 x1) x2) x0).symm : (op (d2 x0 x1) x2) = (d2 (op (op (d2 x0 x1) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e1253 x0 x1 x2 x0)) : (d2 (op (op (d2 x0 x1) x2) x0) x0) = (d2 (op x0 x0) x0))).trans ((e21 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e1300 : ∀ (x0 x1 x2 x3 : M), (i1 (d2 x0 x1) x2 x3) = (op x0 x2) := fun x0 x1 x2 x3 => (((e25 (d2 x0 x1) x2 x3) : (i1 (d2 x0 x1) x2 x3) = (op (op (d2 x0 x1) x2) x2)).trans ((e1253 x0 x1 x2 x2) : (op (op (d2 x0 x1) x2) x2) = (op x0 x2)))
  have e1621 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (i1 h x1 x2)) (e234 x3 x0 x0 x0).symm) : (i1 x0 x1 x2) = (i1 (d2 (d2 x3 (op (i1 x3 x0 x0) x0)) (i1 x3 x0 x0)) x1 x2)).trans ((e1300 (d2 x3 (op (i1 x3 x0 x0) x0)) (i1 x3 x0 x0) x1 x2) : (i1 (d2 (d2 x3 (op (i1 x3 x0 x0) x0)) (i1 x3 x0 x0)) x1 x2) = (op (d2 x3 (op (i1 x3 x0 x0) x0)) x1))).trans ((e1299 x3 (op (i1 x3 x0 x0) x0) x1) : (op (d2 x3 (op (i1 x3 x0 x0) x0)) x1) = x3))
  intro ua ub
  exact (e1621 ua ua ua ua).symm.trans (e1621 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) (op x0 x2)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
