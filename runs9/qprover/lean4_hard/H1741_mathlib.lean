import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x3)) x1) x0) (op x1 x2)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x3)) x1) x0) (op x1 x2)) x1) := e0
  have j2 : ∀ (c910 c911 c912 c900 c901 : M), (op (op (op c910 (op c911 c912)) c910) c900) = (op (op (op c910 (op c911 c912)) c910) c901) → c900 = c901 := by
    intro c910 c911 c912 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) x0) x3) (op x0 x1)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op x1 x2)) x0) x3) (op x0 x1)) x0) = x3)
    have s2_4 : (op (op (op c910 (op c911 c912)) c910) c900) = (op (op (op c910 (op c911 c912)) c910) c901) := (hyp : (op (op (op c910 (op c911 c912)) c910) c900) = (op (op (op c910 (op c911 c912)) c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c911 c912 c900).symm : c900 = (op (op (op (op (op c910 (op c911 c912)) c910) c900) (op c910 c911)) c910)).trans ((congrArg (fun (h : M) => (op (op h (op c910 c911)) c910)) s2_4) : (op (op (op (op (op c910 (op c911 c912)) c910) c900) (op c910 c911)) c910) = (op (op (op (op (op c910 (op c911 c912)) c910) c901) (op c910 c911)) c910))).trans ((s2_3 c910 c911 c912 c901) : (op (op (op (op (op c910 (op c911 c912)) c910) c901) (op c910 c911)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M → M, ∀ (x1 x2 x3 x4 : M), (op (op (op x1 (op x2 x3)) x1) (i1 x4 x1 x2 x3)) = x4 :=
    ⟨fun x4 x1 x2 x3 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 (op x2 x3)) x1) x0)) (fun a b h => j2 x1 x2 x3 a b h) x4), fun x1 x2 x3 x4 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 (op x2 x3)) x1) x0)) (fun a b h => j2 x1 x2 x3 a b h) x4)⟩
  have e3 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op (op x1 (op x2 x3)) x1) x0) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => j2 x1 x2 x3 (i1 (op (op (op x1 (op x2 x3)) x1) x0) x1 x2 x3) x0 (e2 x1 x2 x3 (op (op (op x1 (op x2 x3)) x1) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) x0) x3) (op x0 x1)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op x1 x2)) x0) x3) (op x0 x1)) x0) = x3)
  have e6 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op (op x0 (op x1 x2)) x0) x3) x0 x1 x2) = x3 := fun x0 x1 x2 x3 => ((e3 x3 x0 x1 x2) : (i1 (op (op (op x0 (op x1 x2)) x0) x3) x0 x1 x2) = x3)
  have e9 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 x2)) x0) (i1 x4 x0 x1 x2)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (i1 h x0 x1 x2)) (fun (h : M) => ⟨(op (op (op x0 (op x1 x2)) x0) h), (e6 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 x2)) x0) (i1 x4 x0 x1 x2)) x4 (e6 x0 x1 x2 (i1 x4 x0 x1 x2))
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op (op (op x1 (op x2 x3)) x1) x0) := ⟨fun x0 x1 x2 x3 => (op (op (op x1 (op x2 x3)) x1) x0), fun x0 x1 x2 x3 => rfl⟩
  have e11 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) x0) x3) = (d1 x3 x0 x1 x2) := fun x0 x1 x2 x3 => ((e10 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) x0) x3) = (d1 x3 x0 x1 x2))
  have e13 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2 x3) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => (((e10 (i1 x0 x1 x2 x3) x1 x2 x3) : (d1 (i1 x0 x1 x2 x3) x1 x2 x3) = (op (op (op x1 (op x2 x3)) x1) (i1 x0 x1 x2 x3))).trans ((e9 x1 x2 x3 x0) : (op (op (op x1 (op x2 x3)) x1) (i1 x0 x1 x2 x3)) = x0))
  have e20 : ∀ (x0 x1 x2 x3 : M), (op (op (d1 x0 x1 x2 x3) (op x1 x2)) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e11 x1 x2 x3 x0).symm) : (op (op (d1 x0 x1 x2 x3) (op x1 x2)) x1) = (op (op (op (op (op x1 (op x2 x3)) x1) x0) (op x1 x2)) x1)).trans ((e4 x1 x2 x3 x0) : (op (op (op (op (op x1 (op x2 x3)) x1) x0) (op x1 x2)) x1) = x0))
  have e21 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op x4 x1) x1 x2 x3) (op x1 x2)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2 x3) (op x1 x2)), (e20 h x1 x2 x3)⟩) (op (d1 (op x4 x1) x1 x2 x3) (op x1 x2)) x4 (e20 (op x4 x1) x1 x2 x3)
  obtain ⟨d2, e22⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d1 x0 x1 x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e22 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0 x0) (op x1 x0)) x1)).trans ((e20 x0 x1 x0 x0) : (op (op (d1 x0 x1 x0 x0) (op x1 x0)) x1) = x0))
  have e25 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e22 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1) (op x0 x1)) (op x1 (op x0 x1)))).trans ((e21 x1 (op x0 x1) (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1) (op x0 x1)) (op x1 (op x0 x1))) = x0))
  have e26 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 x1) x1 x2 x3) (op x1 x2)) = x0 := fun x0 x1 x2 x3 => ((e21 x1 x2 x3 x0) : (op (d1 (op x0 x1) x1 x2 x3) (op x1 x2)) = x0)
  have e27 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op x4 (op x1 x2)) x1) x1 x2 x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h (op x1 x2)) x1)) (fun (h : M) => ⟨(d1 h x1 x2 x3), (e20 h x1 x2 x3)⟩) (d1 (op (op x4 (op x1 x2)) x1) x1 x2 x3) x4 (e20 (op (op x4 (op x1 x2)) x1) x1 x2 x3)
  have e28 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 x2)) x1) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => ((e27 x1 x2 x3 x0) : (d1 (op (op x0 (op x1 x2)) x1) x1 x2 x3) = x0)
  have e29 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2 x3) = (op (op x0 (op x1 x2)) x1) := fun x0 x1 x2 x3 => (((e20 (i1 x0 x1 x2 x3) x1 x2 x3).symm : (i1 x0 x1 x2 x3) = (op (op (d1 (i1 x0 x1 x2 x3) x1 x2 x3) (op x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e13 x0 x1 x2 x3)) : (op (op (d1 (i1 x0 x1 x2 x3) x1 x2 x3) (op x1 x2)) x1) = (op (op x0 (op x1 x2)) x1)))
  have e36 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x0) x2) = (d1 x2 x0 (d2 x1 x3) x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x2)) (e24 x1 x3).symm) : (op (op (op x0 x1) x0) x2) = (op (op (op x0 (op (d2 x1 x3) x3)) x0) x2)).trans ((e11 x0 (d2 x1 x3) x3 x2) : (op (op (op x0 (op (d2 x1 x3) x3)) x0) x2) = (d1 x2 x0 (d2 x1 x3) x3)))
  have e58 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 x1) x1 x2 x3) = (d2 x0 (op x1 x2)) := fun x0 x1 x2 x3 => (((e25 (d1 (op x0 x1) x1 x2 x3) (op x1 x2)).symm : (d1 (op x0 x1) x1 x2 x3) = (d2 (op (d1 (op x0 x1) x1 x2 x3) (op x1 x2)) (op x1 x2))).trans ((congrArg (fun (h : M) => (d2 h (op x1 x2))) (e26 x0 x1 x2 x3)) : (d2 (op (d1 (op x0 x1) x1 x2 x3) (op x1 x2)) (op x1 x2)) = (d2 x0 (op x1 x2))))
  have e67 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2 x3) = (d1 x0 x1 x2 x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x1 x2 x3)) (e20 x0 x1 x2 x4).symm) : (d1 x0 x1 x2 x3) = (d1 (op (op (d1 x0 x1 x2 x4) (op x1 x2)) x1) x1 x2 x3)).trans ((e28 (d1 x0 x1 x2 x4) x1 x2 x3) : (d1 (op (op (d1 x0 x1 x2 x4) (op x1 x2)) x1) x1 x2 x3) = (d1 x0 x1 x2 x4)))
  have e75 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (i1 x0 x1 x2 x3) x1 x2 x4) = x0 := fun x0 x1 x2 x3 x4 => (((e67 (i1 x0 x1 x2 x3) x1 x2 x3 x4).symm : (d1 (i1 x0 x1 x2 x3) x1 x2 x4) = (d1 (i1 x0 x1 x2 x3) x1 x2 x3)).trans ((e13 x0 x1 x2 x3) : (d1 (i1 x0 x1 x2 x3) x1 x2 x3) = x0))
  have e86 : ∀ (x0 x1 x2 x3 : M), (op (i1 x0 x0 x1 x2) x3) = (d1 x3 x0 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x3)) (e29 x0 x0 x1 x2)) : (op (i1 x0 x0 x1 x2) x3) = (op (op (op x0 (op x0 x1)) x0) x3)).trans ((e11 x0 x0 x1 x3) : (op (op (op x0 (op x0 x1)) x0) x3) = (d1 x3 x0 x0 x1)))
  have e125 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x0 x1 x2) = (d2 (d1 x3 x0 x0 x1) x3) := fun x0 x1 x2 x3 => (((e25 (i1 x0 x0 x1 x2) x3).symm : (i1 x0 x0 x1 x2) = (d2 (op (i1 x0 x0 x1 x2) x3) x3)).trans ((congrArg (fun (h : M) => (d2 h x3)) (e86 x0 x1 x2 x3)) : (d2 (op (i1 x0 x0 x1 x2) x3) x3) = (d2 (d1 x3 x0 x0 x1) x3)))
  have e154 : ∀ (x0 x1 x2 x3 x4 : M), (i1 x0 x0 x1 x2) = (d2 (d1 x3 x0 x0 x4) x3) := fun x0 x1 x2 x3 x4 => (((e125 x0 x1 x2 x3) : (i1 x0 x0 x1 x2) = (d2 (d1 x3 x0 x0 x1) x3)).trans ((congrArg (fun (h : M) => (d2 h x3)) (e67 x3 x0 x0 x1 x4)) : (d2 (d1 x3 x0 x0 x1) x3) = (d2 (d1 x3 x0 x0 x4) x3)))
  have e157 : ∀ (x0 x1 x2 x3 x4 : M), (i1 x0 x0 x1 x2) = (d2 x3 (i1 x3 x0 x0 x4)) := fun x0 x1 x2 x3 x4 => (((e125 x0 x1 x2 (i1 x3 x0 x0 x4)) : (i1 x0 x0 x1 x2) = (d2 (d1 (i1 x3 x0 x0 x4) x0 x0 x1) (i1 x3 x0 x0 x4))).trans ((congrArg (fun (h : M) => (d2 h (i1 x3 x0 x0 x4))) (e75 x3 x0 x0 x4 x1)) : (d2 (d1 (i1 x3 x0 x0 x4) x0 x0 x1) (i1 x3 x0 x0 x4)) = (d2 x3 (i1 x3 x0 x0 x4))))
  have e158 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 (d1 x0 x1 x1 x2) x0) x1 x2 x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2 x3)) (e125 x1 x2 x0 x0).symm) : (d1 (d2 (d1 x0 x1 x1 x2) x0) x1 x2 x3) = (d1 (i1 x1 x1 x2 x0) x1 x2 x3)).trans ((e75 x1 x1 x2 x0 x3) : (d1 (i1 x1 x1 x2 x0) x1 x2 x3) = x1))
  have e175 : ∀ (x0 x1 x2 x3 x4 : M), (i1 x0 x0 x1 x2) = (i1 x0 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((e125 x0 x1 x2 x0) : (i1 x0 x0 x1 x2) = (d2 (d1 x0 x0 x0 x1) x0)).trans ((e154 x0 x3 x4 x0 x1).symm : (d2 (d1 x0 x0 x0 x1) x0) = (i1 x0 x0 x3 x4)))
  have e179 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (i1 x0 x0 x1 x2) x0 x3 x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x0 x3 x4)) (e175 x0 x3 x0 x1 x2).symm) : (d1 (i1 x0 x0 x1 x2) x0 x3 x4) = (d1 (i1 x0 x0 x3 x0) x0 x3 x4)).trans ((e75 x0 x0 x3 x0 x4) : (d1 (i1 x0 x0 x3 x0) x0 x3 x4) = x0))
  have e272 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (d2 x0 (i1 x0 x0 x1 x2)) x0 x3 x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 (d2 h (i1 x0 x0 x1 x2)) x0 x3 x4)) (e179 x0 x1 x2 x0 x3).symm) : (d1 (d2 x0 (i1 x0 x0 x1 x2)) x0 x3 x4) = (d1 (d2 (d1 (i1 x0 x0 x1 x2) x0 x0 x3) (i1 x0 x0 x1 x2)) x0 x3 x4)).trans ((e158 (i1 x0 x0 x1 x2) x0 x3 x4) : (d1 (d2 (d1 (i1 x0 x0 x1 x2) x0 x0 x3) (i1 x0 x0 x1 x2)) x0 x3 x4) = x0))
  have e543 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x0) (i1 x0 x0 x2 x3)) = x0 := fun x0 x1 x2 x3 => (((e36 x0 x1 (i1 x0 x0 x2 x3) x0) : (op (op (op x0 x1) x0) (i1 x0 x0 x2 x3)) = (d1 (i1 x0 x0 x2 x3) x0 (d2 x1 x0) x0)).trans ((e179 x0 x2 x3 (d2 x1 x0) x0) : (d1 (i1 x0 x0 x2 x3) x0 (d2 x1 x0) x0) = x0))
  have e593 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x0) = (d2 x0 (i1 x0 x0 x2 x3)) := fun x0 x1 x2 x3 => (((e25 (op (op x0 x1) x0) (i1 x0 x0 x2 x3)).symm : (op (op x0 x1) x0) = (d2 (op (op (op x0 x1) x0) (i1 x0 x0 x2 x3)) (i1 x0 x0 x2 x3))).trans ((congrArg (fun (h : M) => (d2 h (i1 x0 x0 x2 x3))) (e543 x0 x1 x2 x3)) : (d2 (op (op (op x0 x1) x0) (i1 x0 x0 x2 x3)) (i1 x0 x0 x2 x3)) = (d2 x0 (i1 x0 x0 x2 x3))))
  have e635 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) (op x0 x2)) = x0 := fun x0 x1 x2 => ((((e58 (op x0 x1) x0 x2 x0).symm : (d2 (op x0 x1) (op x0 x2)) = (d1 (op (op x0 x1) x0) x0 x2 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x2 x0)) (e593 x0 x1 x0 x0)) : (d1 (op (op x0 x1) x0) x0 x2 x0) = (d1 (d2 x0 (i1 x0 x0 x0 x0)) x0 x2 x0))).trans ((e272 x0 x0 x0 x2 x0) : (d1 (d2 x0 (i1 x0 x0 x0 x0)) x0 x2 x0) = x0))
  have e667 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 (op x0 x2)) := fun x0 x1 x2 => (((e24 (op x0 x1) (op x0 x2)).symm : (op x0 x1) = (op (d2 (op x0 x1) (op x0 x2)) (op x0 x2))).trans ((congrArg (fun (h : M) => (op h (op x0 x2))) (e635 x0 x1 x2)) : (op (d2 (op x0 x1) (op x0 x2)) (op x0 x2)) = (op x0 (op x0 x2))))
  have e696 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x0 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e667 x0 x2 x1).symm) : (d2 (op x0 (op x0 x1)) x2) = (d2 (op x0 x2) x2)).trans ((e25 x0 x2) : (d2 (op x0 x2) x2) = x0))
  have e739 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x0 x1 x2) = x3 := fun x0 x1 x2 x3 => (((e157 x0 x1 x2 (op x3 (op x3 x0)) x0) : (i1 x0 x0 x1 x2) = (d2 (op x3 (op x3 x0)) (i1 (op x3 (op x3 x0)) x0 x0 x0))).trans ((e696 x3 x0 (i1 (op x3 (op x3 x0)) x0 x0 x0)) : (d2 (op x3 (op x3 x0)) (i1 (op x3 (op x3 x0)) x0 x0 x0)) = x3))
  intro ua ub
  exact (e739 ua ua ua ua).symm.trans (e739 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x3)) x1) x0) (op x1 x2)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
