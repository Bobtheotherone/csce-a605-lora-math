import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x1) (op x1 (op x1 x2))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x1) (op x1 (op x1 x2))) x0)) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c910) (op c910 (op c910 c911))) c900) = (op (op (op c910 c910) (op c910 (op c910 c911))) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x0 x0) (op x0 (op x0 x1))) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op x0 x0) (op x0 (op x0 x1))) x2)) x0) = x2)
    have s2_4 : (op (op (op c910 c910) (op c910 (op c910 c911))) c900) = (op (op (op c910 c910) (op c910 (op c910 c911))) c901) := (hyp : (op (op (op c910 c910) (op c910 (op c910 c911))) c900) = (op (op (op c910 c910) (op c910 (op c910 c911))) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op c910 (op (op (op c910 c910) (op c910 (op c910 c911))) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s2_4) : (op (op c910 (op (op (op c910 c910) (op c910 (op c910 c911))) c900)) c910) = (op (op c910 (op (op (op c910 c910) (op c910 (op c910 c911))) c901)) c910))).trans ((s2_3 c910 c911 c901) : (op (op c910 (op (op (op c910 c910) (op c910 (op c910 c911))) c901)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x1) (op x1 (op x1 x2))) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x1) (op x1 (op x1 x2))) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x1) (op x1 (op x1 x2))) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x1) (op x1 (op x1 x2))) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x1) (op x1 (op x1 x2))) x0) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x1) (op x1 (op x1 x2))) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x0 x0) (op x0 (op x0 x1))) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op x0 x0) (op x0 (op x0 x1))) x2)) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x0) (op x0 (op x0 x1))) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 x0) (op x0 (op x0 x1))) x2) x0 x1) = x2)
  have e8 : ∀ (x0 x1 x3 : M), (op (op (op x0 x0) (op x0 (op x0 x1))) (i1 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x0) (op x0 (op x0 x1))) h), (e6 x0 x1 h)⟩) (op (op (op x0 x0) (op x0 (op x0 x1))) (i1 x3 x0 x1)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e9⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x1) (op x1 (op x1 x2))) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x1) (op x1 (op x1 x2))) x0), fun x0 x1 x2 => rfl⟩
  have e10 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 (op x0 x1))) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e9 x2 x0 x1).symm : (op (op (op x0 x0) (op x0 (op x0 x1))) x2) = (d1 x2 x0 x1))
  have e12 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e9 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 x1) (op x1 (op x1 x2))) (i1 x0 x1 x2))).trans ((e8 x1 x2 x0) : (op (op (op x1 x1) (op x1 (op x1 x2))) (i1 x0 x1 x2)) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e10 x0 x2 x1).symm) : (op (op x0 (d1 x1 x0 x2)) x0) = (op (op x0 (op (op (op x0 x0) (op x0 (op x0 x2))) x1)) x0)).trans ((e4 x0 x2 x1) : (op (op x0 (op (op (op x0 x0) (op x0 (op x0 x2))) x1)) x0) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e16 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x0 x2)) x3 (e16 x0 (op x3 x0) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e18 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d2 x1 x0))
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (d1 x0 x1 x0)) x1)).trans ((e16 x1 x0 x0) : (op (op x1 (d1 x0 x1 x0)) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e17 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op x0 (d1 (op x1 x0) x0 x2)) = x1)
  have e23 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e16 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x0 x2) x3 (e16 x0 (op (op x0 x3) x0) x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (d1 (op (op x0 x1) x0) x0 x2) = x1)
  have e31 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) x0) = (op (op x1 x1) (op x1 (op x1 x2))) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e10 x1 x2 x0).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (op (op (op x1 x1) (op x1 (op x1 x2))) x0) x0)).trans ((e21 (op (op x1 x1) (op x1 (op x1 x2))) x0) : (d2 (op (op (op x1 x1) (op x1 (op x1 x2))) x0) x0) = (op (op x1 x1) (op x1 (op x1 x2)))))
  have e35 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1 x0))) (e19 x1 x0).symm) : (d2 (d2 x0 x1) (d1 x0 x1 x0)) = (d2 (op x1 (d1 x0 x1 x0)) (d1 x0 x1 x0))).trans ((e21 x1 (d1 x0 x1 x0)) : (d2 (op x1 (d1 x0 x1 x0)) (d1 x0 x1 x0)) = x1))
  have e41 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x1 x2))) (e22 x1 x0 x2).symm) : (d2 x0 (d1 (op x0 x1) x1 x2)) = (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2))).trans ((e21 x1 (d1 (op x0 x1) x1 x2)) : (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2)) = x1))
  have e46 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2)).trans ((e24 x1 (d1 x0 x1 x3) x2) : (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e52 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e46 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e12 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e72 : ∀ (x0 x2 x3 : M), (d1 (op x0 (d2 x0 x3)) (d2 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op x0 h) h x2), (e41 x0 h x2)⟩) (d1 (op x0 (d2 x0 x3)) (d2 x0 x3) x2) x3 (e41 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e73⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e74 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1 x1) = (d3 x1 x0) := fun x0 x1 => ((e73 x1 x0).symm : (d1 (op x0 x1) x1 x1) = (d3 x1 x0))
  have e75 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e73 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 x1) x1 x1))).trans ((e41 x0 x1 x1) : (d2 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e76 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e73 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e72 x0 (d2 x0 x1) x1) : (d1 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e81 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e75 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e20 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e85 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((e76 (d2 x0 x1) (d1 x0 x1 x0)).symm : (d1 x0 x1 x0) = (d3 (d2 (d2 x0 x1) (d1 x0 x1 x0)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e35 x0 x1)) : (d3 (d2 (d2 x0 x1) (d1 x0 x1 x0)) (d2 x0 x1)) = (d3 x1 (d2 x0 x1))))
  have e88 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((e74 (d2 x1 x0) x0).symm : (d3 x0 (d2 x1 x0)) = (d1 (op (d2 x1 x0) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e20 x1 x0)) : (d1 (op (d2 x1 x0) x0) x0 x0) = (d1 x1 x0 x0)))
  have e106 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d1 x0 x1 x1) := fun x0 x1 => (((e85 x0 x1) : (d1 x0 x1 x0) = (d3 x1 (d2 x0 x1))).trans ((e88 x1 x0) : (d3 x1 (d2 x0 x1)) = (d1 x0 x1 x1)))
  have e107 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e106 x0 x1).symm : (d1 x0 x1 x1) = (d1 x0 x1 x0)).trans ((e46 x0 x1 x0 x2) : (d1 x0 x1 x0) = (d1 x0 x1 x2)))
  have e199 : ∀ (x0 x1 x2 x3 : M), (op (d2 (d1 x0 x1 x2) x0) x3) = (d1 x3 x1 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x3)) (e31 x0 x1 x2)) : (op (d2 (d1 x0 x1 x2) x0) x3) = (op (op (op x1 x1) (op x1 (op x1 x2))) x3)).trans ((e10 x1 x2 x3) : (op (op (op x1 x1) (op x1 (op x1 x2))) x3) = (d1 x3 x1 x2)))
  have e210 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x1) x0) = (op (op x1 x1) (op x1 x2)) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 h x0)) (e107 x0 x1 (d3 x1 x2))) : (d2 (d1 x0 x1 x1) x0) = (d2 (d1 x0 x1 (d3 x1 x2)) x0)).trans ((e31 x0 x1 (d3 x1 x2)) : (d2 (d1 x0 x1 (d3 x1 x2)) x0) = (op (op x1 x1) (op x1 (op x1 (d3 x1 x2)))))).trans ((congrArg (fun (h : M) => (op (op x1 x1) (op x1 h))) (e81 x1 x2)) : (op (op x1 x1) (op x1 (op x1 (d3 x1 x2)))) = (op (op x1 x1) (op x1 x2))))
  have e241 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2) = (op (d2 x3 (i1 x3 x1 x4)) x0) := fun x0 x1 x2 x3 x4 => (((e199 (i1 x3 x1 x4) x1 x2 x0).symm : (d1 x0 x1 x2) = (op (d2 (d1 (i1 x3 x1 x4) x1 x2) (i1 x3 x1 x4)) x0)).trans ((congrArg (fun (h : M) => (op (d2 h (i1 x3 x1 x4)) x0)) (e52 x3 x1 x4 x2)) : (op (d2 (d1 (i1 x3 x1 x4) x1 x2) (i1 x3 x1 x4)) x0) = (op (d2 x3 (i1 x3 x1 x4)) x0)))
  have e244 : ∀ (x0 x1 x2 x3 : M), (d1 (d3 (d2 (d1 x0 x1 x2) x0) x3) x1 x2) = x3 := fun x0 x1 x2 x3 => (((e199 x0 x1 x2 (d3 (d2 (d1 x0 x1 x2) x0) x3)).symm : (d1 (d3 (d2 (d1 x0 x1 x2) x0) x3) x1 x2) = (op (d2 (d1 x0 x1 x2) x0) (d3 (d2 (d1 x0 x1 x2) x0) x3))).trans ((e81 (d2 (d1 x0 x1 x2) x0) x3) : (op (d2 (d1 x0 x1 x2) x0) (d3 (d2 (d1 x0 x1 x2) x0) x3)) = x3))
  have e327 : ∀ (x0 x1 x2 x4 : M), (d3 (d2 (d1 x0 x1 x2) x0) (d1 x4 x1 x2)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (d1 h x1 x2)) (fun (h : M) => ⟨(d3 (d2 (d1 x0 x1 x2) x0) h), (e244 x0 x1 x2 h)⟩) (d3 (d2 (d1 x0 x1 x2) x0) (d1 x4 x1 x2)) x4 (e244 x0 x1 x2 (d1 x4 x1 x2))
  obtain ⟨d4, e328⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (d3 (d2 (d1 x0 x1 x2) x0) x0) := ⟨fun x0 x1 x2 => (d3 (d2 (d1 x0 x1 x2) x0) x0), fun x0 x1 x2 => rfl⟩
  have e330 : ∀ (x0 x1 x2 : M), (d1 (d4 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e328 x0 x1 x2)) : (d1 (d4 x0 x1 x2) x1 x2) = (d1 (d3 (d2 (d1 x0 x1 x2) x0) x0) x1 x2)).trans ((e244 x0 x1 x2 x0) : (d1 (d3 (d2 (d1 x0 x1 x2) x0) x0) x1 x2) = x0))
  have e331 : ∀ (x0 x1 x2 : M), (d4 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e328 (d1 x0 x1 x2) x1 x2) : (d4 (d1 x0 x1 x2) x1 x2) = (d3 (d2 (d1 (d1 x0 x1 x2) x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e327 (d1 x0 x1 x2) x1 x2 x0) : (d3 (d2 (d1 (d1 x0 x1 x2) x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x0))
  have e354 : ∀ (x0 x1 x2 x3 : M), (d1 (d4 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e46 (d4 x0 x1 x2) x1 x2 x3).symm : (d1 (d4 x0 x1 x2) x1 x3) = (d1 (d4 x0 x1 x2) x1 x2)).trans ((e330 x0 x1 x2) : (d1 (d4 x0 x1 x2) x1 x2) = x0))
  have e382 : ∀ (x0 x1 x2 x3 x4 : M), (d4 (op (d2 x0 (i1 x0 x1 x2)) x3) x1 x4) = x3 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d4 h x1 x4)) (e241 x3 x1 x4 x0 x2).symm) : (d4 (op (d2 x0 (i1 x0 x1 x2)) x3) x1 x4) = (d4 (d1 x3 x1 x4) x1 x4)).trans ((e331 x3 x1 x4) : (d4 (d1 x3 x1 x4) x1 x4) = x3))
  obtain ⟨d5, e1341⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d2 x0 (i1 x0 x1 x0)) x0) := ⟨fun x0 x1 => (op (d2 x0 (i1 x0 x1 x0)) x0), fun x0 x1 => rfl⟩
  have e1343 : ∀ (x0 x1 x2 : M), (d4 (d5 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h x1 x2)) (e1341 x0 x1)) : (d4 (d5 x0 x1) x1 x2) = (d4 (op (d2 x0 (i1 x0 x1 x0)) x0) x1 x2)).trans ((e382 x0 x1 x0 x0 x2) : (d4 (op (d2 x0 (i1 x0 x1 x0)) x0) x1 x2) = x0))
  have e1354 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e1343 x0 x1 x0).symm) : (d1 x0 x1 x2) = (d1 (d4 (d5 x0 x1) x1 x0) x1 x2)).trans ((e354 (d5 x0 x1) x1 x0 x2) : (d1 (d4 (d5 x0 x1) x1 x0) x1 x2) = (d5 x0 x1)))
  obtain ⟨d6, e1457⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d3 (d2 (d5 x0 x1) x0) x0) := ⟨fun x0 x1 => (d3 (d2 (d5 x0 x1) x0) x0), fun x0 x1 => rfl⟩
  have e1458 : ∀ (x0 x1 : M), (d3 (d2 (d5 x0 x1) x0) x0) = (d6 x0 x1) := fun x0 x1 => ((e1457 x0 x1).symm : (d3 (d2 (d5 x0 x1) x0) x0) = (d6 x0 x1))
  have e1479 : ∀ (x0 x1 : M), (d2 (d5 x0 x1) x0) = (d2 x0 (d6 x0 x1)) := fun x0 x1 => (((e75 x0 (d2 (d5 x0 x1) x0)).symm : (d2 (d5 x0 x1) x0) = (d2 x0 (d3 (d2 (d5 x0 x1) x0) x0))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e1458 x0 x1)) : (d2 x0 (d3 (d2 (d5 x0 x1) x0) x0)) = (d2 x0 (d6 x0 x1))))
  have e1757 : ∀ (x0 x1 x2 : M), (d2 x0 (d6 x0 x1)) = (op (op x1 x1) (op x1 x2)) := fun x0 x1 x2 => ((((e1479 x0 x1).symm : (d2 x0 (d6 x0 x1)) = (d2 (d5 x0 x1) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e1354 x0 x1 x1).symm) : (d2 (d5 x0 x1) x0) = (d2 (d1 x0 x1 x1) x0))).trans ((e210 x0 x1 x2) : (d2 (d1 x0 x1 x1) x0) = (op (op x1 x1) (op x1 x2))))
  have e1765 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x1) = (d2 x2 (d6 x2 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e81 x0 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op x0 (d3 x0 x1)))).trans ((e1757 x2 x0 (d3 x0 x1)).symm : (op (op x0 x0) (op x0 (d3 x0 x1))) = (d2 x2 (d6 x2 x0))))
  have e1803 : ∀ (x0 x1 x2 : M), (d2 x0 (d6 x0 x1)) = x2 := fun x0 x1 x2 => (((e1765 x1 (d3 (op x1 x1) x2) x0).symm : (d2 x0 (d6 x0 x1)) = (op (op x1 x1) (d3 (op x1 x1) x2))).trans ((e81 (op x1 x1) x2) : (op (op x1 x1) (d3 (op x1 x1) x2)) = x2))
  intro ua ub
  exact (e1803 ua ua ua).symm.trans (e1803 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x1) (op x1 (op x1 x2))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
