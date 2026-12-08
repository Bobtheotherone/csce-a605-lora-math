import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op x1 (op x0 x1))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op x1 (op x0 x1))) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c900) (op c910 (op c900 c910))) = (op (op (op c910 c911) c901) (op c910 (op c901 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 (op x2 x0))) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op x0 (op x2 x0))) x0) x0) = x2)
    have s2_4 : (op (op (op c910 c911) c900) (op c910 (op c900 c910))) = (op (op (op c910 c911) c901) (op c910 (op c901 c910))) := (hyp : (op (op (op c910 c911) c900) (op c910 (op c900 c910))) = (op (op (op c910 c911) c901) (op c910 (op c901 c910))))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c911 c900).symm : c900 = (op (op (op (op (op c910 c911) c900) (op c910 (op c900 c910))) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s2_4) : (op (op (op (op (op c910 c911) c900) (op c910 (op c900 c910))) c910) c910) = (op (op (op (op (op c910 c911) c901) (op c910 (op c901 c910))) c910) c910))).trans ((s2_3 c910 c911 c901) : (op (op (op (op (op c910 c911) c901) (op c910 (op c901 c910))) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) (i1 x3 x1 x2)) (op x1 (op (i1 x3 x1 x2) x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) (op x1 (op x0 x1)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) (op x1 (op x0 x1)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x2) x0) (op x1 (op x0 x1))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x2) x0) (op x1 (op x0 x1))) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x2) x0) (op x1 (op x0 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 (op x2 x0))) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op x0 (op x2 x0))) x0) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x1) x2) (op x0 (op x2 x0))) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op (op x0 x1) x2) (op x0 (op x2 x0))) x0 x1) = x2)
  have e7 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (i1 x3 x0 x1)) (op x0 (op (i1 x3 x0 x1) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) h) (op x0 (op h x0))), (e6 x0 x1 h)⟩) (op (op (op x0 x1) (i1 x3 x0 x1)) (op x0 (op (i1 x3 x0 x1) x0))) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x0) (op x1 (op x0 x1))) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) (op x1 (op x0 x1))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x0 (op x2 x0))) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op x0 x1) x2) (op x0 (op x2 x0))) = (d1 x2 x0 x1))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op x1 x2) (i1 x0 x1 x2)) (op x1 (op (i1 x0 x1 x2) x1)))).trans ((e7 x1 x2 x0) : (op (op (op x1 x2) (i1 x0 x1 x2)) (op x1 (op (i1 x0 x1 x2) x1))) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e9 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op (op x1 x2) x0) (op x1 (op x0 x1))) x1) x1)).trans ((e4 x1 x2 x0) : (op (op (op (op (op x1 x2) x0) (op x1 (op x0 x1))) x1) x1) = x0))
  have e18 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e17 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e17 (op x3 x1) x1 x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d2 x0 x1) := fun x0 x1 => ((e19 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d2 x0 x1))
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e17 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e18 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e23 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x1 x2) x1) = x0 := fun x0 x1 x2 => ((e18 x1 x2 x0) : (op (d1 (op x0 x1) x1 x2) x1) = x0)
  have e24 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e17 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e17 (op (op x3 x1) x1) x1 x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e24 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e26 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x0 x1) x1) := fun x0 x1 x2 => (((e17 (i1 x0 x1 x2) x1 x2).symm : (i1 x0 x1 x2) = (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e11 x0 x1 x2)) : (op (op (d1 (i1 x0 x1 x2) x1 x2) x1) x1) = (op (op x0 x1) x1)))
  have e34 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) (op x1 (op x0 x1))) = (op (op x1 x2) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 (op x0 x1)))) (e9 x1 x2 x0).symm) : (d2 (d1 x0 x1 x2) (op x1 (op x0 x1))) = (d2 (op (op (op x1 x2) x0) (op x1 (op x0 x1))) (op x1 (op x0 x1)))).trans ((e22 (op (op x1 x2) x0) (op x1 (op x0 x1))) : (d2 (op (op (op x1 x2) x0) (op x1 (op x0 x1))) (op x1 (op x0 x1))) = (op (op x1 x2) x0)))
  have e35 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e22 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e17 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) x1) x1) = (d2 x0 x1)))
  have e38 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e22 (d1 x0 x1 x0) x1).symm : (d1 x0 x1 x0) = (d2 (op (d1 x0 x1 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e20 x0 x1)) : (d2 (op (d1 x0 x1 x0) x1) x1) = (d2 (d2 x0 x1) x1)))
  have e44 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d2 x0 x1) := fun x0 x1 x2 => (((e22 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d2 (op (d1 (op x0 x1) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e23 x0 x1 x2)) : (d2 (op (d1 (op x0 x1) x1 x2) x1) x1) = (d2 x0 x1)))
  have e48 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e25 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e52 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e48 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e60 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1 x2) (op x0 (op x1 x0))) = (d1 x1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x0 (op x1 x0)))) (e26 x0 x1 x2)) : (op (i1 x0 x1 x2) (op x0 (op x1 x0))) = (op (op (op x0 x1) x1) (op x0 (op x1 x0)))).trans ((e9 x0 x1 x1) : (op (op (op x0 x1) x1) (op x0 (op x1 x0))) = (d1 x1 x0 x1)))
  have e196 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d2 (d1 x1 x0 x1) (op x0 (op x1 x0))) := fun x0 x1 x2 => (((e22 (i1 x0 x1 x2) (op x0 (op x1 x0))).symm : (i1 x0 x1 x2) = (d2 (op (i1 x0 x1 x2) (op x0 (op x1 x0))) (op x0 (op x1 x0)))).trans ((congrArg (fun (h : M) => (d2 h (op x0 (op x1 x0)))) (e60 x0 x1 x2)) : (d2 (op (i1 x0 x1 x2) (op x0 (op x1 x0))) (op x0 (op x1 x0))) = (d2 (d1 x1 x0 x1) (op x0 (op x1 x0)))))
  have e217 : ∀ (x0 x1 x2 : M), (d1 (d2 (d1 x0 x1 x0) (op x1 (op x0 x1))) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e196 x1 x0 x0).symm) : (d1 (d2 (d1 x0 x1 x0) (op x1 (op x0 x1))) x0 x2) = (d1 (i1 x1 x0 x0) x0 x2)).trans ((e52 x1 x0 x0 x2) : (d1 (i1 x1 x0 x0) x0 x2) = x1))
  have e273 : ∀ (x0 x2 x3 : M), (d2 (d1 x0 (d1 x3 x0 x2) x0) (op (d1 x3 x0 x2) (op x0 (d1 x3 x0 x2)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x0 x2)) (fun (h : M) => ⟨(d2 (d1 x0 h x0) (op h (op x0 h))), (e217 x0 h x2)⟩) (d2 (d1 x0 (d1 x3 x0 x2) x0) (op (d1 x3 x0 x2) (op x0 (d1 x3 x0 x2)))) x3 (e217 x0 (d1 x3 x0 x2) x2)
  obtain ⟨d3, e274⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (d1 x1 x0 x1) (op x0 (op x1 x0))) := ⟨fun x0 x1 => (d2 (d1 x1 x0 x1) (op x0 (op x1 x0))), fun x0 x1 => rfl⟩
  have e275 : ∀ (x0 x1 : M), (d2 (d1 x0 x1 x0) (op x1 (op x0 x1))) = (d3 x1 x0) := fun x0 x1 => ((e274 x1 x0).symm : (d2 (d1 x0 x1 x0) (op x1 (op x0 x1))) = (d3 x1 x0))
  have e276 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e274 x0 x1)) : (d1 (d3 x0 x1) x1 x2) = (d1 (d2 (d1 x1 x0 x1) (op x0 (op x1 x0))) x1 x2)).trans ((e217 x1 x0 x2) : (d1 (d2 (d1 x1 x0 x1) (op x0 (op x1 x0))) x1 x2) = x0))
  have e277 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2) x1) = x0 := fun x0 x1 x2 => (((e274 (d1 x0 x1 x2) x1) : (d3 (d1 x0 x1 x2) x1) = (d2 (d1 x1 (d1 x0 x1 x2) x1) (op (d1 x0 x1 x2) (op x1 (d1 x0 x1 x2))))).trans ((e273 x1 x2 x0) : (d2 (d1 x1 (d1 x0 x1 x2) x1) (op (d1 x0 x1 x2) (op x1 (d1 x0 x1 x2)))) = x0))
  have e302 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e35 (d3 x0 x1) x1 x0).symm : (d2 (d3 x0 x1) x1) = (op (d1 (d3 x0 x1) x1 x0) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e276 x0 x1 x0)) : (op (d1 (d3 x0 x1) x1 x0) x1) = (op x0 x1)))
  have e309 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e44 x0 x1 x0).symm) : (d3 (d2 x0 x1) x1) = (d3 (d1 (op x0 x1) x1 x0) x1)).trans ((e277 (op x0 x1) x1 x0) : (d3 (d1 (op x0 x1) x1 x0) x1) = (op x0 x1)))
  have e315 : ∀ (x0 x1 : M), (op (d3 x0 x1) (op x0 (op x1 x0))) = (d1 x1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 (op x1 x0)))) (e275 x1 x0).symm) : (op (d3 x0 x1) (op x0 (op x1 x0))) = (op (d2 (d1 x1 x0 x1) (op x0 (op x1 x0))) (op x0 (op x1 x0)))).trans ((e21 (d1 x1 x0 x1) (op x0 (op x1 x0))) : (op (d2 (d1 x1 x0 x1) (op x0 (op x1 x0))) (op x0 (op x1 x0))) = (d1 x1 x0 x1)))
  have e316 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) (op x1 (op x0 x1))) = (d3 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 (op x0 x1)))) (e48 x0 x1 x0 x2).symm) : (d2 (d1 x0 x1 x2) (op x1 (op x0 x1))) = (d2 (d1 x0 x1 x0) (op x1 (op x0 x1)))).trans ((e275 x0 x1) : (d2 (d1 x0 x1 x0) (op x1 (op x0 x1))) = (d3 x1 x0)))
  have e355 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d3 (op x0 x1) x1) := fun x0 x1 => (((e309 (d3 x0 x1) x1).symm : (op (d3 x0 x1) x1) = (d3 (d2 (d3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e302 x0 x1)) : (d3 (d2 (d3 x0 x1) x1) x1) = (d3 (op x0 x1) x1)))
  have e370 : ∀ (x0 x1 : M), (op (d3 x0 (d3 x1 x0)) (op x0 (d3 (op x1 x0) x0))) = x1 := fun x0 x1 => ((((((congrArg (fun (h : M) => (op (d3 x0 (d3 x1 x0)) (op x0 h))) (e355 x1 x0).symm) : (op (d3 x0 (d3 x1 x0)) (op x0 (d3 (op x1 x0) x0))) = (op (d3 x0 (d3 x1 x0)) (op x0 (op (d3 x1 x0) x0)))).trans ((e315 x0 (d3 x1 x0)) : (op (d3 x0 (d3 x1 x0)) (op x0 (op (d3 x1 x0) x0))) = (d1 (d3 x1 x0) x0 (d3 x1 x0)))).trans ((e38 (d3 x1 x0) x0) : (d1 (d3 x1 x0) x0 (d3 x1 x0)) = (d2 (d2 (d3 x1 x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e302 x1 x0)) : (d2 (d2 (d3 x1 x0) x0) x0) = (d2 (op x1 x0) x0))).trans ((e22 x1 x0) : (d2 (op x1 x0) x0) = x1))
  have e448 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x0 x2) := fun x0 x1 x2 => (((e34 x2 x0 x1).symm : (op (op x0 x1) x2) = (d2 (d1 x2 x0 x1) (op x0 (op x2 x0)))).trans ((e316 x2 x0 x1) : (d2 (d1 x2 x0 x1) (op x0 (op x2 x0))) = (d3 x0 x2)))
  have e449 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1) x2) = (op x0 x2) := fun x0 x1 x2 => (((e448 (d2 x0 x1) x1 x2).symm : (d3 (d2 x0 x1) x2) = (op (op (d2 x0 x1) x1) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e21 x0 x1)) : (op (op (d2 x0 x1) x1) x2) = (op x0 x2)))
  have e450 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e302 x0 x1).symm : (op x0 x1) = (d2 (d3 x0 x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e448 x0 x2 x1).symm) : (d2 (d3 x0 x1) x1) = (d2 (op (op x0 x2) x1) x1))).trans ((e22 (op x0 x2) x1) : (d2 (op (op x0 x2) x1) x1) = (op x0 x2)))
  have e471 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e450 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) x1)).trans ((e21 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e597 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => (((((e448 x0 (d3 x1 (d2 x0 x0)) x0).symm : (d3 x0 x0) = (op (op x0 (d3 x1 (d2 x0 x0))) x0)).trans ((congrArg (fun (h : M) => (op (op x0 (d3 x1 (d2 x0 x0))) h)) (e471 x0 x0 (d3 (op x1 (d2 x0 x0)) (d2 x0 x0))).symm) : (op (op x0 (d3 x1 (d2 x0 x0))) x0) = (op (op x0 (d3 x1 (d2 x0 x0))) (op (d2 x0 x0) (d3 (op x1 (d2 x0 x0)) (d2 x0 x0)))))).trans ((congrArg (fun (h : M) => (op h (op (d2 x0 x0) (d3 (op x1 (d2 x0 x0)) (d2 x0 x0))))) (e449 x0 x0 (d3 x1 (d2 x0 x0))).symm) : (op (op x0 (d3 x1 (d2 x0 x0))) (op (d2 x0 x0) (d3 (op x1 (d2 x0 x0)) (d2 x0 x0)))) = (op (d3 (d2 x0 x0) (d3 x1 (d2 x0 x0))) (op (d2 x0 x0) (d3 (op x1 (d2 x0 x0)) (d2 x0 x0)))))).trans ((e370 (d2 x0 x0) x1) : (op (d3 (d2 x0 x0) (d3 x1 (d2 x0 x0))) (op (d2 x0 x0) (d3 (op x1 (d2 x0 x0)) (d2 x0 x0)))) = x1))
  intro ua ub
  exact (e597 ua ua).symm.trans (e597 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op x1 (op x0 x1))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
