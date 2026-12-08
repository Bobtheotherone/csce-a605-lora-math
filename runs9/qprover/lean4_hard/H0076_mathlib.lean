import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x0) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x0) (op x2 x1))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op (op c900 c900) (op c911 c910))) = (op (op c901 c910) (op (op c901 c901) (op c911 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op x2 x0))))) = x1)
    have s2_4 : (op (op c900 c910) (op (op c900 c900) (op c911 c910))) = (op (op c901 c910) (op (op c901 c901) (op c911 c910))) := (hyp : (op (op c900 c910) (op (op c900 c900) (op c911 c910))) = (op (op c901 c910) (op (op c901 c901) (op c911 c910))))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op c910 (op (op c900 c910) (op (op c900 c900) (op c911 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s2_4) : (op c910 (op c910 (op (op c900 c910) (op (op c900 c900) (op c911 c910))))) = (op c910 (op c910 (op (op c901 c910) (op (op c901 c901) (op c911 c910))))))).trans ((s2_3 c910 c901 c911) : (op c910 (op c910 (op (op c901 c910) (op (op c901 c901) (op c911 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) x1) (op (op (i1 x3 x1 x2) (i1 x3 x1 x2)) (op x2 x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op (op x0 x0) (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op (op x0 x0) (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) (op (op x0 x0) (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x0 x1) (op (op x0 x0) (op x2 x1))) x1 x2) x0 (e2 x1 x2 (op (op x0 x1) (op (op x0 x0) (op x2 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op x2 x0))))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) (op (op x0 x0) (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op (op x0 x1) (op (op x0 x0) (op x2 x1))) x1 x2) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) x1) (op (op (i1 x3 x1 x2) (i1 x3 x1 x2)) (op x2 x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op (op h h) (op x2 x1))), (e6 h x1 x2)⟩) (op (op (i1 x3 x1 x2) x1) (op (op (i1 x3 x1 x2) (i1 x3 x1 x2)) (op x2 x1))) x3 (e6 (i1 x3 x1 x2) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op (op x0 x0) (op x2 x1))) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op (op x0 x0) (op x2 x1))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x0) (op x2 x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x1) (op (op x0 x0) (op x2 x1))) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x0 x1) (op (op x0 x0) (op x2 x1))) x1 x2)).trans ((e6 x0 x1 x2) : (i1 (op (op x0 x1) (op (op x0 x0) (op x2 x1))) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (i1 x0 x1 x2) x1) (op (op (i1 x0 x1 x2) (i1 x0 x1 x2)) (op x2 x1)))).trans ((e7 x1 x2 x0) : (op (op (i1 x0 x1 x2) x1) (op (op (i1 x0 x1 x2) (i1 x0 x1 x2)) (op x2 x1))) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e9 x1 x0 x2).symm) : (op x0 (op x0 (d1 x1 x0 x2))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op x2 x0)))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op x1 x0) (op (op x1 x1) (op x2 x0))))) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x0 x3) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e17 x0 h x2)⟩) (op x0 (d1 (op x0 x3) x0 x2)) x3 (e17 x0 (op x0 x3) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e19 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d2 x1 x0))
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (d1 x1 x0 x1)))).trans ((e17 x0 x1 x1) : (op x0 (op x0 (d1 x1 x0 x1))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (d1 (op x0 x1) x0 (op x0 x1)))).trans ((e18 x0 (op x0 x1) x1) : (op x0 (d1 (op x0 x1) x0 (op x0 x1))) = x1))
  have e23 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x0 x1) x0 x2)) = x1 := fun x0 x1 x2 => ((e18 x0 x2 x1) : (op x0 (d1 (op x0 x1) x0 x2)) = x1)
  have e24 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 x3)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(d1 h x0 x2), (e17 x0 h x2)⟩) (d1 (op x0 (op x0 x3)) x0 x2) x3 (e17 x0 (op x0 (op x0 x3)) x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (d1 (op x0 (op x0 x1)) x0 x2) = x1)
  have e26 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op x1 (op x1 x0)) := fun x0 x1 x2 => (((e17 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op x1 (op x1 (d1 (i1 x0 x1 x2) x1 x2)))).trans ((congrArg (fun (h : M) => (op x1 (op x1 h))) (e11 x0 x1 x2)) : (op x1 (op x1 (d1 (i1 x0 x1 x2) x1 x2))) = (op x1 (op x1 x0))))
  have e35 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((e22 x0 (op x0 (d1 x1 x0 x2))).symm : (op x0 (d1 x1 x0 x2)) = (d2 (op x0 (op x0 (d1 x1 x0 x2))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e17 x0 x1 x2)) : (d2 (op x0 (op x0 (d1 x1 x0 x2))) x0) = (d2 x1 x0)))
  have e44 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x0 x2) = (d2 x1 x0) := fun x0 x1 x2 => (((e22 x0 (d1 (op x0 x1) x0 x2)).symm : (d1 (op x0 x1) x0 x2) = (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e23 x0 x1 x2)) : (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0) = (d2 x1 x0)))
  have e47 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) (op x0 x0) x2) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x0) x2)) (e9 x0 x0 x1).symm) : (d1 (d1 x0 x0 x1) (op x0 x0) x2) = (d1 (op (op x0 x0) (op (op x0 x0) (op x1 x0))) (op x0 x0) x2)).trans ((e25 (op x0 x0) (op x1 x0) x2) : (d1 (op (op x0 x0) (op (op x0 x0) (op x1 x0))) (op x0 x0) x2) = (op x1 x0)))
  have e49 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2)).trans ((e25 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2) = (d1 x0 x1 x3)))
  have e50 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e25 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op x1 (op x1 (d1 x0 x1 x0))) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op x1 h) x1 x2)) (e20 x1 x0)) : (d1 (op x1 (op x1 (d1 x0 x1 x0))) x1 x2) = (d1 (op x1 (d2 x0 x1)) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e21 x1 x0)) : (d1 (op x1 (d2 x0 x1)) x1 x2) = (d1 x0 x1 x2)))
  have e52 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e49 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e77 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e47 x1 x0 x0).symm : (op x0 x1) = (d1 (d1 x1 x1 x0) (op x1 x1) x0)).trans ((congrArg (fun (h : M) => (d1 h (op x1 x1) x0)) (e49 x1 x1 x2 x0).symm) : (d1 (d1 x1 x1 x0) (op x1 x1) x0) = (d1 (d1 x1 x1 x2) (op x1 x1) x0))).trans ((e47 x1 x2 x0) : (d1 (d1 x1 x1 x2) (op x1 x1) x0) = (op x2 x1)))
  have e78 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e47 x0 x0 x0).symm : (op x0 x0) = (d1 (d1 x0 x0 x0) (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0) x0)) (e50 x0 x0 x1)) : (d1 (d1 x0 x0 x0) (op x0 x0) x0) = (d1 (d1 x0 x0 x1) (op x0 x0) x0))).trans ((e47 x0 x1 x0) : (d1 (d1 x0 x0 x1) (op x0 x0) x0) = (op x1 x0)))
  have e86 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e77 x2 x1 x0).symm) : (d2 (op x0 x1) x2) = (d2 (op x2 x1) x2)).trans ((e22 x2 x1) : (d2 (op x2 x1) x2) = x1))
  have e87 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (op x3 (op x1 x0)) := fun x0 x1 x2 x3 => (((e26 x0 x1 x2) : (i1 x0 x1 x2) = (op x1 (op x1 x0))).trans ((e77 x1 (op x1 x0) x3) : (op x1 (op x1 x0)) = (op x3 (op x1 x0))))
  have e89 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 x2 x3)) = (d2 x1 x2) := fun x0 x1 x2 x3 => (((e77 x2 (d1 x1 x2 x3) x0).symm : (op x0 (d1 x1 x2 x3)) = (op x2 (d1 x1 x2 x3))).trans ((e35 x2 x1 x3) : (op x2 (d1 x1 x2 x3)) = (d2 x1 x2)))
  have e90 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 x1) x2 x3) = (d2 x1 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x2 x3)) (e77 x2 x1 x0).symm) : (d1 (op x0 x1) x2 x3) = (d1 (op x2 x1) x2 x3)).trans ((e44 x2 x1 x3) : (d1 (op x2 x1) x2 x3) = (d2 x1 x2)))
  have e94 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e9 x0 x1 x1).symm : (d1 x0 x1 x1) = (op (op x0 x1) (op (op x0 x0) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op (op x0 x0) h))) (e78 x1 x2)) : (op (op x0 x1) (op (op x0 x0) (op x1 x1))) = (op (op x0 x1) (op (op x0 x0) (op x2 x1))))).trans ((e9 x0 x1 x2) : (op (op x0 x1) (op (op x0 x0) (op x2 x1))) = (d1 x0 x1 x2)))
  have e118 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x0 x2) := fun x0 x1 x2 => (((e50 x0 x0 x1).symm : (d1 x0 x0 x1) = (d1 x0 x0 x0)).trans ((e94 x0 x0 x2) : (d1 x0 x0 x0) = (d1 x0 x0 x2)))
  have e132 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (i1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((((congrArg (fun (h : M) => (d1 h x3 x4)) (e87 x0 x1 x2 x3)) : (d1 (i1 x0 x1 x2) x3 x4) = (d1 (op x3 (op x1 x0)) x3 x4)).trans ((e44 x3 (op x1 x0) x4) : (d1 (op x3 (op x1 x0)) x3 x4) = (d2 (op x1 x0) x3))).trans ((e86 x1 x0 x3) : (d2 (op x1 x0) x3) = x0))
  have e140 : ∀ (x1 x2 x3 x4 x5 : M), (i1 (d1 x5 x3 x4) x1 x2) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (d1 h x3 x4)) (fun (h : M) => ⟨(i1 h x1 x2), (e132 h x1 x2 x3 x4)⟩) (i1 (d1 x5 x3 x4) x1 x2) x5 (e132 (d1 x5 x3 x4) x1 x2 x3 x4)
  have e141 : ∀ (x0 x1 x2 x3 x4 : M), (i1 (d1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((e140 x3 x4 x1 x2 x0) : (i1 (d1 x0 x1 x2) x3 x4) = x0)
  have e142 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2) = (d1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e52 x0 x3 x4 x0).symm) : (d1 x0 x1 x2) = (d1 (i1 (d1 x0 x3 x4) x3 x0) x1 x2)).trans ((e132 (d1 x0 x3 x4) x3 x0 x1 x2) : (d1 (i1 (d1 x0 x3 x4) x3 x0) x1 x2) = (d1 x0 x3 x4)))
  have e155 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x0 x1) = (i1 (op x1 x0) x2 x3) := fun x0 x1 x2 x3 => (((e141 (d1 x0 x0 x1) (op x0 x0) x0 x2 x3).symm : (d1 x0 x0 x1) = (i1 (d1 (d1 x0 x0 x1) (op x0 x0) x0) x2 x3)).trans ((congrArg (fun (h : M) => (i1 h x2 x3)) (e47 x0 x1 x0)) : (i1 (d1 (d1 x0 x0 x1) (op x0 x0) x0) x2 x3) = (i1 (op x1 x0) x2 x3)))
  have e162 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x0 x1) = (d1 x0 x2 x3) := fun x0 x1 x2 x3 => (((e118 x0 x0 x1).symm : (d1 x0 x0 x1) = (d1 x0 x0 x0)).trans ((e142 x0 x0 x0 x2 x3) : (d1 x0 x0 x0) = (d1 x0 x2 x3)))
  have e216 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => ((((e89 x0 x0 x0 x0).symm : (d2 x0 x0) = (op x0 (d1 x0 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e162 x0 x0 x1 x0)) : (op x0 (d1 x0 x0 x0)) = (op x0 (d1 x0 x1 x0)))).trans ((e89 x0 x0 x1 x0) : (op x0 (d1 x0 x1 x0)) = (d2 x0 x1)))
  have e546 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((e141 x0 x1 x0 x0 x0).symm : x0 = (i1 (d1 x0 x1 x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e9 x0 x1 x0).symm) : (i1 (d1 x0 x1 x0) x0 x0) = (i1 (op (op x0 x1) (op (op x0 x0) (op x0 x1))) x0 x0))).trans ((e155 (op (op x0 x0) (op x0 x1)) (op x0 x1) x0 x0).symm : (i1 (op (op x0 x1) (op (op x0 x0) (op x0 x1))) x0 x0) = (d1 (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1)) (op x0 x1)))).trans ((e90 (op x0 x0) (op x0 x1) (op (op x0 x0) (op x0 x1)) (op x0 x1)) : (d1 (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1)) (op x0 x1)) = (d2 (op x0 x1) (op (op x0 x0) (op x0 x1))))).trans ((e216 (op x0 x1) (op (op x0 x0) (op x0 x1))).symm : (d2 (op x0 x1) (op (op x0 x0) (op x0 x1))) = (d2 (op x0 x1) (op x0 x1)))).trans ((e86 x0 x1 (op x0 x1)) : (d2 (op x0 x1) (op x0 x1)) = x1))
  intro ua ub
  exact (e546 ua ua).symm.trans (e546 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x0) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
