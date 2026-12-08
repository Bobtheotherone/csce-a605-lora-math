import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op x1 x0) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op x1 x0) x1) (op x2 x1))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op (op c910 c900) c910) (op c911 c910))) = (op c901 (op (op (op c910 c901) c910) (op c911 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op (op x0 x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op (op x0 x1) x0) (op x2 x0))))) = x1)
    have s2_4 : (op c900 (op (op (op c910 c900) c910) (op c911 c910))) = (op c901 (op (op (op c910 c901) c910) (op c911 c910))) := (hyp : (op c900 (op (op (op c910 c900) c910) (op c911 c910))) = (op c901 (op (op (op c910 c901) c910) (op c911 c910))))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op c910 (op c900 (op (op (op c910 c900) c910) (op c911 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s2_4) : (op c910 (op c910 (op c900 (op (op (op c910 c900) c910) (op c911 c910))))) = (op c910 (op c910 (op c901 (op (op (op c910 c901) c910) (op c911 c910))))))).trans ((s2_3 c910 c901 c911) : (op c910 (op c910 (op c901 (op (op (op c910 c901) c910) (op c911 c910))))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op (op x1 (i1 x3 x1 x2)) x1) (op x2 x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op (op x1 x0) x1) (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op (op x1 x0) x1) (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op (op x1 x0) x1) (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op (op x1 x0) x1) (op x2 x1))) x1 x2) x0 (e2 x1 x2 (op x0 (op (op (op x1 x0) x1) (op x2 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op (op x0 x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op (op x0 x1) x0) (op x2 x0))))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op (op x1 x0) x1) (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op x0 (op (op (op x1 x0) x1) (op x2 x1))) x1 x2) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op (op x1 (i1 x3 x1 x2)) x1) (op x2 x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(op h (op (op (op x1 h) x1) (op x2 x1))), (e6 h x1 x2)⟩) (op (i1 x3 x1 x2) (op (op (op x1 (i1 x3 x1 x2)) x1) (op x2 x1))) x3 (e6 (i1 x3 x1 x2) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op (op x1 x0) x1) (op x2 x1))) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x1 x0) x1) (op x2 x1))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x1) (op x2 x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op (op x1 x0) x1) (op x2 x1))) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op x0 (op (op (op x1 x0) x1) (op x2 x1))) x1 x2)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op (op (op x1 x0) x1) (op x2 x1))) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (i1 x0 x1 x2) (op (op (op x1 (i1 x0 x1 x2)) x1) (op x2 x1)))).trans ((e7 x1 x2 x0) : (op (i1 x0 x1 x2) (op (op (op x1 (i1 x0 x1 x2)) x1) (op x2 x1))) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e9 x1 x0 x2).symm) : (op x0 (op x0 (d1 x1 x0 x2))) = (op x0 (op x0 (op x1 (op (op (op x0 x1) x0) (op x2 x0)))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op x1 (op (op (op x0 x1) x0) (op x2 x0))))) = x1))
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
  have e33 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) x0) = (op (op (op x1 x0) x1) (op x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (op x0 (op (op (op x1 x0) x1) (op x2 x1))) x0)).trans ((e22 x0 (op (op (op x1 x0) x1) (op x2 x1))) : (d2 (op x0 (op (op (op x1 x0) x1) (op x2 x1))) x0) = (op (op (op x1 x0) x1) (op x2 x1))))
  have e43 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x0 x2) = (d2 x1 x0) := fun x0 x1 x2 => (((e22 x0 (d1 (op x0 x1) x0 x2)).symm : (d1 (op x0 x1) x0 x2) = (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e23 x0 x1 x2)) : (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0) = (d2 x1 x0)))
  have e47 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2)).trans ((e25 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2) = (d1 x0 x1 x3)))
  have e48 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e25 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op x1 (op x1 (d1 x0 x1 x0))) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op x1 h) x1 x2)) (e20 x1 x0)) : (d1 (op x1 (op x1 (d1 x0 x1 x0))) x1 x2) = (d1 (op x1 (d2 x0 x1)) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e21 x1 x0)) : (d1 (op x1 (d2 x0 x1)) x1 x2) = (d1 x0 x1 x2)))
  have e50 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e47 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e51 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e47 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e59 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (op (op x1 x0) x1) x2)) = (d1 x0 x1 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 h)) (e26 x1 (op (op x1 x0) x1) x2)) : (op x0 (i1 x1 (op (op x1 x0) x1) x2)) = (op x0 (op (op (op x1 x0) x1) (op (op (op x1 x0) x1) x1)))).trans ((e9 x0 x1 (op (op x1 x0) x1)) : (op x0 (op (op (op x1 x0) x1) (op (op (op x1 x0) x1) x1))) = (d1 x0 x1 (op (op x1 x0) x1)))).trans ((e48 x0 x1 (op (op x1 x0) x1)).symm : (d1 x0 x1 (op (op x1 x0) x1)) = (d1 x0 x1 x0)))
  have e63 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) x1 x2) = (op x1 x0) := fun x0 x1 x2 => (((e26 (d2 x0 x1) x1 x2) : (i1 (d2 x0 x1) x1 x2) = (op x1 (op x1 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e21 x1 x0)) : (op x1 (op x1 (d2 x0 x1))) = (op x1 x0)))
  have e193 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x0) x0) = (i1 x1 (op (op x1 x0) x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e59 x0 x1 x2).symm) : (d2 (d1 x0 x1 x0) x0) = (d2 (op x0 (i1 x1 (op (op x1 x0) x1) x2)) x0)).trans ((e22 x0 (i1 x1 (op (op x1 x0) x1) x2)) : (d2 (op x0 (i1 x1 (op (op x1 x0) x1) x2)) x0) = (i1 x1 (op (op x1 x0) x1) x2)))
  have e223 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 x0 x1 x2) x0) = (i1 x1 (op (op x1 x0) x1) x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x0)) (e47 x0 x1 x0 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (d1 x0 x1 x0) x0)).trans ((e193 x0 x1 x3) : (d2 (d1 x0 x1 x0) x0) = (i1 x1 (op (op x1 x0) x1) x3)))
  have e486 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 (d1 x0 x1 x2) x0) (op (op x1 x0) x1) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x0) x1) x3)) (e223 x0 x1 x2 x0)) : (d1 (d2 (d1 x0 x1 x2) x0) (op (op x1 x0) x1) x3) = (d1 (i1 x1 (op (op x1 x0) x1) x0) (op (op x1 x0) x1) x3)).trans ((e51 x1 (op (op x1 x0) x1) x0 x3) : (d1 (i1 x1 (op (op x1 x0) x1) x0) (op (op x1 x0) x1) x3) = x1))
  have e629 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) (op (op x1 x2) x1)) = x1 := fun x0 x1 x2 => ((((e43 (op (op x1 x2) x1) (op x0 x1) x0).symm : (d2 (op x0 x1) (op (op x1 x2) x1)) = (d1 (op (op (op x1 x2) x1) (op x0 x1)) (op (op x1 x2) x1) x0)).trans ((congrArg (fun (h : M) => (d1 h (op (op x1 x2) x1) x0)) (e33 x2 x1 x0).symm) : (d1 (op (op (op x1 x2) x1) (op x0 x1)) (op (op x1 x2) x1) x0) = (d1 (d2 (d1 x2 x1 x0) x2) (op (op x1 x2) x1) x0))).trans ((e486 x2 x1 x0 x0) : (d1 (d2 (d1 x2 x1 x0) x2) (op (op x1 x2) x1) x0) = x1))
  have e691 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) (op x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 x1) (op h x1))) (e21 x1 x2).symm) : (d2 (op x0 x1) (op x2 x1)) = (d2 (op x0 x1) (op (op x1 (d2 x2 x1)) x1))).trans ((e629 x0 x1 (d2 x2 x1)) : (d2 (op x0 x1) (op (op x1 (d2 x2 x1)) x1)) = x1))
  have e734 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => (((e21 (op x2 x1) (op x0 x1)).symm : (op x0 x1) = (op (op x2 x1) (d2 (op x0 x1) (op x2 x1)))).trans ((congrArg (fun (h : M) => (op (op x2 x1) h)) (e691 x0 x1 x2)) : (op (op x2 x1) (d2 (op x0 x1) (op x2 x1))) = (op (op x2 x1) x1)))
  have e790 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e734 x2 x1 x0).symm) : (d2 (op (op x0 x1) x1) x2) = (d2 (op x2 x1) x2)).trans ((e22 x2 x1) : (d2 (op x2 x1) x2) = x1))
  have e844 : ∀ (x0 x2 x3 : M), (op (op x0 (d2 x3 x2)) (d2 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(op (op x0 h) h), (e790 x0 h x2)⟩) (op (op x0 (d2 x3 x2)) (d2 x3 x2)) x3 (e790 x0 (d2 x3 x2) x2)
  obtain ⟨d3, e845⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e846 : ∀ (x0 : M), (op (op x0 x0) x0) = (d3 x0) := fun x0 => ((e845 x0).symm : (op (op x0 x0) x0) = (d3 x0))
  have e847 : ∀ (x0 x1 : M), (d2 (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e845 x0)) : (d2 (d3 x0) x1) = (d2 (op (op x0 x0) x0) x1)).trans ((e790 x0 x0 x1) : (d2 (op (op x0 x0) x0) x1) = x0))
  have e848 : ∀ (x0 x1 : M), (d3 (d2 x0 x1)) = x0 := fun x0 x1 => (((e845 (d2 x0 x1)) : (d3 (d2 x0 x1)) = (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1))).trans ((e844 (d2 x0 x1) x1 x0) : (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) = x0))
  have e883 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e847 x1 x0).symm) : (op x0 x1) = (op x0 (d2 (d3 x1) x0))).trans ((e21 x0 (d3 x1)) : (op x0 (d2 (d3 x1) x0)) = (d3 x1)))
  have e885 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1)) = (i1 x1 x0 x2) := fun x0 x1 x2 => (((e63 (d3 x1) x0 x2).symm : (op x0 (d3 x1)) = (i1 (d2 (d3 x1) x0) x0 x2)).trans ((congrArg (fun (h : M) => (i1 h x0 x2)) (e847 x1 x0)) : (i1 (d2 (d3 x1) x0) x0 x2) = (i1 x1 x0 x2)))
  have e906 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d3 (i1 x1 (op (op x1 x0) x1) x2)) := fun x0 x1 x2 => (((e848 (d1 x0 x1 x0) x0).symm : (d1 x0 x1 x0) = (d3 (d2 (d1 x0 x1 x0) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e193 x0 x1 x2)) : (d3 (d2 (d1 x0 x1 x0) x0)) = (d3 (i1 x1 (op (op x1 x0) x1) x2))))
  have e922 : ∀ (x0 x1 : M), (op x0 (i1 x0 (d3 x0) x1)) = (d1 x0 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (i1 x0 h x1))) (e846 x0).symm) : (op x0 (i1 x0 (d3 x0) x1)) = (op x0 (i1 x0 (op (op x0 x0) x0) x1))).trans ((e59 x0 x0 x1) : (op x0 (i1 x0 (op (op x0 x0) x0) x1)) = (d1 x0 x0 x0)))
  have e982 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d3 (d3 x0)) := fun x0 x1 x2 => (((e885 x1 x0 x2).symm : (i1 x0 x1 x2) = (op x1 (d3 x0))).trans ((e883 x1 (d3 x0)) : (op x1 (d3 x0)) = (d3 (d3 x0))))
  have e983 : ∀ (x0 x1 x2 : M), (d3 (d3 (d1 x0 x1 x2))) = x0 := fun x0 x1 x2 => (((e982 (d1 x0 x1 x2) x1 x0).symm : (d3 (d3 (d1 x0 x1 x2))) = (i1 (d1 x0 x1 x2) x1 x0)).trans ((e50 x0 x1 x2 x0) : (i1 (d1 x0 x1 x2) x1 x0) = x0))
  have e984 : ∀ (x1 x2 x3 : M), (d3 (d1 (d3 x3) x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d3 (d1 h x1 x2)), (e983 h x1 x2)⟩) (d3 (d1 (d3 x3) x1 x2)) x3 (e983 (d3 x3) x1 x2)
  obtain ⟨d4, e985⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d3 (d1 x0 x0 x0)) := ⟨fun x0 => (d3 (d1 x0 x0 x0)), fun x0 => rfl⟩
  have e987 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e985 x0)) : (d3 (d4 x0)) = (d3 (d3 (d1 x0 x0 x0)))).trans ((e983 x0 x0 x0) : (d3 (d3 (d1 x0 x0 x0))) = x0))
  have e988 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e985 (d3 x0)) : (d4 (d3 x0)) = (d3 (d1 (d3 x0) (d3 x0) (d3 x0)))).trans ((e984 (d3 x0) (d3 x0) x0) : (d3 (d1 (d3 x0) (d3 x0) (d3 x0))) = x0))
  have e998 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2)) = (d4 x0) := fun x0 x1 x2 => (((e988 (d3 (d1 x0 x1 x2))).symm : (d3 (d1 x0 x1 x2)) = (d4 (d3 (d3 (d1 x0 x1 x2))))).trans ((congrArg (fun (h : M) => (d4 h)) (e983 x0 x1 x2)) : (d4 (d3 (d3 (d1 x0 x1 x2)))) = (d4 x0)))
  have e1012 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 (d4 x0)) := fun x0 x1 x2 => (((e988 (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d4 (d3 (d1 x0 x1 x2)))).trans ((congrArg (fun (h : M) => (d4 h)) (e998 x0 x1 x2)) : (d4 (d3 (d1 x0 x1 x2))) = (d4 (d4 x0))))
  have e1015 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = (d4 (d4 x0)) := fun x0 => (((((e883 x0 (d3 (d3 x0))).symm : (d3 (d3 (d3 x0))) = (op x0 (d3 (d3 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e982 x0 (d3 x0) x0).symm) : (op x0 (d3 (d3 x0))) = (op x0 (i1 x0 (d3 x0) x0)))).trans ((e922 x0 x0) : (op x0 (i1 x0 (d3 x0) x0)) = (d1 x0 x0 x0))).trans ((e1012 x0 x0 x0) : (d1 x0 x0 x0) = (d4 (d4 x0))))
  have e1017 : ∀ (x0 x1 : M), (d4 (d4 x0)) = (d4 (d4 x1)) := fun x0 x1 => (((((((e1012 x0 x1 x0).symm : (d4 (d4 x0)) = (d1 x0 x1 x0)).trans ((e906 x0 x1 x0) : (d1 x0 x1 x0) = (d3 (i1 x1 (op (op x1 x0) x1) x0)))).trans ((congrArg (fun (h : M) => (d3 (i1 x1 (op h x1) x0))) (e883 x1 x0)) : (d3 (i1 x1 (op (op x1 x0) x1) x0)) = (d3 (i1 x1 (op (d3 x0) x1) x0)))).trans ((congrArg (fun (h : M) => (d3 (i1 x1 h x0))) (e883 (d3 x0) x1)) : (d3 (i1 x1 (op (d3 x0) x1) x0)) = (d3 (i1 x1 (d3 x1) x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e982 x1 (d3 x1) x0)) : (d3 (i1 x1 (d3 x1) x0)) = (d3 (d3 (d3 x1))))).trans ((e1015 x1) : (d3 (d3 (d3 x1))) = (d4 (d4 x1))))
  have e1018 : ∀ (x0 x1 : M), (d4 x0) = (d4 x1) := fun x0 x1 => ((((e987 (d4 x0)).symm : (d4 x0) = (d3 (d4 (d4 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e1017 x1 x0).symm) : (d3 (d4 (d4 x0))) = (d3 (d4 (d4 x1))))).trans ((e987 (d4 x1)) : (d3 (d4 (d4 x1))) = (d4 x1)))
  have e1024 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e987 x0).symm : x0 = (d3 (d4 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e1018 x1 x0).symm) : (d3 (d4 x0)) = (d3 (d4 x1)))).trans ((e987 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e1024 ua ua).symm.trans (e1024 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op (op x1 x0) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
