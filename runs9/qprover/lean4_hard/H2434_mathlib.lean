import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op x0 x1) (op (op x1 x2) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op x0 x1) (op (op x1 x2) x1))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c900 c910) (op (op c910 c911) c910))) = (op c901 (op (op c901 c910) (op (op c910 c911) c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 x2) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 x2) x0))))) = x1)
    have s2_4 : (op c900 (op (op c900 c910) (op (op c910 c911) c910))) = (op c901 (op (op c901 c910) (op (op c910 c911) c910))) := (hyp : (op c900 (op (op c900 c910) (op (op c910 c911) c910))) = (op c901 (op (op c901 c910) (op (op c910 c911) c910))))
    have s2_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x1 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x1 (op (op x1 x0) (op h x0)))))) (s2_3 x0 x2 x0).symm) : (op x0 (op x0 (op x1 (op (op x1 x0) (op x2 x0))))) = (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 (op x0 (op x2 (op (op x2 x0) (op (op x0 x0) x0))))) x0)))))).trans ((s2_3 x0 x1 (op x0 (op x2 (op (op x2 x0) (op (op x0 x0) x0))))) : (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 (op x0 (op x2 (op (op x2 x0) (op (op x0 x0) x0))))) x0))))) = x1))
    have s2_6 : c900 = c901 := ((((s2_5 c910 c900 (op c910 c911)).symm : c900 = (op c910 (op c910 (op c900 (op (op c900 c910) (op (op c910 c911) c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s2_4) : (op c910 (op c910 (op c900 (op (op c900 c910) (op (op c910 c911) c910))))) = (op c910 (op c910 (op c901 (op (op c901 c910) (op (op c910 c911) c910))))))).trans ((s2_5 c910 c901 (op c910 c911)) : (op c910 (op c910 (op c901 (op (op c901 c910) (op (op c910 c911) c910))))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op (i1 x3 x1 x2) x1) (op (op x1 x2) x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x0 x1) (op (op x1 x2) x1)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x0 x1) (op (op x1 x2) x1)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x0 x1) (op (op x1 x2) x1))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op x0 x1) (op (op x1 x2) x1))) x1 x2) x0 (e2 x1 x2 (op x0 (op (op x0 x1) (op (op x1 x2) x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 x2) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 x2) x0))))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x0 x1) (op (op x1 x2) x1))) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op x0 (op (op x0 x1) (op (op x1 x2) x1))) x1 x2) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op (i1 x3 x1 x2) x1) (op (op x1 x2) x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(op h (op (op h x1) (op (op x1 x2) x1))), (e6 h x1 x2)⟩) (op (i1 x3 x1 x2) (op (op (i1 x3 x1 x2) x1) (op (op x1 x2) x1))) x3 (e6 (i1 x3 x1 x2) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x0 x1) (op (op x1 x2) x1))) := ⟨fun x0 x1 x2 => (op x0 (op (op x0 x1) (op (op x1 x2) x1))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op (op x1 x2) x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x0 x1) (op (op x1 x2) x1))) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op x0 (op (op x0 x1) (op (op x1 x2) x1))) x1 x2)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op (op x0 x1) (op (op x1 x2) x1))) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (i1 x0 x1 x2) (op (op (i1 x0 x1 x2) x1) (op (op x1 x2) x1)))).trans ((e7 x1 x2 x0) : (op (i1 x0 x1 x2) (op (op (i1 x0 x1 x2) x1) (op (op x1 x2) x1))) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e9 x1 x0 x2).symm) : (op x0 (op x0 (d1 x1 x0 x2))) = (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 x2) x0)))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op x1 (op (op x1 x0) (op (op x0 x2) x0))))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x0 x3) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e16 x0 h x2)⟩) (op x0 (d1 (op x0 x3) x0 x2)) x3 (e16 x0 (op x0 x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e18 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d2 x1 x0))
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (d1 x1 x0 x1)))).trans ((e16 x0 x1 x1) : (op x0 (op x0 (d1 x1 x0 x1))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (d1 (op x0 x1) x0 (op x0 x1)))).trans ((e17 x0 (op x0 x1) x1) : (op x0 (d1 (op x0 x1) x0 (op x0 x1))) = x1))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x0 x1) x0 x2)) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op x0 (d1 (op x0 x1) x0 x2)) = x1)
  have e23 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 x3)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(d1 h x0 x2), (e16 x0 h x2)⟩) (d1 (op x0 (op x0 x3)) x0 x2) x3 (e16 x0 (op x0 (op x0 x3)) x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (d1 (op x0 (op x0 x1)) x0 x2) = x1)
  have e25 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op x1 (op x1 x0)) := fun x0 x1 x2 => (((e16 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op x1 (op x1 (d1 (i1 x0 x1 x2) x1 x2)))).trans ((congrArg (fun (h : M) => (op x1 (op x1 h))) (e11 x0 x1 x2)) : (op x1 (op x1 (d1 (i1 x0 x1 x2) x1 x2))) = (op x1 (op x1 x0))))
  have e30 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op x2 x1))) = (d1 x0 x1 (d2 x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x1) (op h x1)))) (e20 x1 x2).symm) : (op x0 (op (op x0 x1) (op x2 x1))) = (op x0 (op (op x0 x1) (op (op x1 (d2 x2 x1)) x1)))).trans ((e9 x0 x1 (d2 x2 x1)) : (op x0 (op (op x0 x1) (op (op x1 (d2 x2 x1)) x1))) = (d1 x0 x1 (d2 x2 x1))))
  have e33 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((e21 x0 (op x0 (d1 x1 x0 x2))).symm : (op x0 (d1 x1 x0 x2)) = (d2 (op x0 (op x0 (d1 x1 x0 x2))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e16 x0 x1 x2)) : (d2 (op x0 (op x0 (d1 x1 x0 x2))) x0) = (d2 x1 x0)))
  have e36 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e21 x1 (d1 x0 x1 x0)).symm : (d1 x0 x1 x0) = (d2 (op x1 (d1 x0 x1 x0)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e19 x1 x0)) : (d2 (op x1 (d1 x0 x1 x0)) x1) = (d2 (d2 x0 x1) x1)))
  have e42 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x0 x2) = (d2 x1 x0) := fun x0 x1 x2 => (((e21 x0 (d1 (op x0 x1) x0 x2)).symm : (d1 (op x0 x1) x0 x2) = (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e22 x0 x1 x2)) : (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0) = (d2 x1 x0)))
  have e46 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2)).trans ((e24 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2) = (d1 x0 x1 x3)))
  have e49 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e46 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e50 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e46 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e58 : ∀ (x0 x1 : M), (op x0 (i1 x0 (op x0 x0) x1)) = (d1 x0 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e25 x0 (op x0 x0) x1)) : (op x0 (i1 x0 (op x0 x0) x1)) = (op x0 (op (op x0 x0) (op (op x0 x0) x0)))).trans ((e9 x0 x0 x0) : (op x0 (op (op x0 x0) (op (op x0 x0) x0))) = (d1 x0 x0 x0)))
  have e62 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) x1 x2) = (op x1 x0) := fun x0 x1 x2 => (((e25 (d2 x0 x1) x1 x2) : (i1 (d2 x0 x1) x1 x2) = (op x1 (op x1 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e20 x1 x0)) : (op x1 (op x1 (d2 x0 x1))) = (op x1 x0)))
  have e67 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d2 (d2 x0 x1) x1) := fun x0 x1 x2 => (((e21 x1 (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d2 (op x1 (d1 x0 x1 x2)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e33 x1 x0 x2)) : (d2 (op x1 (d1 x0 x1 x2)) x1) = (d2 (d2 x0 x1) x1)))
  have e75 : ∀ (x0 x1 : M), (d2 (d1 x0 x0 x0) x0) = (i1 x0 (op x0 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e58 x0 x1).symm) : (d2 (d1 x0 x0 x0) x0) = (d2 (op x0 (i1 x0 (op x0 x0) x1)) x0)).trans ((e21 x0 (i1 x0 (op x0 x0) x1)) : (d2 (op x0 (i1 x0 (op x0 x0) x1)) x0) = (i1 x0 (op x0 x0) x1)))
  have e518 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op x2 x1))) = (d2 (d2 x0 x1) x1) := fun x0 x1 x2 => (((e30 x0 x1 x2) : (op x0 (op (op x0 x1) (op x2 x1))) = (d1 x0 x1 (d2 x2 x1))).trans ((e67 x0 x1 (d2 x2 x1)) : (d1 x0 x1 (d2 x2 x1)) = (d2 (d2 x0 x1) x1)))
  have e521 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d2 (d2 (d2 x0 x1) x1) x0) := fun x0 x1 x2 => (((e21 x0 (op (op x0 x1) (op x2 x1))).symm : (op (op x0 x1) (op x2 x1)) = (d2 (op x0 (op (op x0 x1) (op x2 x1))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e518 x0 x1 x2)) : (d2 (op x0 (op (op x0 x1) (op x2 x1))) x0) = (d2 (d2 (d2 x0 x1) x1) x0)))
  have e522 : ∀ (x0 x1 x2 : M), (op x0 (i1 x1 (op x0 x1) x2)) = (d2 (d2 x0 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e25 x1 (op x0 x1) x2)) : (op x0 (i1 x1 (op x0 x1) x2)) = (op x0 (op (op x0 x1) (op (op x0 x1) x1)))).trans ((e518 x0 x1 (op x0 x1)) : (op x0 (op (op x0 x1) (op (op x0 x1) x1))) = (d2 (d2 x0 x1) x1)))
  have e563 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 x0) x2) = (d2 (d2 (d2 x1 x0) x0) x1) := fun x0 x1 x2 => (((e21 x1 (i1 x0 (op x1 x0) x2)).symm : (i1 x0 (op x1 x0) x2) = (d2 (op x1 (i1 x0 (op x1 x0) x2)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e522 x1 x0 x2)) : (d2 (op x1 (i1 x0 (op x1 x0) x2)) x1) = (d2 (d2 (d2 x1 x0) x0) x1)))
  have e588 : ∀ (x0 x1 x2 : M), (d1 (d2 (d2 (d2 x0 x1) x1) x0) (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x1) x2)) (e563 x1 x0 x0).symm) : (d1 (d2 (d2 (d2 x0 x1) x1) x0) (op x0 x1) x2) = (d1 (i1 x1 (op x0 x1) x0) (op x0 x1) x2)).trans ((e50 x1 (op x0 x1) x0 x2) : (d1 (i1 x1 (op x0 x1) x0) (op x0 x1) x2) = x1))
  have e592 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x0) x0) = (i1 x1 (op x0 x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e36 x0 x1)) : (d2 (d1 x0 x1 x0) x0) = (d2 (d2 (d2 x0 x1) x1) x0)).trans ((e563 x1 x0 x2).symm : (d2 (d2 (d2 x0 x1) x1) x0) = (i1 x1 (op x0 x1) x2)))
  have e955 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) (op x2 x1)) = x1 := fun x0 x1 x2 => ((((e42 (op x2 x1) (op x0 x1) x0).symm : (d2 (op x0 x1) (op x2 x1)) = (d1 (op (op x2 x1) (op x0 x1)) (op x2 x1) x0)).trans ((congrArg (fun (h : M) => (d1 h (op x2 x1) x0)) (e521 x2 x1 x0)) : (d1 (op (op x2 x1) (op x0 x1)) (op x2 x1) x0) = (d1 (d2 (d2 (d2 x2 x1) x1) x2) (op x2 x1) x0))).trans ((e588 x2 x1 x0) : (d1 (d2 (d2 (d2 x2 x1) x1) x2) (op x2 x1) x0) = x1))
  have e1069 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => (((e20 (op x2 x1) (op x0 x1)).symm : (op x0 x1) = (op (op x2 x1) (d2 (op x0 x1) (op x2 x1)))).trans ((congrArg (fun (h : M) => (op (op x2 x1) h)) (e955 x0 x1 x2)) : (op (op x2 x1) (d2 (op x0 x1) (op x2 x1))) = (op (op x2 x1) x1)))
  have e1126 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e1069 x2 x1 x0).symm) : (d2 (op (op x0 x1) x1) x2) = (d2 (op x2 x1) x2)).trans ((e21 x2 x1) : (d2 (op x2 x1) x2) = x1))
  have e1176 : ∀ (x0 x2 x3 : M), (op (op x0 (d2 x3 x2)) (d2 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(op (op x0 h) h), (e1126 x0 h x2)⟩) (op (op x0 (d2 x3 x2)) (d2 x3 x2)) x3 (e1126 x0 (d2 x3 x2) x2)
  obtain ⟨d3, e1177⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e1179 : ∀ (x0 x1 : M), (d2 (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1177 x0)) : (d2 (d3 x0) x1) = (d2 (op (op x0 x0) x0) x1)).trans ((e1126 x0 x0 x1) : (d2 (op (op x0 x0) x0) x1) = x0))
  have e1180 : ∀ (x0 x1 : M), (d3 (d2 x0 x1)) = x0 := fun x0 x1 => (((e1177 (d2 x0 x1)) : (d3 (d2 x0 x1)) = (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1))).trans ((e1176 (d2 x0 x1) x1 x0) : (op (op (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) = x0))
  have e1222 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e1179 x1 x0).symm) : (op x0 x1) = (op x0 (d2 (d3 x1) x0))).trans ((e20 x0 (d3 x1)) : (op x0 (d2 (d3 x1) x0)) = (d3 x1)))
  have e1224 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1)) = (i1 x1 x0 x2) := fun x0 x1 x2 => (((e62 (d3 x1) x0 x2).symm : (op x0 (d3 x1)) = (i1 (d2 (d3 x1) x0) x0 x2)).trans ((congrArg (fun (h : M) => (i1 h x0 x2)) (e1179 x1 x0)) : (i1 (d2 (d3 x1) x0) x0 x2) = (i1 x1 x0 x2)))
  have e1250 : ∀ (x0 x1 : M), (d3 (i1 x0 (op x0 x0) x1)) = (d1 x0 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h)) (e75 x0 x1).symm) : (d3 (i1 x0 (op x0 x0) x1)) = (d3 (d2 (d1 x0 x0 x0) x0))).trans ((e1180 (d1 x0 x0 x0) x0) : (d3 (d2 (d1 x0 x0 x0) x0)) = (d1 x0 x0 x0)))
  have e1256 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d3 (i1 x1 (op x0 x1) x2)) := fun x0 x1 x2 => (((e1180 (d1 x0 x1 x0) x0).symm : (d1 x0 x1 x0) = (d3 (d2 (d1 x0 x1 x0) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e592 x0 x1 x2)) : (d3 (d2 (d1 x0 x1 x0) x0)) = (d3 (i1 x1 (op x0 x1) x2))))
  have e1324 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d3 (d3 x0)) := fun x0 x1 x2 => (((e1224 x1 x0 x2).symm : (i1 x0 x1 x2) = (op x1 (d3 x0))).trans ((e1222 x1 (d3 x0)) : (op x1 (d3 x0)) = (d3 (d3 x0))))
  have e1325 : ∀ (x0 x1 x2 : M), (d3 (d3 (d1 x0 x1 x2))) = x0 := fun x0 x1 x2 => (((e1324 (d1 x0 x1 x2) x1 x0).symm : (d3 (d3 (d1 x0 x1 x2))) = (i1 (d1 x0 x1 x2) x1 x0)).trans ((e49 x0 x1 x2 x0) : (i1 (d1 x0 x1 x2) x1 x0) = x0))
  have e1326 : ∀ (x1 x2 x3 : M), (d3 (d1 (d3 x3) x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d3 (d1 h x1 x2)), (e1325 h x1 x2)⟩) (d3 (d1 (d3 x3) x1 x2)) x3 (e1325 (d3 x3) x1 x2)
  obtain ⟨d4, e1327⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d3 (d1 x0 x0 x0)) := ⟨fun x0 => (d3 (d1 x0 x0 x0)), fun x0 => rfl⟩
  have e1329 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e1327 x0)) : (d3 (d4 x0)) = (d3 (d3 (d1 x0 x0 x0)))).trans ((e1325 x0 x0 x0) : (d3 (d3 (d1 x0 x0 x0))) = x0))
  have e1330 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e1327 (d3 x0)) : (d4 (d3 x0)) = (d3 (d1 (d3 x0) (d3 x0) (d3 x0)))).trans ((e1326 (d3 x0) (d3 x0) x0) : (d3 (d1 (d3 x0) (d3 x0) (d3 x0))) = x0))
  have e1340 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2)) = (d4 x0) := fun x0 x1 x2 => (((e1330 (d3 (d1 x0 x1 x2))).symm : (d3 (d1 x0 x1 x2)) = (d4 (d3 (d3 (d1 x0 x1 x2))))).trans ((congrArg (fun (h : M) => (d4 h)) (e1325 x0 x1 x2)) : (d4 (d3 (d3 (d1 x0 x1 x2)))) = (d4 x0)))
  have e1354 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 (d4 x0)) := fun x0 x1 x2 => (((e1330 (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d4 (d3 (d1 x0 x1 x2)))).trans ((congrArg (fun (h : M) => (d4 h)) (e1340 x0 x1 x2)) : (d4 (d3 (d1 x0 x1 x2))) = (d4 (d4 x0))))
  have e1357 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = (d4 (d4 x0)) := fun x0 => (((((congrArg (fun (h : M) => (d3 h)) (e1324 x0 (d3 x0) x0).symm) : (d3 (d3 (d3 x0))) = (d3 (i1 x0 (d3 x0) x0))).trans ((congrArg (fun (h : M) => (d3 (i1 x0 h x0))) (e1222 x0 x0).symm) : (d3 (i1 x0 (d3 x0) x0)) = (d3 (i1 x0 (op x0 x0) x0)))).trans ((e1250 x0 x0) : (d3 (i1 x0 (op x0 x0) x0)) = (d1 x0 x0 x0))).trans ((e1354 x0 x0 x0) : (d1 x0 x0 x0) = (d4 (d4 x0))))
  have e1359 : ∀ (x0 x1 : M), (d4 (d4 x0)) = (d4 (d4 x1)) := fun x0 x1 => ((((((e1354 x0 x1 x0).symm : (d4 (d4 x0)) = (d1 x0 x1 x0)).trans ((e1256 x0 x1 x0) : (d1 x0 x1 x0) = (d3 (i1 x1 (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (d3 (i1 x1 h x0))) (e1222 x0 x1)) : (d3 (i1 x1 (op x0 x1) x0)) = (d3 (i1 x1 (d3 x1) x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e1324 x1 (d3 x1) x0)) : (d3 (i1 x1 (d3 x1) x0)) = (d3 (d3 (d3 x1))))).trans ((e1357 x1) : (d3 (d3 (d3 x1))) = (d4 (d4 x1))))
  have e1360 : ∀ (x0 x1 : M), (d4 x0) = (d4 x1) := fun x0 x1 => ((((e1329 (d4 x0)).symm : (d4 x0) = (d3 (d4 (d4 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e1359 x1 x0).symm) : (d3 (d4 (d4 x0))) = (d3 (d4 (d4 x1))))).trans ((e1329 (d4 x1)) : (d3 (d4 (d4 x1))) = (d4 x1)))
  have e1366 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e1329 x0).symm : x0 = (d3 (d4 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e1360 x1 x0).symm) : (d3 (d4 x0)) = (d3 (d4 x1)))).trans ((e1329 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e1366 ua ua).symm.trans (e1366 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op x0 x1) (op (op x1 x2) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
