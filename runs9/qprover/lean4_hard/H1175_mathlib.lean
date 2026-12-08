import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op (op x0 x2) (op x0 (op x2 (op x3 x2)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op (op x0 x2) (op x0 (op x2 (op x3 x2))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op c900 (op c910 (op c911 c910)))) = (op (op c901 c910) (op c901 (op c910 (op c911 c910)))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x2 x1) (op x2 (op x1 (op x3 x1))))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 x1) (op (op x2 x1) (op x2 (op x1 (op x3 x1))))) = x2)
    have s2_4 : (op (op c900 c910) (op c900 (op c910 (op c911 c910)))) = (op (op c901 c910) (op c901 (op c910 (op c911 c910)))) := (hyp : (op (op c900 c910) (op c900 (op c910 (op c911 c910)))) = (op (op c901 c910) (op c901 (op c910 (op c911 c910)))))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c910 c900 c911).symm : c900 = (op (op c900 c910) (op (op c900 c910) (op c900 (op c910 (op c911 c910)))))).trans ((congrArg (fun (h : M) => (op (op c900 c910) h)) s2_4) : (op (op c900 c910) (op (op c900 c910) (op c900 (op c910 (op c911 c910))))) = (op (op c900 c910) (op (op c901 c910) (op c901 (op c910 (op c911 c910))))))).trans ((s2_3 c900 c910 c901 c911) : (op (op c900 c910) (op (op c901 c910) (op c901 (op c910 (op c911 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) x1) (op (i1 x3 x1 x2) (op x1 (op x2 x1)))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 (op x1 (op x2 x1))))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 (op x1 (op x2 x1))))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) (op x0 (op x1 (op x2 x1)))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x0 x1) (op x0 (op x1 (op x2 x1)))) x1 x2) x0 (e2 x1 x2 (op (op x0 x1) (op x0 (op x1 (op x2 x1)))))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x2 x1) (op x2 (op x1 (op x3 x1))))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 x1) (op (op x2 x1) (op x2 (op x1 (op x3 x1))))) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) (op x0 (op x1 (op x2 x1)))) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op (op x0 x1) (op x0 (op x1 (op x2 x1)))) x1 x2) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) x1) (op (i1 x3 x1 x2) (op x1 (op x2 x1)))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op h (op x1 (op x2 x1)))), (e6 h x1 x2)⟩) (op (op (i1 x3 x1 x2) x1) (op (i1 x3 x1 x2) (op x1 (op x2 x1)))) x3 (e6 (i1 x3 x1 x2) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 (op x1 (op x2 x1)))) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 (op x1 (op x2 x1)))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (op x1 (op x2 x1)))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x1) (op x0 (op x1 (op x2 x1)))) = (d1 x0 x1 x2))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (i1 x0 x1 x2) x1) (op (i1 x0 x1 x2) (op x1 (op x2 x1))))).trans ((e7 x1 x2 x0) : (op (op (i1 x0 x1 x2) x1) (op (i1 x0 x1 x2) (op x1 (op x2 x1)))) = x0))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (d1 x2 x1 x3)) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e9 x2 x1 x3).symm) : (op (op x0 x1) (d1 x2 x1 x3)) = (op (op x0 x1) (op (op x2 x1) (op x2 (op x1 (op x3 x1)))))).trans ((e4 x0 x1 x2 x3) : (op (op x0 x1) (op (op x2 x1) (op x2 (op x1 (op x3 x1))))) = x2))
  have e18 : ∀ (x0 x1 x3 x4 : M), (d1 (op (op x0 x1) x4) x1 x3) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x1) h)) (fun (h : M) => ⟨(d1 h x1 x3), (e17 x0 x1 h x3)⟩) (d1 (op (op x0 x1) x4) x1 x3) x4 (e17 x0 x1 (op (op x0 x1) x4) x3)
  have e19 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 x1) x2) x1 x3) = x2 := fun x0 x1 x2 x3 => ((e18 x0 x1 x3 x2) : (d1 (op (op x0 x1) x2) x1 x3) = x2)
  have e20 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (op (op x3 x1) x0) := fun x0 x1 x2 x3 => (((e17 x3 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op (op x3 x1) (d1 (i1 x0 x1 x2) x1 x2))).trans ((congrArg (fun (h : M) => (op (op x3 x1) h)) (e11 x0 x1 x2)) : (op (op x3 x1) (d1 (i1 x0 x1 x2) x1 x2)) = (op (op x3 x1) x0)))
  have e24 : ∀ (x0 x1 x2 x3 x4 : M), (op x0 (d1 x1 (d1 x0 x2 x3) x4)) = x1 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op h (d1 x1 (d1 x0 x2 x3) x4))) (e17 x0 x2 x0 x3).symm) : (op x0 (d1 x1 (d1 x0 x2 x3) x4)) = (op (op (op x0 x2) (d1 x0 x2 x3)) (d1 x1 (d1 x0 x2 x3) x4))).trans ((e17 (op x0 x2) (d1 x0 x2 x3) x1 x4) : (op (op (op x0 x2) (d1 x0 x2 x3)) (d1 x1 (d1 x0 x2 x3) x4)) = x1))
  have e26 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x2 x1))) = (d1 (d1 x0 x1 x2) x1 x3) := fun x0 x1 x2 x3 => (((e19 x0 x1 (op x0 (op x1 (op x2 x1))) x3).symm : (op x0 (op x1 (op x2 x1))) = (d1 (op (op x0 x1) (op x0 (op x1 (op x2 x1)))) x1 x3)).trans ((congrArg (fun (h : M) => (d1 h x1 x3)) (e9 x0 x1 x2)) : (d1 (op (op x0 x1) (op x0 (op x1 (op x2 x1)))) x1 x3) = (d1 (d1 x0 x1 x2) x1 x3)))
  have e44 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op (i1 x0 x1 x2) x3) x0 x4) = x3 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 (op h x3) x0 x4)) (e20 x0 x1 x2 x0)) : (d1 (op (i1 x0 x1 x2) x3) x0 x4) = (d1 (op (op (op x0 x1) x0) x3) x0 x4)).trans ((e19 (op x0 x1) x0 x3 x4) : (d1 (op (op (op x0 x1) x0) x3) x0 x4) = x3))
  have e46 : ∀ (x0 x2 x3 x4 x5 : M), (d1 (op x0 x5) (d1 x0 x2 x3) x4) = x5 := by
    intro x0 x2 x3 x4 x5
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h (d1 x0 x2 x3) x4), (e24 x0 h x2 x3 x4)⟩) (d1 (op x0 x5) (d1 x0 x2 x3) x4) x5 (e24 x0 (op x0 x5) x2 x3 x4)
  obtain ⟨d2, e47⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x0 (d1 x1 x0 x0) x0) := ⟨fun x0 x1 => (d1 x0 (d1 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e47 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (d1 x1 (d1 x0 x1 x1) x1))).trans ((e24 x0 x1 x1 x1 x1) : (op x0 (d1 x1 (d1 x0 x1 x1) x1)) = x1))
  have e50 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e47 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (d1 (op x0 x1) (d1 x0 (op x0 x1) (op x0 x1)) (op x0 x1))).trans ((e46 x0 (op x0 x1) (op x0 x1) (op x0 x1) x1) : (d1 (op x0 x1) (d1 x0 (op x0 x1) (op x0 x1)) (op x0 x1)) = x1))
  have e61 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 (d2 x0 x2) x3)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d1 x1 (d2 x0 x2) x3))) (e49 x2 x0).symm) : (op x0 (d1 x1 (d2 x0 x2) x3)) = (op (op x2 (d2 x0 x2)) (d1 x1 (d2 x0 x2) x3))).trans ((e17 x2 (d2 x0 x2) x1 x3) : (op (op x2 (d2 x0 x2)) (d1 x1 (d2 x0 x2) x3)) = x1))
  have e62 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d2 x0 (op x3 x1)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e49 (op x3 x1) x0).symm) : (d1 x0 x1 x2) = (d1 (op (op x3 x1) (d2 x0 (op x3 x1))) x1 x2)).trans ((e19 x3 x1 (d2 x0 (op x3 x1)) x2) : (d1 (op (op x3 x1) (d2 x0 (op x3 x1))) x1 x2) = (d2 x0 (op x3 x1))))
  have e84 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (d2 x1 x2) x3) = (d2 x0 x1) := fun x0 x1 x2 x3 => (((e50 x1 (d1 x0 (d2 x1 x2) x3)).symm : (d1 x0 (d2 x1 x2) x3) = (d2 (op x1 (d1 x0 (d2 x1 x2) x3)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e61 x1 x0 x2 x3)) : (d2 (op x1 (d1 x0 (d2 x1 x2) x3)) x1) = (d2 x0 x1)))
  have e146 : ∀ (x0 x1 x2 x4 x5 : M), (op (i1 x0 x1 x2) (d1 x5 x0 x4)) = x5 := by
    intro x0 x1 x2 x4 x5
    exact hfin (fun (h : M) => (d1 h x0 x4)) (fun (h : M) => ⟨(op (i1 x0 x1 x2) h), (e44 x0 x1 x2 h x4)⟩) (op (i1 x0 x1 x2) (d1 x5 x0 x4)) x5 (e44 x0 x1 x2 (d1 x5 x0 x4) x4)
  obtain ⟨d3, e147⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (i1 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i1 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e149 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e147 x0 x1)) : (d1 (d3 x0 x1) x1 x2) = (d1 (op (i1 x1 x0 x0) x0) x1 x2)).trans ((e44 x1 x0 x0 x0 x2) : (d1 (op (i1 x1 x0 x0) x0) x1 x2) = x0))
  have e150 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2) x1) = x0 := fun x0 x1 x2 => (((e147 (d1 x0 x1 x2) x1) : (d3 (d1 x0 x1 x2) x1) = (op (i1 x1 (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e146 x1 (d1 x0 x1 x2) (d1 x0 x1 x2) x2 x0) : (op (i1 x1 (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x0))
  have e157 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e149 x2 x1 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (d3 x2 x1) x1 x0))).trans ((e17 x0 x1 (d3 x2 x1) x0) : (op (op x0 x1) (d1 (d3 x2 x1) x1 x0)) = (d3 x2 x1)))
  have e162 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((e62 (d3 x0 x1) x1 x0 x2).symm : (d2 (d3 x0 x1) (op x2 x1)) = (d1 (d3 x0 x1) x1 x0)).trans ((e149 x0 x1 x0) : (d1 (d3 x0 x1) x1 x0) = x0))
  have e169 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 (op x1 x2)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x2)) (e62 x0 x2 x0 x1).symm) : (d3 (d2 x0 (op x1 x2)) x2) = (d3 (d1 x0 x2 x0) x2)).trans ((e150 x0 x2 x0) : (d3 (d1 x0 x2 x0) x2) = x0))
  have e190 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1) x2) = (d3 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e157 x0 x1 x0).symm) : (op (d3 x0 x1) x2) = (op (op (op x0 x1) x0) x2)).trans ((e157 (op x0 x1) x0 x2) : (op (op (op x0 x1) x0) x2) = (d3 x2 x0)))
  have e193 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (d3 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d3 x0 x1) h)) (e157 x0 x2 x1).symm) : (d2 (d3 x0 x1) (d3 x1 x2)) = (d2 (d3 x0 x1) (op (op x0 x2) x1))).trans ((e162 x0 x1 (op x0 x2)) : (d2 (d3 x0 x1) (op (op x0 x2) x1)) = x0))
  have e201 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 (d3 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d2 x0 h) x1)) (e157 x0 x2 x1).symm) : (d3 (d2 x0 (d3 x1 x2)) x1) = (d3 (d2 x0 (op (op x0 x2) x1)) x1)).trans ((e169 x0 (op x0 x2) x1) : (d3 (d2 x0 (op (op x0 x2) x1)) x1) = x0))
  have e215 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d3 x1 x2)) = (d2 x0 (d3 x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h (d3 x1 x2))) (e201 x0 x1 x3).symm) : (d2 x0 (d3 x1 x2)) = (d2 (d3 (d2 x0 (d3 x1 x3)) x1) (d3 x1 x2))).trans ((e193 (d2 x0 (d3 x1 x3)) x1 x2) : (d2 (d3 (d2 x0 (d3 x1 x3)) x1) (d3 x1 x2)) = (d2 x0 (d3 x1 x3))))
  have e389 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d3 (op x1 (op x3 x1)) x0) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (d1 h x1 x2)) (e149 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (d1 (d3 x0 x1) x1 x3) x1 x2)).trans ((e26 (d3 x0 x1) x1 x3 x2).symm : (d1 (d1 (d3 x0 x1) x1 x3) x1 x2) = (op (d3 x0 x1) (op x1 (op x3 x1))))).trans ((e190 x0 x1 (op x1 (op x3 x1))) : (op (d3 x0 x1) (op x1 (op x3 x1))) = (d3 (op x1 (op x3 x1)) x0)))
  have e451 : ∀ (x0 x1 x2 : M), (d3 (op (d2 x0 x1) x0) x2) = (d2 x2 x0) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d3 (op (d2 x0 x1) h) x2)) (e49 x1 x0).symm) : (d3 (op (d2 x0 x1) x0) x2) = (d3 (op (d2 x0 x1) (op x1 (d2 x0 x1))) x2)).trans ((e389 x2 (d2 x0 x1) x0 x1).symm : (d3 (op (d2 x0 x1) (op x1 (d2 x0 x1))) x2) = (d1 x2 (d2 x0 x1) x0))).trans ((e84 x2 x0 x1 x0) : (d1 x2 (d2 x0 x1) x0) = (d2 x2 x0)))
  have e454 : ∀ (x0 x1 x2 : M), (d3 (op x0 (op x1 x0)) (d3 x2 x0)) = x2 := fun x0 x1 x2 => (((e389 (d3 x2 x0) x0 x0 x1).symm : (d3 (op x0 (op x1 x0)) (d3 x2 x0)) = (d1 (d3 x2 x0) x0 x0)).trans ((e149 x2 x0 x0) : (d1 (d3 x2 x0) x0 x0) = x2))
  have e526 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d2 x1 x2)) = (d2 x0 (d2 x3 x2)) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (d2 x0 h)) (e451 x2 x0 x1).symm) : (d2 x0 (d2 x1 x2)) = (d2 x0 (d3 (op (d2 x2 x0) x2) x1))).trans ((e215 x0 (op (d2 x2 x0) x2) x1 x3) : (d2 x0 (d3 (op (d2 x2 x0) x2) x1)) = (d2 x0 (d3 (op (d2 x2 x0) x2) x3)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e451 x2 x0 x3)) : (d2 x0 (d3 (op (d2 x2 x0) x2) x3)) = (d2 x0 (d2 x3 x2))))
  have e705 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1) = (d2 x0 (d2 x2 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 x0 h)) (e50 x3 x1).symm) : (d2 x0 x1) = (d2 x0 (d2 (op x3 x1) x3))).trans ((e526 x0 (op x3 x1) x3 x2) : (d2 x0 (d2 (op x3 x1) x3)) = (d2 x0 (d2 x2 x3))))
  have e712 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h)) (e50 x0 x1).symm) : (d2 x0 x1) = (d2 x0 (d2 (op x0 x1) x0))).trans ((e705 x0 x2 (op x0 x1) x0).symm : (d2 x0 (d2 (op x0 x1) x0)) = (d2 x0 x2)))
  have e718 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e712 x1 x0 x2).symm) : (op x0 (d2 x1 x2)) = (op x0 (d2 x1 x0))).trans ((e49 x0 x1) : (op x0 (d2 x1 x0)) = x1))
  have e722 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e50 x2 x1).symm) : (op x0 x1) = (op x0 (d2 (op x2 x1) x2))).trans ((e718 x0 (op x2 x1) x2) : (op x0 (d2 (op x2 x1) x2)) = (op x2 x1)))
  have e731 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x1 x2) := fun x0 x1 x2 => (((e722 (op x0 x2) x1 x0).symm : (op x0 x1) = (op (op x0 x2) x1)).trans ((e157 x0 x2 x1) : (op (op x0 x2) x1) = (d3 x1 x2)))
  have e753 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x2 x1))) = x3 := fun x0 x1 x2 x3 => (((e731 x0 (op x1 (op x2 x1)) (d3 x3 x1)) : (op x0 (op x1 (op x2 x1))) = (d3 (op x1 (op x2 x1)) (d3 x3 x1))).trans ((e454 x1 x2 x3) : (d3 (op x1 (op x2 x1)) (d3 x3 x1)) = x3))
  intro ua ub
  exact (e753 ua ua ua ua).symm.trans (e753 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op (op x0 x2) (op x0 (op x2 (op x3 x2)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
