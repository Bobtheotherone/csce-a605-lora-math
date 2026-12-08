import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op x0 (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op x0 (op x2 x1))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op c900 (op c911 c910))) = (op (op c901 c910) (op c901 (op c911 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x1 (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op x1 (op x2 x0))))) = x1)
    have s2_4 : (op (op c900 c910) (op c900 (op c911 c910))) = (op (op c901 c910) (op c901 (op c911 c910))) := (hyp : (op (op c900 c910) (op c900 (op c911 c910))) = (op (op c901 c910) (op c901 (op c911 c910))))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op c910 (op (op c900 c910) (op c900 (op c911 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s2_4) : (op c910 (op c910 (op (op c900 c910) (op c900 (op c911 c910))))) = (op c910 (op c910 (op (op c901 c910) (op c901 (op c911 c910))))))).trans ((s2_3 c910 c901 c911) : (op c910 (op c910 (op (op c901 c910) (op c901 (op c911 c910))))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) x1) (op (i1 x3 x1 x2) (op x2 x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x0 (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) (op x0 (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x0 x1) (op x0 (op x2 x1))) x1 x2) x0 (e2 x1 x2 (op (op x0 x1) (op x0 (op x2 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x1 (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op x1 (op x2 x0))))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) (op x0 (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op (op x0 x1) (op x0 (op x2 x1))) x1 x2) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) x1) (op (i1 x3 x1 x2) (op x2 x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op h (op x2 x1))), (e6 h x1 x2)⟩) (op (op (i1 x3 x1 x2) x1) (op (i1 x3 x1 x2) (op x2 x1))) x3 (e6 (i1 x3 x1 x2) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 (op x2 x1))) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 (op x2 x1))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (op x2 x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x1) (op x0 (op x2 x1))) = (d1 x0 x1 x2))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (i1 x0 x1 x2) x1) (op (i1 x0 x1 x2) (op x2 x1)))).trans ((e7 x1 x2 x0) : (op (op (i1 x0 x1 x2) x1) (op (i1 x0 x1 x2) (op x2 x1))) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e9 x1 x0 x2).symm) : (op x0 (op x0 (d1 x1 x0 x2))) = (op x0 (op x0 (op (op x1 x0) (op x1 (op x2 x0)))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op x1 x0) (op x1 (op x2 x0))))) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x0 x3) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e17 x0 h x2)⟩) (op x0 (d1 (op x0 x3) x0 x2)) x3 (e17 x0 (op x0 x3) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (d1 x1 x0 x1)))).trans ((e17 x0 x1 x1) : (op x0 (op x0 (d1 x1 x0 x1))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (d1 (op x0 x1) x0 (op x0 x1)))).trans ((e18 x0 (op x0 x1) x1) : (op x0 (d1 (op x0 x1) x0 (op x0 x1))) = x1))
  have e24 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 x3)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(d1 h x0 x2), (e17 x0 h x2)⟩) (d1 (op x0 (op x0 x3)) x0 x2) x3 (e17 x0 (op x0 (op x0 x3)) x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (d1 (op x0 (op x0 x1)) x0 x2) = x1)
  have e26 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op x1 (op x1 x0)) := fun x0 x1 x2 => (((e17 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op x1 (op x1 (d1 (i1 x0 x1 x2) x1 x2)))).trans ((congrArg (fun (h : M) => (op x1 (op x1 h))) (e11 x0 x1 x2)) : (op x1 (op x1 (d1 (i1 x0 x1 x2) x1 x2))) = (op x1 (op x1 x0))))
  have e35 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((e22 x0 (op x0 (d1 x1 x0 x2))).symm : (op x0 (d1 x1 x0 x2)) = (d2 (op x0 (op x0 (d1 x1 x0 x2))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e17 x0 x1 x2)) : (d2 (op x0 (op x0 (d1 x1 x0 x2))) x0) = (d2 x1 x0)))
  have e48 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2)).trans ((e25 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2) = (d1 x0 x1 x3)))
  have e52 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e48 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e61 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i1 x1 x0 x2)) = (d1 x0 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e26 x1 x0 x2)) : (op (op x0 x1) (i1 x1 x0 x2)) = (op (op x0 x1) (op x0 (op x0 x1)))).trans ((e9 x0 x1 x0) : (op (op x0 x1) (op x0 (op x0 x1))) = (d1 x0 x1 x0)))
  have e64 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) x1 x2) = (op x1 x0) := fun x0 x1 x2 => (((e26 (d2 x0 x1) x1 x2) : (i1 (d2 x0 x1) x1 x2) = (op x1 (op x1 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e21 x1 x0)) : (op x1 (op x1 (d2 x0 x1))) = (op x1 x0)))
  have e78 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 x1 (d2 x0 x1) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e64 x0 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (i1 (d2 x0 x1) x1 x0))).trans ((congrArg (fun (h : M) => (op h (i1 (d2 x0 x1) x1 x0))) (e21 x1 x0).symm) : (op x0 (i1 (d2 x0 x1) x1 x0)) = (op (op x1 (d2 x0 x1)) (i1 (d2 x0 x1) x1 x0)))).trans ((e61 x1 (d2 x0 x1) x0) : (op (op x1 (d2 x0 x1)) (i1 (d2 x0 x1) x1 x0)) = (d1 x1 (d2 x0 x1) x1)))
  have e79 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (d2 (d1 x1 x0 x1) (op x1 x0)) := fun x0 x1 x2 => (((e22 (op x1 x0) (i1 x0 x1 x2)).symm : (i1 x0 x1 x2) = (d2 (op (op x1 x0) (i1 x0 x1 x2)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e61 x1 x0 x2)) : (d2 (op (op x1 x0) (i1 x0 x1 x2)) (op x1 x0)) = (d2 (d1 x1 x0 x1) (op x1 x0))))
  have e209 : ∀ (x0 x1 x2 : M), (d1 (d2 (d1 x0 x1 x0) (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e79 x1 x0 x0).symm) : (d1 (d2 (d1 x0 x1 x0) (op x0 x1)) x0 x2) = (d1 (i1 x1 x0 x0) x0 x2)).trans ((e52 x1 x0 x0 x2) : (d1 (i1 x1 x0 x0) x0 x2) = x1))
  have e499 : ∀ (x0 x2 x3 : M), (d2 (d1 x0 (d1 x3 x0 x2) x0) (op x0 (d1 x3 x0 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x0 x2)) (fun (h : M) => ⟨(d2 (d1 x0 h x0) (op x0 h)), (e209 x0 h x2)⟩) (d2 (d1 x0 (d1 x3 x0 x2) x0) (op x0 (d1 x3 x0 x2))) x3 (e209 x0 (d1 x3 x0 x2) x2)
  obtain ⟨d3, e500⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (d1 x1 x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (d2 (d1 x1 x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e502 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e500 x0 x1)) : (d1 (d3 x0 x1) x1 x2) = (d1 (d2 (d1 x1 x0 x1) (op x1 x0)) x1 x2)).trans ((e209 x1 x0 x2) : (d1 (d2 (d1 x1 x0 x1) (op x1 x0)) x1 x2) = x0))
  have e503 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2) x1) = x0 := fun x0 x1 x2 => (((e500 (d1 x0 x1 x2) x1) : (d3 (d1 x0 x1 x2) x1) = (d2 (d1 x1 (d1 x0 x1 x2) x1) (op x1 (d1 x0 x1 x2)))).trans ((e499 x1 x2 x0) : (d2 (d1 x1 (d1 x0 x1 x2) x1) (op x1 (d1 x0 x1 x2))) = x0))
  have e535 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e35 x1 (d3 x0 x1) x0).symm : (d2 (d3 x0 x1) x1) = (op x1 (d1 (d3 x0 x1) x1 x0))).trans ((congrArg (fun (h : M) => (op x1 h)) (e502 x0 x1 x0)) : (op x1 (d1 (d3 x0 x1) x1 x0)) = (op x1 x0)))
  have e547 : ∀ (x0 x1 : M), (d3 (op x0 (op x1 x0)) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e78 x0 x1)) : (d3 (op x0 (op x1 x0)) (d2 x0 x1)) = (d3 (d1 x1 (d2 x0 x1) x1) (d2 x0 x1))).trans ((e503 x1 (d2 x0 x1) x1) : (d3 (d1 x1 (d2 x0 x1) x1) (d2 x0 x1)) = x1))
  have e604 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e535 x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (d2 (d3 x1 x0) x0))).trans ((e21 x0 (d3 x1 x0)) : (op x0 (d2 (d3 x1 x0) x0)) = (d3 x1 x0)))
  have e630 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) (d3 x1 x0)) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 (op (op x0 x1) h) x1)) (e604 x0 x1).symm) : (d3 (op (op x0 x1) (d3 x1 x0)) x1) = (d3 (op (op x0 x1) (op x0 (op x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d3 (op (op x0 x1) (op x0 (op x0 x1))) h)) (e22 x0 x1).symm) : (d3 (op (op x0 x1) (op x0 (op x0 x1))) x1) = (d3 (op (op x0 x1) (op x0 (op x0 x1))) (d2 (op x0 x1) x0)))).trans ((e547 (op x0 x1) x0) : (d3 (op (op x0 x1) (op x0 (op x0 x1))) (d2 (op x0 x1) x0)) = x0))
  have e654 : ∀ (x1 x2 : M), (op (op (d3 x2 x1) x1) (d3 x1 (d3 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(op (op h x1) (d3 x1 h)), (e630 h x1)⟩) (op (op (d3 x2 x1) x1) (d3 x1 (d3 x2 x1))) x2 (e630 (d3 x2 x1) x1)
  obtain ⟨d4, e655⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x1) (d3 x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (d3 x1 x0)), fun x0 x1 => rfl⟩
  have e656 : ∀ (x0 x1 : M), (op (op x0 x1) (d3 x1 x0)) = (d4 x0 x1) := fun x0 x1 => ((e655 x0 x1).symm : (op (op x0 x1) (d3 x1 x0)) = (d4 x0 x1))
  have e657 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e655 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op x0 x1) (d3 x1 x0)) x1)).trans ((e630 x0 x1) : (d3 (op (op x0 x1) (d3 x1 x0)) x1) = x0))
  have e658 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e655 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (d3 x0 x1) x1) (d3 x1 (d3 x0 x1)))).trans ((e654 x1 x0) : (op (op (d3 x0 x1) x1) (d3 x1 (d3 x0 x1))) = x0))
  have e672 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e657 x0 x1).symm) : (d1 x0 x1 x2) = (d1 (d3 (d4 x0 x1) x1) x1 x2)).trans ((e502 (d4 x0 x1) x1 x2) : (d1 (d3 (d4 x0 x1) x1) x1 x2) = (d4 x0 x1)))
  have e679 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d4 x1 (d2 x0 x1)) := fun x0 x1 => (((e658 (op x0 (op x1 x0)) (d2 x0 x1)).symm : (op x0 (op x1 x0)) = (d4 (d3 (op x0 (op x1 x0)) (d2 x0 x1)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d4 h (d2 x0 x1))) (e547 x0 x1)) : (d4 (d3 (op x0 (op x1 x0)) (d2 x0 x1)) (d2 x0 x1)) = (d4 x1 (d2 x0 x1))))
  have e683 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) (op x0 x1)) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e656 x0 x1).symm) : (d2 (d4 x0 x1) (op x0 x1)) = (d2 (op (op x0 x1) (d3 x1 x0)) (op x0 x1))).trans ((e22 (op x0 x1) (d3 x1 x0)) : (d2 (op (op x0 x1) (d3 x1 x0)) (op x0 x1)) = (d3 x1 x0)))
  have e710 : ∀ (x0 x1 : M), (op (op x0 x0) (d4 x1 (d2 x0 x1))) = (d4 x0 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e679 x0 x1).symm) : (op (op x0 x0) (d4 x1 (d2 x0 x1))) = (op (op x0 x0) (op x0 (op x1 x0)))).trans ((e9 x0 x0 x1) : (op (op x0 x0) (op x0 (op x1 x0))) = (d1 x0 x0 x1))).trans ((e672 x0 x0 x1) : (d1 x0 x0 x1) = (d4 x0 x0)))
  have e712 : ∀ (x0 x1 : M), (d2 (d4 x0 (d2 x1 x0)) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e679 x1 x0).symm) : (d2 (d4 x0 (d2 x1 x0)) x1) = (d2 (op x1 (op x0 x1)) x1)).trans ((e22 x1 (op x0 x1)) : (d2 (op x1 (op x0 x1)) x1) = (op x0 x1)))
  have e780 : ∀ (x0 x1 : M), (d3 x0 x0) = (d4 x1 (d2 x0 x1)) := fun x0 x1 => ((((e683 x0 x0).symm : (d3 x0 x0) = (d2 (d4 x0 x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e710 x0 x1).symm) : (d2 (d4 x0 x0) (op x0 x0)) = (d2 (op (op x0 x0) (d4 x1 (d2 x0 x1))) (op x0 x0)))).trans ((e22 (op x0 x0) (d4 x1 (d2 x0 x1))) : (d2 (op (op x0 x0) (d4 x1 (d2 x0 x1))) (op x0 x0)) = (d4 x1 (d2 x0 x1))))
  have e796 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e535 x0 x0).symm : (op x0 x0) = (d2 (d3 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e780 x0 x1)) : (d2 (d3 x0 x0) x0) = (d2 (d4 x1 (d2 x0 x1)) x0))).trans ((e712 x1 x0) : (d2 (d4 x1 (d2 x0 x1)) x0) = (op x1 x0)))
  have e799 : ∀ (x0 x1 : M), (d3 (d3 x0 x0) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e780 x0 x1)) : (d3 (d3 x0 x0) (d2 x0 x1)) = (d3 (d4 x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e657 x1 (d2 x0 x1)) : (d3 (d4 x1 (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e820 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e796 x0 x1)) : (d2 (op x0 x0) x1) = (d2 (op x1 x0) x1)).trans ((e22 x1 x0) : (d2 (op x1 x0) x1) = x0))
  have e866 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e796 x1 x0).symm) : (d2 (op x0 x1) x2) = (d2 (op x1 x1) x2)).trans ((e820 x1 x2) : (d2 (op x1 x1) x2) = x1))
  have e961 : ∀ (x0 x1 x2 : M), (d3 (d3 (op x0 x1) (op x0 x1)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d3 (op x0 x1) (op x0 x1)) h)) (e866 x0 x1 x2).symm) : (d3 (d3 (op x0 x1) (op x0 x1)) x1) = (d3 (d3 (op x0 x1) (op x0 x1)) (d2 (op x0 x1) x2))).trans ((e799 (op x0 x1) x2) : (d3 (d3 (op x0 x1) (op x0 x1)) (d2 (op x0 x1) x2)) = x2))
  intro ua ub
  exact (e961 ua ua ua).symm.trans (e961 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op x0 (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
