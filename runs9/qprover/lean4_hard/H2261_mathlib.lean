import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x1 x0) (op (op x0 x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x1 x0) (op (op x0 x1) (op x2 x1))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c900) (op (op c900 c910) (op c911 c910))) = (op (op c910 c901) (op (op c901 c910) (op c911 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x0 x1) (op (op x1 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x0 x1) (op (op x1 x0) (op x2 x0))))) = x1)
    have s2_4 : (op (op c910 c900) (op (op c900 c910) (op c911 c910))) = (op (op c910 c901) (op (op c901 c910) (op c911 c910))) := (hyp : (op (op c910 c900) (op (op c900 c910) (op c911 c910))) = (op (op c910 c901) (op (op c901 c910) (op c911 c910))))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op c910 (op (op c910 c900) (op (op c900 c910) (op c911 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s2_4) : (op c910 (op c910 (op (op c910 c900) (op (op c900 c910) (op c911 c910))))) = (op c910 (op c910 (op (op c910 c901) (op (op c901 c910) (op c911 c910))))))).trans ((s2_3 c910 c901 c911) : (op c910 (op c910 (op (op c910 c901) (op (op c901 c910) (op c911 c910))))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (i1 x3 x1 x2)) (op (op (i1 x3 x1 x2) x1) (op x2 x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x0 x1) (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x0 x1) (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 x0) (op (op x0 x1) (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 x0) (op (op x0 x1) (op x2 x1))) x1 x2) x0 (e2 x1 x2 (op (op x1 x0) (op (op x0 x1) (op x2 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x0 x1) (op (op x1 x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x0 x1) (op (op x1 x0) (op x2 x0))))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) (op (op x1 x0) (op x2 x0))) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op x0 x1) (op (op x1 x0) (op x2 x0))) x0 x2) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op x0 (i1 x3 x0 x2)) (op (op (i1 x3 x0 x2) x0) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 h x0 x2)) (fun (h : M) => ⟨(op (op x0 h) (op (op h x0) (op x2 x0))), (e6 x0 h x2)⟩) (op (op x0 (i1 x3 x0 x2)) (op (op (i1 x3 x0 x2) x0) (op x2 x0))) x3 (e6 x0 (i1 x3 x0 x2) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 x0) (op (op x0 x1) (op x2 x1))) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op (op x0 x1) (op x2 x1))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x1 x0) (op x2 x0))) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op x0 x1) (op (op x1 x0) (op x2 x0))) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 x0) (op (op x0 x1) (op x2 x1))) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op x1 x0) (op (op x0 x1) (op x2 x1))) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op x1 (i1 x0 x1 x2)) (op (op (i1 x0 x1 x2) x1) (op x2 x1)))).trans ((e7 x1 x2 x0) : (op (op x1 (i1 x0 x1 x2)) (op (op (i1 x0 x1 x2) x1) (op x2 x1))) = x0))
  have e18 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e9 x0 x1 x2).symm) : (op x0 (op x0 (d1 x1 x0 x2))) = (op x0 (op x0 (op (op x0 x1) (op (op x1 x0) (op x2 x0)))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op x0 x1) (op (op x1 x0) (op x2 x0))))) = x1))
  have e19 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x0 x3) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e18 x0 h x2)⟩) (op x0 (d1 (op x0 x3) x0 x2)) x3 (e18 x0 (op x0 x3) x2)
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e20 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d2 x1 x0))
  have e22 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e20 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (d1 x1 x0 x1)))).trans ((e18 x0 x1 x1) : (op x0 (op x0 (d1 x1 x0 x1))) = x1))
  have e23 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e20 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (d1 (op x0 x1) x0 (op x0 x1)))).trans ((e19 x0 (op x0 x1) x1) : (op x0 (d1 (op x0 x1) x0 (op x0 x1))) = x1))
  have e24 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x0 x1) x0 x2)) = x1 := fun x0 x1 x2 => ((e19 x0 x2 x1) : (op x0 (d1 (op x0 x1) x0 x2)) = x1)
  have e25 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 x3)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(d1 h x0 x2), (e18 x0 h x2)⟩) (d1 (op x0 (op x0 x3)) x0 x2) x3 (e18 x0 (op x0 (op x0 x3)) x2)
  have e26 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e25 x0 x2 x1) : (d1 (op x0 (op x0 x1)) x0 x2) = x1)
  have e27 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op x1 (op x1 x0)) := fun x0 x1 x2 => (((e18 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op x1 (op x1 (d1 (i1 x0 x1 x2) x1 x2)))).trans ((congrArg (fun (h : M) => (op x1 (op x1 h))) (e11 x0 x1 x2)) : (op x1 (op x1 (d1 (i1 x0 x1 x2) x1 x2))) = (op x1 (op x1 x0))))
  have e37 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x0 x2)) = (d2 x1 x0) := fun x0 x1 x2 => (((e23 x0 (op x0 (d1 x1 x0 x2))).symm : (op x0 (d1 x1 x0 x2)) = (d2 (op x0 (op x0 (d1 x1 x0 x2))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e18 x0 x1 x2)) : (d2 (op x0 (op x0 (d1 x1 x0 x2))) x0) = (d2 x1 x0)))
  have e48 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x0 x2) = (d2 x1 x0) := fun x0 x1 x2 => (((e23 x0 (d1 (op x0 x1) x0 x2)).symm : (d1 (op x0 x1) x0 x2) = (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e24 x0 x1 x2)) : (d2 (op x0 (d1 (op x0 x1) x0 x2)) x0) = (d2 x1 x0)))
  have e51 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) (op x0 x0) x2) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x0) x2)) (e9 x0 x0 x1).symm) : (d1 (d1 x0 x0 x1) (op x0 x0) x2) = (d1 (op (op x0 x0) (op (op x0 x0) (op x1 x0))) (op x0 x0) x2)).trans ((e26 (op x0 x0) (op x1 x0) x2) : (d1 (op (op x0 x0) (op (op x0 x0) (op x1 x0))) (op x0 x0) x2) = (op x1 x0)))
  have e53 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e18 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2)).trans ((e26 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2) = (d1 x0 x1 x3)))
  have e54 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e26 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op x1 (op x1 (d1 x0 x1 x0))) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op x1 h) x1 x2)) (e21 x1 x0)) : (d1 (op x1 (op x1 (d1 x0 x1 x0))) x1 x2) = (d1 (op x1 (d2 x0 x1)) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e22 x1 x0)) : (d1 (op x1 (d2 x0 x1)) x1 x2) = (d1 x0 x1 x2)))
  have e56 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e53 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e83 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e51 x1 x0 x0).symm : (op x0 x1) = (d1 (d1 x1 x1 x0) (op x1 x1) x0)).trans ((congrArg (fun (h : M) => (d1 h (op x1 x1) x0)) (e53 x1 x1 x2 x0).symm) : (d1 (d1 x1 x1 x0) (op x1 x1) x0) = (d1 (d1 x1 x1 x2) (op x1 x1) x0))).trans ((e51 x1 x2 x0) : (d1 (d1 x1 x1 x2) (op x1 x1) x0) = (op x2 x1)))
  have e84 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e51 x0 x0 x0).symm : (op x0 x0) = (d1 (d1 x0 x0 x0) (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0) x0)) (e54 x0 x0 x1)) : (d1 (d1 x0 x0 x0) (op x0 x0) x0) = (d1 (d1 x0 x0 x1) (op x0 x0) x0))).trans ((e51 x0 x1 x0) : (d1 (d1 x0 x0 x1) (op x0 x0) x0) = (op x1 x0)))
  have e92 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e83 x2 x1 x0).symm) : (d2 (op x0 x1) x2) = (d2 (op x2 x1) x2)).trans ((e23 x2 x1) : (d2 (op x2 x1) x2) = x1))
  have e93 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1 x2) = (op x3 (op x1 x0)) := fun x0 x1 x2 x3 => (((e27 x0 x1 x2) : (i1 x0 x1 x2) = (op x1 (op x1 x0))).trans ((e83 x1 (op x1 x0) x3) : (op x1 (op x1 x0)) = (op x3 (op x1 x0))))
  have e95 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 x1 x2 x3)) = (d2 x1 x2) := fun x0 x1 x2 x3 => (((e83 x2 (d1 x1 x2 x3) x0).symm : (op x0 (d1 x1 x2 x3)) = (op x2 (d1 x1 x2 x3))).trans ((e37 x2 x1 x3) : (op x2 (d1 x1 x2 x3)) = (d2 x1 x2)))
  have e96 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 x1) x2 x3) = (d2 x1 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x2 x3)) (e83 x2 x1 x0).symm) : (d1 (op x0 x1) x2 x3) = (d1 (op x2 x1) x2 x3)).trans ((e48 x2 x1 x3) : (d1 (op x2 x1) x2 x3) = (d2 x1 x2)))
  have e101 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e9 x1 x0 x1).symm : (d1 x0 x1 x1) = (op (op x1 x0) (op (op x0 x1) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op (op x1 x0) (op (op x0 x1) h))) (e84 x1 x2)) : (op (op x1 x0) (op (op x0 x1) (op x1 x1))) = (op (op x1 x0) (op (op x0 x1) (op x2 x1))))).trans ((e9 x1 x0 x2) : (op (op x1 x0) (op (op x0 x1) (op x2 x1))) = (d1 x0 x1 x2)))
  have e126 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x0 x2) := fun x0 x1 x2 => (((e54 x0 x0 x1).symm : (d1 x0 x0 x1) = (d1 x0 x0 x0)).trans ((e101 x0 x0 x2) : (d1 x0 x0 x0) = (d1 x0 x0 x2)))
  have e140 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (i1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((((congrArg (fun (h : M) => (d1 h x3 x4)) (e93 x0 x1 x2 x3)) : (d1 (i1 x0 x1 x2) x3 x4) = (d1 (op x3 (op x1 x0)) x3 x4)).trans ((e48 x3 (op x1 x0) x4) : (d1 (op x3 (op x1 x0)) x3 x4) = (d2 (op x1 x0) x3))).trans ((e92 x1 x0 x3) : (d2 (op x1 x0) x3) = x0))
  have e148 : ∀ (x1 x2 x3 x4 x5 : M), (i1 (d1 x5 x3 x4) x1 x2) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (d1 h x3 x4)) (fun (h : M) => ⟨(i1 h x1 x2), (e140 h x1 x2 x3 x4)⟩) (i1 (d1 x5 x3 x4) x1 x2) x5 (e140 (d1 x5 x3 x4) x1 x2 x3 x4)
  have e149 : ∀ (x0 x1 x2 x3 x4 : M), (i1 (d1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => ((e148 x3 x4 x1 x2 x0) : (i1 (d1 x0 x1 x2) x3 x4) = x0)
  have e150 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2) = (d1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e56 x0 x3 x4 x0).symm) : (d1 x0 x1 x2) = (d1 (i1 (d1 x0 x3 x4) x3 x0) x1 x2)).trans ((e140 (d1 x0 x3 x4) x3 x0 x1 x2) : (d1 (i1 (d1 x0 x3 x4) x3 x0) x1 x2) = (d1 x0 x3 x4)))
  have e163 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x0 x1) = (i1 (op x1 x0) x2 x3) := fun x0 x1 x2 x3 => (((e149 (d1 x0 x0 x1) (op x0 x0) x0 x2 x3).symm : (d1 x0 x0 x1) = (i1 (d1 (d1 x0 x0 x1) (op x0 x0) x0) x2 x3)).trans ((congrArg (fun (h : M) => (i1 h x2 x3)) (e51 x0 x1 x0)) : (i1 (d1 (d1 x0 x0 x1) (op x0 x0) x0) x2 x3) = (i1 (op x1 x0) x2 x3)))
  have e170 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x0 x1) = (d1 x0 x2 x3) := fun x0 x1 x2 x3 => (((e126 x0 x0 x1).symm : (d1 x0 x0 x1) = (d1 x0 x0 x0)).trans ((e150 x0 x0 x0 x2 x3) : (d1 x0 x0 x0) = (d1 x0 x2 x3)))
  have e224 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => ((((e95 x0 x0 x0 x0).symm : (d2 x0 x0) = (op x0 (d1 x0 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e170 x0 x0 x1 x0)) : (op x0 (d1 x0 x0 x0)) = (op x0 (d1 x0 x1 x0)))).trans ((e95 x0 x0 x1 x0) : (op x0 (d1 x0 x1 x0)) = (d2 x0 x1)))
  have e559 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((((e149 x0 x1 x0 x0 x0).symm : x0 = (i1 (d1 x0 x1 x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e9 x1 x0 x0).symm) : (i1 (d1 x0 x1 x0) x0 x0) = (i1 (op (op x1 x0) (op (op x0 x1) (op x0 x1))) x0 x0))).trans ((e163 (op (op x0 x1) (op x0 x1)) (op x1 x0) x0 x0).symm : (i1 (op (op x1 x0) (op (op x0 x1) (op x0 x1))) x0 x0) = (d1 (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op x0 x1)) (op x1 x0)))).trans ((e96 (op x0 x1) (op x0 x1) (op (op x0 x1) (op x0 x1)) (op x1 x0)) : (d1 (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op x0 x1)) (op x1 x0)) = (d2 (op x0 x1) (op (op x0 x1) (op x0 x1))))).trans ((e224 (op x0 x1) (op (op x0 x1) (op x0 x1))).symm : (d2 (op x0 x1) (op (op x0 x1) (op x0 x1))) = (d2 (op x0 x1) (op x0 x1)))).trans ((e92 x0 x1 (op x0 x1)) : (d2 (op x0 x1) (op x0 x1)) = x1))
  intro ua ub
  exact (e559 ua ua).symm.trans (e559 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x1 x0) (op (op x0 x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
