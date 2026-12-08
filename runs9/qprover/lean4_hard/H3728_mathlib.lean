import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 x0) (op (op x2 x0) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 x0) (op (op x2 x0) x1))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c911 c900) (op (op c911 c900) c910))) = (op c901 (op (op c911 c901) (op (op c911 c901) c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x2 x1) (op (op x2 x1) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op x2 x1) (op (op x2 x1) x0))))) = x1)
    have s2_4 : (op c900 (op (op c911 c900) (op (op c911 c900) c910))) = (op c901 (op (op c911 c901) (op (op c911 c901) c910))) := (hyp : (op c900 (op (op c911 c900) (op (op c911 c900) c910))) = (op c901 (op (op c911 c901) (op (op c911 c901) c910))))
    have s2_7 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op c910 (op c900 (op (op c911 c900) (op (op c911 c900) c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s2_4) : (op c910 (op c910 (op c900 (op (op c911 c900) (op (op c911 c900) c910))))) = (op c910 (op c910 (op c901 (op (op c911 c901) (op (op c911 c901) c910))))))).trans ((s2_3 c910 c901 c911) : (op c910 (op c910 (op c901 (op (op c911 c901) (op (op c911 c901) c910))))) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op x2 (i1 x3 x1 x2)) (op (op x2 (i1 x3 x1 x2)) x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x2 x0) (op (op x2 x0) x1)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x2 x0) (op (op x2 x0) x1)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x2 x0) (op (op x2 x0) x1))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op x2 x0) (op (op x2 x0) x1))) x1 x2) x0 (e2 x1 x2 (op x0 (op (op x2 x0) (op (op x2 x0) x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x2 x1) (op (op x2 x1) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op (op x2 x1) (op (op x2 x1) x0))))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x1 x0) (op (op x1 x0) x2))) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op (op x1 x0) (op (op x1 x0) x2))) x2 x1) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2 x1) (op (op x1 (i1 x3 x2 x1)) (op (op x1 (i1 x3 x2 x1)) x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2 x1)) (fun (h : M) => ⟨(op h (op (op x1 h) (op (op x1 h) x2))), (e6 h x1 x2)⟩) (op (i1 x3 x2 x1) (op (op x1 (i1 x3 x2 x1)) (op (op x1 (i1 x3 x2 x1)) x2))) x3 (e6 (i1 x3 x2 x1) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x0) (op (op x1 x0) x2))) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x0) (op (op x1 x0) x2))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x0) x2))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x1 x0) (op (op x1 x0) x2))) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op x0 (op (op x1 x0) (op (op x1 x0) x2))) x2 x1)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op (op x1 x0) (op (op x1 x0) x2))) x2 x1) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x2 x1) : (d1 (i1 x0 x1 x2) x2 x1) = (op (i1 x0 x1 x2) (op (op x2 (i1 x0 x1 x2)) (op (op x2 (i1 x0 x1 x2)) x1)))).trans ((e7 x2 x1 x0) : (op (i1 x0 x1 x2) (op (op x2 (i1 x0 x1 x2)) (op (op x2 (i1 x0 x1 x2)) x1))) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x1 x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e9 x1 x2 x0).symm) : (op x0 (op x0 (d1 x1 x2 x0))) = (op x0 (op x0 (op x1 (op (op x2 x1) (op (op x2 x1) x0)))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op x1 (op (op x2 x1) (op (op x2 x1) x0))))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x0 x3) x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (d1 h x2 x0)), (e16 x0 h x2)⟩) (op x0 (d1 (op x0 x3) x2 x0)) x3 (e16 x0 (op x0 x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x0 x1)) := ⟨fun x0 x1 => (op x1 (d1 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e18 x1 x0).symm : (op x0 (d1 x1 x1 x0)) = (d2 x1 x0))
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (d1 x1 x1 x0)))).trans ((e16 x0 x1 x1) : (op x0 (op x0 (d1 x1 x1 x0))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (d1 (op x0 x1) (op x0 x1) x0))).trans ((e17 x0 (op x0 x1) x1) : (op x0 (d1 (op x0 x1) (op x0 x1) x0)) = x1))
  have e23 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 x3)) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(d1 h x2 x0), (e16 x0 h x2)⟩) (d1 (op x0 (op x0 x3)) x2 x0) x3 (e16 x0 (op x0 (op x0 x3)) x2)
  have e24 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) x2 x0) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (d1 (op x0 (op x0 x1)) x2 x0) = x1)
  have e25 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op x1 (op x1 x0)) := fun x0 x1 x2 => (((e16 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op x1 (op x1 (d1 (i1 x0 x1 x2) x2 x1)))).trans ((congrArg (fun (h : M) => (op x1 (op x1 h))) (e11 x0 x1 x2)) : (op x1 (op x1 (d1 (i1 x0 x1 x2) x2 x1))) = (op x1 (op x1 x0))))
  have e26 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 (d1 x2 x3 (op x1 x0))) = (op x0 x2) := fun x0 x1 x2 x3 => (((e9 x0 x1 (d1 x2 x3 (op x1 x0))).symm : (d1 x0 x1 (d1 x2 x3 (op x1 x0))) = (op x0 (op (op x1 x0) (op (op x1 x0) (d1 x2 x3 (op x1 x0)))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e16 (op x1 x0) x2 x3)) : (op x0 (op (op x1 x0) (op (op x1 x0) (d1 x2 x3 (op x1 x0))))) = (op x0 x2)))
  have e37 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d2 (d2 x0 x1) x1) := fun x0 x1 => (((e21 x1 (d1 x0 x0 x1)).symm : (d1 x0 x0 x1) = (d2 (op x1 (d1 x0 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e19 x1 x0)) : (d2 (op x1 (d1 x0 x0 x1)) x1) = (d2 (d2 x0 x1) x1)))
  have e47 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op x2 (d1 x0 x3 x2))) x1 x2)).trans ((e24 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op x2 (d1 x0 x3 x2))) x1 x2) = (d1 x0 x3 x2)))
  have e50 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2 x3)) (e47 x0 x3 x2 x1).symm) : (i1 (d1 x0 x1 x2) x2 x3) = (i1 (d1 x0 x3 x2) x2 x3)).trans ((e10 x0 x3 x2) : (i1 (d1 x0 x3 x2) x2 x3) = x0))
  have e51 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x3 x1) = x0 := fun x0 x1 x2 x3 => (((e47 (i1 x0 x1 x2) x2 x1 x3).symm : (d1 (i1 x0 x1 x2) x3 x1) = (d1 (i1 x0 x1 x2) x2 x1)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x2 x1) = x0))
  have e59 : ∀ (x0 x1 x2 x3 : M), (op x0 (i1 x1 (op x2 x0) x3)) = (d1 x0 x2 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 h)) (e25 x1 (op x2 x0) x3)) : (op x0 (i1 x1 (op x2 x0) x3)) = (op x0 (op (op x2 x0) (op (op x2 x0) x1)))).trans ((e9 x0 x2 x1) : (op x0 (op (op x2 x0) (op (op x2 x0) x1))) = (d1 x0 x2 x1)))
  have e76 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 (d1 x2 x3 (op x4 x0))) = (op x0 x2) := fun x0 x1 x2 x3 x4 => (((e47 x0 x4 (d1 x2 x3 (op x4 x0)) x1).symm : (d1 x0 x1 (d1 x2 x3 (op x4 x0))) = (d1 x0 x4 (d1 x2 x3 (op x4 x0)))).trans ((e26 x0 x4 x2 x3) : (d1 x0 x4 (d1 x2 x3 (op x4 x0))) = (op x0 x2)))
  have e79 : ∀ (x0 x1 x2 x3 x4 : M), (i1 (op x0 x1) (d1 x1 x2 (op x3 x0)) x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (i1 h (d1 x1 x2 (op x3 x0)) x4)) (e26 x0 x3 x1 x2).symm) : (i1 (op x0 x1) (d1 x1 x2 (op x3 x0)) x4) = (i1 (d1 x0 x3 (d1 x1 x2 (op x3 x0))) (d1 x1 x2 (op x3 x0)) x4)).trans ((e50 x0 x3 (d1 x1 x2 (op x3 x0)) x4) : (i1 (d1 x0 x3 (d1 x1 x2 (op x3 x0))) (d1 x1 x2 (op x3 x0)) x4) = x0))
  have e88 : ∀ (x0 x1 x2 x3 : M), (d2 (d1 x0 x1 x2) x0) = (i1 x2 (op x1 x0) x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x0)) (e59 x0 x2 x1 x3).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (op x0 (i1 x2 (op x1 x0) x3)) x0)).trans ((e21 x0 (i1 x2 (op x1 x0) x3)) : (d2 (op x0 (i1 x2 (op x1 x0) x3)) x0) = (i1 x2 (op x1 x0) x3)))
  have e138 : ∀ (x0 x1 x2 x3 x4 : M), (i1 x0 (d1 (d2 x0 x1) x2 (op x3 x1)) x4) = x1 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (i1 h (d1 (d2 x0 x1) x2 (op x3 x1)) x4)) (e20 x1 x0).symm) : (i1 x0 (d1 (d2 x0 x1) x2 (op x3 x1)) x4) = (i1 (op x1 (d2 x0 x1)) (d1 (d2 x0 x1) x2 (op x3 x1)) x4)).trans ((e79 x1 (d2 x0 x1) x2 x3 x4) : (i1 (op x1 (d2 x0 x1)) (d1 (d2 x0 x1) x2 (op x3 x1)) x4) = x1))
  have e156 : ∀ (x0 x1 x2 x3 x4 : M), (d2 (d1 x0 x1 x2) x0) = (i1 x2 (op x3 x0) x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d2 h x0)) (e47 x0 x3 x2 x1).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (d1 x0 x3 x2) x0)).trans ((e88 x0 x3 x2 x4) : (d2 (d1 x0 x3 x2) x0) = (i1 x2 (op x3 x0) x4)))
  have e178 : ∀ (x0 x1 x2 x3 x4 x5 : M), (i1 (d1 x0 x1 (op x2 x3)) (op x4 x3) x5) = x0 := fun x0 x1 x2 x3 x4 x5 => ((((e88 x3 x4 (d1 x0 x1 (op x2 x3)) x5).symm : (i1 (d1 x0 x1 (op x2 x3)) (op x4 x3) x5) = (d2 (d1 x3 x4 (d1 x0 x1 (op x2 x3))) x3)).trans ((congrArg (fun (h : M) => (d2 h x3)) (e76 x3 x4 x0 x1 x2)) : (d2 (d1 x3 x4 (d1 x0 x1 (op x2 x3))) x3) = (d2 (op x3 x0) x3))).trans ((e21 x3 x0) : (d2 (op x3 x0) x3) = x0))
  have e372 : ∀ (x1 x2 x3 x4 x5 x6 : M), (d1 (i1 x6 (op x4 x3) x5) x1 (op x2 x3)) = x6 := by
    intro x1 x2 x3 x4 x5 x6
    exact hfin (fun (h : M) => (i1 h (op x4 x3) x5)) (fun (h : M) => ⟨(d1 h x1 (op x2 x3)), (e178 h x1 x2 x3 x4 x5)⟩) (d1 (i1 x6 (op x4 x3) x5) x1 (op x2 x3)) x6 (e178 (i1 x6 (op x4 x3) x5) x1 x2 x3 x4 x5)
  obtain ⟨d3, e373⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 x0 x0 (op x0 x1)) := ⟨fun x0 x1 => (d1 x0 x0 (op x0 x1)), fun x0 x1 => rfl⟩
  have e374 : ∀ (x0 x1 : M), (d1 x0 x0 (op x0 x1)) = (d3 x0 x1) := fun x0 x1 => ((e373 x0 x1).symm : (d1 x0 x0 (op x0 x1)) = (d3 x0 x1))
  have e375 : ∀ (x0 x1 x2 x3 : M), (i1 (d3 x0 x1) (op x2 x1) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (op x2 x1) x3)) (e373 x0 x1)) : (i1 (d3 x0 x1) (op x2 x1) x3) = (i1 (d1 x0 x0 (op x0 x1)) (op x2 x1) x3)).trans ((e178 x0 x0 x0 x1 x2 x3) : (i1 (d1 x0 x0 (op x0 x1)) (op x2 x1) x3) = x0))
  have e376 : ∀ (x0 x1 x2 x3 : M), (d3 (i1 x0 (op x1 x2) x3) x2) = x0 := fun x0 x1 x2 x3 => (((e373 (i1 x0 (op x1 x2) x3) x2) : (d3 (i1 x0 (op x1 x2) x3) x2) = (d1 (i1 x0 (op x1 x2) x3) (i1 x0 (op x1 x2) x3) (op (i1 x0 (op x1 x2) x3) x2))).trans ((e372 (i1 x0 (op x1 x2) x3) (i1 x0 (op x1 x2) x3) x2 x1 x3 x0) : (d1 (i1 x0 (op x1 x2) x3) (i1 x0 (op x1 x2) x3) (op (i1 x0 (op x1 x2) x3) x2)) = x0))
  have e402 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 (op x2 x3)) = (d3 x0 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 (op x2 x3))) (e375 x0 x3 x2 x0).symm) : (d1 x0 x1 (op x2 x3)) = (d1 (i1 (d3 x0 x3) (op x2 x3) x0) x1 (op x2 x3))).trans ((e51 (d3 x0 x3) (op x2 x3) x0 x1) : (d1 (i1 (d3 x0 x3) (op x2 x3) x0) x1 (op x2 x3)) = (d3 x0 x3)))
  have e408 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d3 x2 x0)) = (op x0 x2) := fun x0 x1 x2 => (((e59 x0 (d3 x2 x0) x1 x0).symm : (d1 x0 x1 (d3 x2 x0)) = (op x0 (i1 (d3 x2 x0) (op x1 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e375 x2 x0 x1 x0)) : (op x0 (i1 (d3 x2 x0) (op x1 x0) x0)) = (op x0 x2)))
  obtain ⟨d4, e415⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i1 x0 (op x0 x1) x0) := ⟨fun x0 x1 => (i1 x0 (op x0 x1) x0), fun x0 x1 => rfl⟩
  have e416 : ∀ (x0 x1 : M), (i1 x0 (op x0 x1) x0) = (d4 x0 x1) := fun x0 x1 => ((e415 x0 x1).symm : (i1 x0 (op x0 x1) x0) = (d4 x0 x1))
  have e417 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e415 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (i1 x0 (op x0 x1) x0) x1)).trans ((e376 x0 x0 x1 x0) : (d3 (i1 x0 (op x0 x1) x0) x1) = x0))
  have e428 : ∀ (x0 x1 x2 : M), (d3 (d2 (d1 x0 x1 x2) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x0)) (e88 x0 x1 x2 x0)) : (d3 (d2 (d1 x0 x1 x2) x0) x0) = (d3 (i1 x2 (op x1 x0) x0) x0)).trans ((e376 x2 x1 x0 x0) : (d3 (i1 x2 (op x1 x0) x0) x0) = x2))
  have e435 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = (d1 x0 x0 x1) := fun x0 x1 => (((e374 x0 (d2 x1 x0)).symm : (d3 x0 (d2 x1 x0)) = (d1 x0 x0 (op x0 (d2 x1 x0)))).trans ((congrArg (fun (h : M) => (d1 x0 x0 h)) (e20 x0 x1)) : (d1 x0 x0 (op x0 (d2 x1 x0))) = (d1 x0 x0 x1)))
  have e446 : ∀ (x0 x1 x2 : M), (i1 x0 (d3 (d2 x0 x1) x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 x0 h x2)) (e374 (d2 x0 x1) x1).symm) : (i1 x0 (d3 (d2 x0 x1) x1) x2) = (i1 x0 (d1 (d2 x0 x1) (d2 x0 x1) (op (d2 x0 x1) x1)) x2)).trans ((e138 x0 x1 (d2 x0 x1) (d2 x0 x1) x2) : (i1 x0 (d1 (d2 x0 x1) (d2 x0 x1) (op (d2 x0 x1) x1)) x2) = x1))
  have e458 : ∀ (x0 x1 : M), (d1 x0 x1 x1) = (op x0 (d4 x1 x0)) := fun x0 x1 => (((e59 x0 x1 x1 x1).symm : (d1 x0 x1 x1) = (op x0 (i1 x1 (op x1 x0) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e416 x1 x0)) : (op x0 (i1 x1 (op x1 x0) x1)) = (op x0 (d4 x1 x0))))
  have e463 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) x0) = (d4 x2 x0) := fun x0 x1 x2 => (((e156 x0 x1 x2 x2 x2) : (d2 (d1 x0 x1 x2) x0) = (i1 x2 (op x2 x0) x2)).trans ((e416 x2 x0) : (i1 x2 (op x2 x0) x2) = (d4 x2 x0)))
  have e503 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (d4 x2 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 x1 h)) (e417 x2 x0).symm) : (d1 x0 x1 x2) = (d1 x0 x1 (d3 (d4 x2 x0) x0))).trans ((e408 x0 x1 (d4 x2 x0)) : (d1 x0 x1 (d3 (d4 x2 x0) x0)) = (op x0 (d4 x2 x0))))
  have e533 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 (d2 (d3 x2 x1) x2) x2) := fun x0 x1 x2 => (((e428 x2 x0 (op x0 x1)).symm : (op x0 x1) = (d3 (d2 (d1 x2 x0 (op x0 x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d3 (d2 h x2) x2)) (e402 x2 x0 x0 x1)) : (d3 (d2 (d1 x2 x0 (op x0 x1)) x2) x2) = (d3 (d2 (d3 x2 x1) x2) x2)))
  have e664 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((e458 x0 x1) : (d1 x0 x1 x1) = (op x0 (d4 x1 x0))).trans ((e503 x0 x2 x1).symm : (op x0 (d4 x1 x0)) = (d1 x0 x2 x1)))
  have e667 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = (d1 x0 x1 x1) := fun x0 x1 => (((e37 x0 x1).symm : (d2 (d2 x0 x1) x1) = (d1 x0 x0 x1)).trans ((e664 x0 x1 x0).symm : (d1 x0 x0 x1) = (d1 x0 x1 x1)))
  have e925 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = x1 := fun x0 x1 x2 => (((((e533 x0 (d2 x1 x2) x2) : (op x0 (d2 x1 x2)) = (d3 (d2 (d3 x2 (d2 x1 x2)) x2) x2)).trans ((congrArg (fun (h : M) => (d3 (d2 h x2) x2)) (e435 x2 x1)) : (d3 (d2 (d3 x2 (d2 x1 x2)) x2) x2) = (d3 (d2 (d1 x2 x2 x1) x2) x2))).trans ((congrArg (fun (h : M) => (d3 h x2)) (e463 x2 x2 x1)) : (d3 (d2 (d1 x2 x2 x1) x2) x2) = (d3 (d4 x1 x2) x2))).trans ((e417 x1 x2) : (d3 (d4 x1 x2) x2) = x1))
  have e947 : ∀ (x0 x1 x2 x3 : M), (i1 (d2 x0 x1) x2 x3) = (op x2 x0) := fun x0 x1 x2 x3 => (((e25 (d2 x0 x1) x2 x3) : (i1 (d2 x0 x1) x2 x3) = (op x2 (op x2 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (op x2 h)) (e925 x2 x0 x1)) : (op x2 (op x2 (d2 x0 x1))) = (op x2 x0)))
  have e1006 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x1) x2 x3) = x0 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (i1 h x2 x3)) (e667 x0 x1).symm) : (i1 (d1 x0 x1 x1) x2 x3) = (i1 (d2 (d2 x0 x1) x1) x2 x3)).trans ((e947 (d2 x0 x1) x1 x2 x3) : (i1 (d2 (d2 x0 x1) x1) x2 x3) = (op x2 (d2 x0 x1)))).trans ((e925 x2 x0 x1) : (op x2 (d2 x0 x1)) = x0))
  have e1023 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e446 (d1 x1 x0 x0) x0 x0).symm : x0 = (i1 (d1 x1 x0 x0) (d3 (d2 (d1 x1 x0 x0) x0) x0) x0)).trans ((e1006 x1 x0 (d3 (d2 (d1 x1 x0 x0) x0) x0) x0) : (i1 (d1 x1 x0 x0) (d3 (d2 (d1 x1 x0 x0) x0) x0) x0) = x1))
  intro ua ub
  exact (e1023 ua ua).symm.trans (e1023 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 x0) (op (op x2 x0) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
