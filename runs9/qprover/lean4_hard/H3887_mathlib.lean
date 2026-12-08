import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x1) (op x0 x0))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x1) (op x0 x0))) x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c911 c910) (op c900 c900))) = (op c901 (op (op c911 c910) (op c901 c901))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x1 x1))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x1 x1))) x0))) = x1)
    have s2_4 : (op c900 (op (op c911 c910) (op c900 c900))) = (op c901 (op (op c911 c910) (op c901 c901))) := (hyp : (op c900 (op (op c911 c910) (op c900 c900))) = (op c901 (op (op c911 c910) (op c901 c901))))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op c910 (op (op c900 (op (op c911 c910) (op c900 c900))) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h c910)))) s2_4) : (op c910 (op c910 (op (op c900 (op (op c911 c910) (op c900 c900))) c910))) = (op c910 (op c910 (op (op c901 (op (op c911 c910) (op c901 c901))) c910))))).trans ((s2_3 c910 c901 c911) : (op c910 (op c910 (op (op c901 (op (op c911 c910) (op c901 c901))) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op x2 x1) (op (i1 x3 x1 x2) (i1 x3 x1 x2)))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x2 x1) (op x0 x0)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x2 x1) (op x0 x0)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x2 x1) (op x0 x0))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op x2 x1) (op x0 x0))) x1 x2) x0 (e2 x1 x2 (op x0 (op (op x2 x1) (op x0 x0))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x1 x1))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x1 x1))) x0))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x1 x2) (op x0 x0))) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op (op x1 x2) (op x0 x0))) x2 x1) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2 x1) (op (op x1 x2) (op (i1 x3 x2 x1) (i1 x3 x2 x1)))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2 x1)) (fun (h : M) => ⟨(op h (op (op x1 x2) (op h h))), (e6 h x1 x2)⟩) (op (i1 x3 x2 x1) (op (op x1 x2) (op (i1 x3 x2 x1) (i1 x3 x2 x1)))) x3 (e6 (i1 x3 x2 x1) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) (op x0 x0))) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) (op x0 x0))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op x0 x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x1 x2) (op x0 x0))) = (d1 x0 x1 x2))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x2 x1) : (d1 (i1 x0 x1 x2) x2 x1) = (op (i1 x0 x1 x2) (op (op x2 x1) (op (i1 x0 x1 x2) (i1 x0 x1 x2))))).trans ((e7 x2 x1 x0) : (op (i1 x0 x1 x2) (op (op x2 x1) (op (i1 x0 x1 x2) (i1 x0 x1 x2)))) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e9 x1 x2 x0).symm) : (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x1 x1))) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x1 x1))) x0))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x2 x0) x0)), (e16 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x2 x0) x0)) x3 (e16 x0 (op x0 x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x0 x1) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x0 x1) x1)), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e16 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0))).trans ((e17 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0)) = x1))
  have e23 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op x0 x3)) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e16 x0 h x2)⟩) (op (d1 (op x0 (op x0 x3)) x2 x0) x0) x3 (e16 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => ((e24 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d3 x0 x1))
  have e26 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e24 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e16 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e27 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e24 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0)).trans ((e23 x0 (op x0 (op x0 x1)) x1) : (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0) = x1))
  have e28 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e23 x0 x2 x1) : (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1)
  have e29 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 (op x3 x0))) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d1 h x2 x0), (e16 x0 h x2)⟩) (d1 (op x0 (op x0 (op x3 x0))) x2 x0) x3 (e16 x0 (op x0 (op x0 (op x3 x0))) x2)
  have e30 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1 := fun x0 x1 x2 => ((e29 x0 x2 x1) : (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1)
  have e31 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op x1 (op x1 (op x0 x1))) := fun x0 x1 x2 => (((e16 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op x1 (op x1 (op (d1 (i1 x0 x1 x2) x2 x1) x1)))).trans ((congrArg (fun (h : M) => (op x1 (op x1 (op h x1)))) (e11 x0 x1 x2)) : (op x1 (op x1 (op (d1 (i1 x0 x1 x2) x2 x1) x1))) = (op x1 (op x1 (op x0 x1)))))
  have e34 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d2 x2 x1)) = (op x0 (op x2 (op x0 x0))) := fun x0 x1 x2 => (((e9 x0 x1 (d2 x2 x1)).symm : (d1 x0 x1 (d2 x2 x1)) = (op x0 (op (op x1 (d2 x2 x1)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x0 x0)))) (e20 x1 x2)) : (op x0 (op (op x1 (d2 x2 x1)) (op x0 x0))) = (op x0 (op x2 (op x0 x0)))))
  have e42 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e21 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e26 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e46 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d3 x0 x2) := fun x0 x1 x2 => (((e27 x2 (op (d1 x0 x1 x2) x2)).symm : (op (d1 x0 x1 x2) x2) = (d3 (op x2 (op x2 (op (d1 x0 x1 x2) x2))) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e16 x2 x0 x1)) : (d3 (op x2 (op x2 (op (d1 x0 x1 x2) x2))) x2) = (d3 x0 x2)))
  have e48 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 h) x0)) (e20 x0 x1).symm) : (d3 (op x0 x1) x0) = (d3 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((e27 x0 (d2 x1 x0)) : (d3 (op x0 (op x0 (d2 x1 x0))) x0) = (d2 x1 x0)))
  have e70 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 (op x1 x0)) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 (op x1 x0)) x2 x1))) (e28 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 (op x1 x0)) x2 x1)) = (d2 (op (d1 (op x1 (op x1 x0)) x2 x1) x1) (d1 (op x1 (op x1 x0)) x2 x1))).trans ((e21 (d1 (op x1 (op x1 x0)) x2 x1) x1) : (d2 (op (d1 (op x1 (op x1 x0)) x2 x1) x1) (d1 (op x1 (op x1 x0)) x2 x1)) = x1))
  have e79 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op x2 (op (d1 x0 x3 x2) x2))) x1 x2)).trans ((e30 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op x2 (op (d1 x0 x3 x2) x2))) x1 x2) = (d1 x0 x3 x2)))
  have e83 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((((e30 x1 (d1 x0 x0 x1) x2).symm : (d1 x0 x0 x1) = (d1 (op x1 (op x1 (op (d1 x0 x0 x1) x1))) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (op x1 (op x1 h)) x2 x1)) (e25 x0 x1)) : (d1 (op x1 (op x1 (op (d1 x0 x0 x1) x1))) x2 x1) = (d1 (op x1 (op x1 (d3 x0 x1))) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e26 x1 x0)) : (d1 (op x1 (op x1 (d3 x0 x1))) x2 x1) = (d1 x0 x2 x1)))
  have e89 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e42 x1 x0).symm) : (d2 (d2 x0 x1) x1) = (d2 (op x1 (d3 x0 x1)) x1)).trans ((e21 x1 (d3 x0 x1)) : (d2 (op x1 (d3 x0 x1)) x1) = (d3 x0 x1)))
  have e96 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = (d3 (d2 x0 x1) x1) := fun x0 x1 => (((e48 x1 (d3 x0 x1)).symm : (d2 (d3 x0 x1) x1) = (d3 (op x1 (d3 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e42 x1 x0)) : (d3 (op x1 (d3 x0 x1)) x1) = (d3 (d2 x0 x1) x1)))
  have e98 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x3 x1) = x0 := fun x0 x1 x2 x3 => (((e79 (i1 x0 x1 x2) x2 x1 x3).symm : (d1 (i1 x0 x1 x2) x3 x1) = (d1 (i1 x0 x1 x2) x2 x1)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x2 x1) = x0))
  have e106 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (d1 x0 x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x2 x1))) (e46 x0 x2 x1).symm) : (d2 (d3 x0 x1) (d1 x0 x2 x1)) = (d2 (op (d1 x0 x2 x1) x1) (d1 x0 x2 x1))).trans ((e21 (d1 x0 x2 x1) x1) : (d2 (op (d1 x0 x2 x1) x1) (d1 x0 x2 x1)) = x1))
  obtain ⟨d4, e121⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op x0 (op x0 x1)) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 (op x0 x1)) x0 x0), fun x0 x1 => rfl⟩
  have e123 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e121 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1))).trans ((e70 x0 x1 x1) : (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1)) = x1))
  have e130 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e123 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (d2 x1 (d4 x0 x1)))).trans ((e20 (d4 x0 x1) x1) : (op (d4 x0 x1) (d2 x1 (d4 x0 x1))) = x1))
  have e131 : ∀ (x0 x1 : M), (d2 x0 (d4 x0 x1)) = (d3 x1 (d4 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d4 x0 x1))) (e123 x1 x0).symm) : (d2 x0 (d4 x0 x1)) = (d2 (d2 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e89 x1 (d4 x0 x1)) : (d2 (d2 x1 (d4 x0 x1)) (d4 x0 x1)) = (d3 x1 (d4 x0 x1))))
  have e165 : ∀ (x0 : M), (d3 x0 (d4 x0 x0)) = x0 := fun x0 => (((e131 x0 x0).symm : (d3 x0 (d4 x0 x0)) = (d2 x0 (d4 x0 x0))).trans ((e123 x0 x0) : (d2 x0 (d4 x0 x0)) = x0))
  have e259 : ∀ (x0 x1 x2 : M), (i1 x0 x0 x1) = (d1 x0 x2 (d2 x0 x2)) := fun x0 x1 x2 => (((e31 x0 x0 x1) : (i1 x0 x0 x1) = (op x0 (op x0 (op x0 x0)))).trans ((e34 x0 x2 x0).symm : (op x0 (op x0 (op x0 x0))) = (d1 x0 x2 (d2 x0 x2))))
  have e285 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (i1 x0 x0 x2) := fun x0 x1 x2 => ((((e83 x0 x1 (d4 x1 x0)) : (d1 x0 x0 x1) = (d1 x0 (d4 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d1 x0 (d4 x1 x0) h)) (e123 x0 x1).symm) : (d1 x0 (d4 x1 x0) x1) = (d1 x0 (d4 x1 x0) (d2 x0 (d4 x1 x0))))).trans ((e259 x0 x2 (d4 x1 x0)).symm : (d1 x0 (d4 x1 x0) (d2 x0 (d4 x1 x0))) = (i1 x0 x0 x2)))
  have e291 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (i1 x0 x0 x3) := fun x0 x1 x2 x3 => (((e79 x0 x0 x2 x1).symm : (d1 x0 x1 x2) = (d1 x0 x0 x2)).trans ((e285 x0 x2 x3) : (d1 x0 x0 x2) = (i1 x0 x0 x3)))
  have e315 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 x0 x1 x2) x3 x0) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x3 x0)) (e291 x0 x1 x2 x0)) : (d1 (d1 x0 x1 x2) x3 x0) = (d1 (i1 x0 x0 x0) x3 x0)).trans ((e98 x0 x0 x0 x3) : (d1 (i1 x0 x0 x0) x3 x0) = x0))
  have e382 : ∀ (x0 x1 x2 : M), (d3 (d2 (d1 x0 x1 x2) x0) x0) = x0 := fun x0 x1 x2 => ((((e96 (d1 x0 x1 x2) x0).symm : (d3 (d2 (d1 x0 x1 x2) x0) x0) = (d2 (d3 (d1 x0 x1 x2) x0) x0)).trans ((congrArg (fun (h : M) => (d2 (d3 (d1 x0 x1 x2) x0) h)) (e315 x0 x1 x2 x0).symm) : (d2 (d3 (d1 x0 x1 x2) x0) x0) = (d2 (d3 (d1 x0 x1 x2) x0) (d1 (d1 x0 x1 x2) x0 x0)))).trans ((e106 (d1 x0 x1 x2) x0 x0) : (d2 (d3 (d1 x0 x1 x2) x0) (d1 (d1 x0 x1 x2) x0 x0)) = x0))
  have e677 : ∀ (x0 x1 : M), (d3 (op x0 (op x1 x1)) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x1)) (e21 x1 (op x0 (op x1 x1))).symm) : (d3 (op x0 (op x1 x1)) x1) = (d3 (d2 (op x1 (op x0 (op x1 x1))) x1) x1)).trans ((congrArg (fun (h : M) => (d3 (d2 h x1) x1)) (e34 x1 x0 x0).symm) : (d3 (d2 (op x1 (op x0 (op x1 x1))) x1) x1) = (d3 (d2 (d1 x1 x0 (d2 x0 x0)) x1) x1))).trans ((e382 x1 x0 (d2 x0 x0)) : (d3 (d2 (d1 x1 x0 (d2 x0 x0)) x1) x1) = x1))
  have e683 : ∀ (x0 x1 : M), (d3 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e130 (op x1 x1) x0).symm) : (d3 x0 x1) = (d3 (op (d4 (op x1 x1) x0) (op x1 x1)) x1)).trans ((e677 (d4 (op x1 x1) x0) x1) : (d3 (op (d4 (op x1 x1) x0) (op x1 x1)) x1) = x1))
  have e689 : ∀ (x0 : M), (d4 x0 x0) = x0 := fun x0 => (((e683 x0 (d4 x0 x0)).symm : (d4 x0 x0) = (d3 x0 (d4 x0 x0))).trans ((e165 x0) : (d3 x0 (d4 x0 x0)) = x0))
  have e691 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e689 x0).symm) : (op x0 x0) = (op (d4 x0 x0) x0)).trans ((e130 x0 x0) : (op (d4 x0 x0) x0) = x0))
  have e702 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => ((((e42 x1 x0).symm : (d2 x0 x1) = (op x1 (d3 x0 x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e683 x0 x1)) : (op x1 (d3 x0 x1)) = (op x1 x1))).trans ((e691 x1) : (op x1 x1) = x1))
  have e703 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e691 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op x0 h)) (e702 x1 x0).symm) : (op x0 x0) = (op x0 (d2 x1 x0)))).trans ((e20 x0 x1) : (op x0 (d2 x1 x0)) = x1))
  intro ua ub
  exact (e703 ua ua).symm.trans (e703 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x1) (op x0 x0))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
