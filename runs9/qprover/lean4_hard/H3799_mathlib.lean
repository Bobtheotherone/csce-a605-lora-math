import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x1) (op x1 x0))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x1) (op x1 x0))) x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c911 c910) (op c910 c900))) = (op c901 (op (op c911 c910) (op c910 c901))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x0 x1))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x0 x1))) x0))) = x1)
    have s2_4 : (op c900 (op (op c911 c910) (op c910 c900))) = (op c901 (op (op c911 c910) (op c910 c901))) := (hyp : (op c900 (op (op c911 c910) (op c910 c900))) = (op c901 (op (op c911 c910) (op c910 c901))))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op c910 (op (op c900 (op (op c911 c910) (op c910 c900))) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h c910)))) s2_4) : (op c910 (op c910 (op (op c900 (op (op c911 c910) (op c910 c900))) c910))) = (op c910 (op c910 (op (op c901 (op (op c911 c910) (op c910 c901))) c910))))).trans ((s2_3 c910 c901 c911) : (op c910 (op c910 (op (op c901 (op (op c911 c910) (op c910 c901))) c910))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op x2 x1) (op x1 (i1 x3 x1 x2)))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x2 x1) (op x1 x0)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x2 x1) (op x1 x0)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x2 x1) (op x1 x0))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op x2 x1) (op x1 x0))) x1 x2) x0 (e2 x1 x2 (op x0 (op (op x2 x1) (op x1 x0))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x0 x1))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x0 x1))) x0))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op x1 x2) (op x2 x0))) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op (op x1 x2) (op x2 x0))) x2 x1) = x0)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) (op x2 x0))) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) (op x2 x0))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op x2 x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x1 x2) (op x2 x0))) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op x0 (op (op x1 x2) (op x2 x0))) x2 x1)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op (op x1 x2) (op x2 x0))) x2 x1) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e9 x1 x2 x0).symm) : (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x0 x1))) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op x1 (op (op x2 x0) (op x0 x1))) x0))) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x2 x0) x0)), (e17 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x2 x0) x0)) x3 (e17 x0 (op x0 x3) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x0 x1) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x0 x1) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e17 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0))).trans ((e18 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) (op x0 x1) x0) x0)) = x1))
  have e24 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op x0 x3)) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e17 x0 h x2)⟩) (op (d1 (op x0 (op x0 x3)) x2 x0) x0) x3 (e17 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => ((e25 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d3 x0 x1))
  have e27 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e25 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x1 x0) x0)))).trans ((e17 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1 x0) x0))) = x1))
  have e28 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e25 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0)).trans ((e24 x0 (op x0 (op x0 x1)) x1) : (op (d1 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x0) x0) = x1))
  have e29 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1)
  have e30 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 (op x3 x0))) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d1 h x2 x0), (e17 x0 h x2)⟩) (d1 (op x0 (op x0 (op x3 x0))) x2 x0) x3 (e17 x0 (op x0 (op x0 (op x3 x0))) x2)
  have e31 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1 := fun x0 x1 x2 => ((e30 x0 x2 x1) : (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1)
  have e50 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d3 x0 x2) := fun x0 x1 x2 => (((e28 x2 (op (d1 x0 x1 x2) x2)).symm : (op (d1 x0 x1 x2) x2) = (d3 (op x2 (op x2 (op (d1 x0 x1 x2) x2))) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e17 x2 x0 x1)) : (d3 (op x2 (op x2 (op (d1 x0 x1 x2) x2))) x2) = (d3 x0 x2)))
  have e52 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 h) x0)) (e21 x0 x1).symm) : (d3 (op x0 x1) x0) = (d3 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((e28 x0 (d2 x1 x0)) : (d3 (op x0 (op x0 (d2 x1 x0))) x0) = (d2 x1 x0)))
  have e78 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 (op x1 x0)) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 (op x1 x0)) x2 x1))) (e29 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 (op x1 x0)) x2 x1)) = (d2 (op (d1 (op x1 (op x1 x0)) x2 x1) x1) (d1 (op x1 (op x1 x0)) x2 x1))).trans ((e22 (d1 (op x1 (op x1 x0)) x2 x1) x1) : (d2 (op (d1 (op x1 (op x1 x0)) x2 x1) x1) (d1 (op x1 (op x1 x0)) x2 x1)) = x1))
  have e85 : ∀ (x0 x1 x2 : M), (d1 (d1 (op x0 x1) x0 x1) x2 (op x0 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2 (op x0 x1))) (e9 (op x0 x1) x0 x1).symm) : (d1 (d1 (op x0 x1) x0 x1) x2 (op x0 x1)) = (d1 (op (op x0 x1) (op (op x0 x1) (op x1 (op x0 x1)))) x2 (op x0 x1))).trans ((e31 (op x0 x1) x1 x2) : (d1 (op (op x0 x1) (op (op x0 x1) (op x1 (op x0 x1)))) x2 (op x0 x1)) = x1))
  have e87 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op x2 (op (d1 x0 x3 x2) x2))) x1 x2)).trans ((e31 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op x2 (op (d1 x0 x3 x2) x2))) x1 x2) = (d1 x0 x3 x2)))
  have e91 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((((e31 x1 (d1 x0 x0 x1) x2).symm : (d1 x0 x0 x1) = (d1 (op x1 (op x1 (op (d1 x0 x0 x1) x1))) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (op x1 (op x1 h)) x2 x1)) (e26 x0 x1)) : (d1 (op x1 (op x1 (op (d1 x0 x0 x1) x1))) x2 x1) = (d1 (op x1 (op x1 (d3 x0 x1))) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e27 x1 x0)) : (d1 (op x1 (op x1 (d3 x0 x1))) x2 x1) = (d1 x0 x2 x1)))
  have e106 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2 x3)) (e87 x0 x3 x2 x1).symm) : (i1 (d1 x0 x1 x2) x2 x3) = (i1 (d1 x0 x3 x2) x2 x3)).trans ((e10 x0 x3 x2) : (i1 (d1 x0 x3 x2) x2 x3) = x0))
  have e116 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (d1 x0 x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x2 x1))) (e50 x0 x2 x1).symm) : (d2 (d3 x0 x1) (d1 x0 x2 x1)) = (d2 (op (d1 x0 x2 x1) x1) (d1 x0 x2 x1))).trans ((e22 (d1 x0 x2 x1) x1) : (d2 (op (d1 x0 x2 x1) x1) (d1 x0 x2 x1)) = x1))
  have e131 : ∀ (x0 x2 x3 : M), (d1 (op (d2 x0 x3) (op (d2 x0 x3) x0)) x2 (d2 x0 x3)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op h (op h x0)) x2 h), (e78 x0 h x2)⟩) (d1 (op (d2 x0 x3) (op (d2 x0 x3) x0)) x2 (d2 x0 x3)) x3 (e78 x0 (d2 x0 x3) x2)
  obtain ⟨d4, e132⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op x0 (op x0 x1)) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 (op x0 x1)) x0 x0), fun x0 x1 => rfl⟩
  have e134 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e132 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1))).trans ((e78 x0 x1 x1) : (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1)) = x1))
  have e135 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e132 (d2 x0 x1) x0) : (d4 (d2 x0 x1) x0) = (d1 (op (d2 x0 x1) (op (d2 x0 x1) x0)) (d2 x0 x1) (d2 x0 x1))).trans ((e131 x0 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) (op (d2 x0 x1) x0)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e141 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e134 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (d2 x1 (d4 x0 x1)))).trans ((e21 (d4 x0 x1) x1) : (op (d4 x0 x1) (d2 x1 (d4 x0 x1))) = x1))
  have e144 : ∀ (x0 x1 : M), (d4 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (op x1 x0))) (e22 x1 x0).symm) : (d4 x0 (op x1 x0)) = (d4 (d2 (op x1 x0) x1) (op x1 x0))).trans ((e135 (op x1 x0) x1) : (d4 (d2 (op x1 x0) x1) (op x1 x0)) = x1))
  have e146 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 x2 (d3 x0 x2)) := fun x0 x1 x2 => (((e135 (d3 x0 x2) (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d4 (d2 (d3 x0 x2) (d1 x0 x1 x2)) (d3 x0 x2))).trans ((congrArg (fun (h : M) => (d4 h (d3 x0 x2))) (e116 x0 x2 x1)) : (d4 (d2 (d3 x0 x2) (d1 x0 x1 x2)) (d3 x0 x2)) = (d4 x2 (d3 x0 x2))))
  have e169 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2 x0) = (d4 x0 (d2 x1 x0)) := fun x0 x1 x2 => (((e146 (op x0 x1) x2 x0) : (d1 (op x0 x1) x2 x0) = (d4 x0 (d3 (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (d4 x0 h)) (e52 x0 x1)) : (d4 x0 (d3 (op x0 x1) x0)) = (d4 x0 (d2 x1 x0))))
  have e225 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) x2 x0) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d1 (d1 x0 x0 x1) x2 h)) (e141 x1 x0).symm) : (d1 (d1 x0 x0 x1) x2 x0) = (d1 (d1 x0 x0 x1) x2 (op (d4 x1 x0) x1))).trans ((congrArg (fun (h : M) => (d1 h x2 (op (d4 x1 x0) x1))) (e91 x0 x1 (d4 x1 x0))) : (d1 (d1 x0 x0 x1) x2 (op (d4 x1 x0) x1)) = (d1 (d1 x0 (d4 x1 x0) x1) x2 (op (d4 x1 x0) x1)))).trans ((congrArg (fun (h : M) => (d1 (d1 h (d4 x1 x0) x1) x2 (op (d4 x1 x0) x1))) (e141 x1 x0).symm) : (d1 (d1 x0 (d4 x1 x0) x1) x2 (op (d4 x1 x0) x1)) = (d1 (d1 (op (d4 x1 x0) x1) (d4 x1 x0) x1) x2 (op (d4 x1 x0) x1)))).trans ((e85 (d4 x1 x0) x1 x2) : (d1 (d1 (op (d4 x1 x0) x1) (d4 x1 x0) x1) x2 (op (d4 x1 x0) x1)) = x1))
  have e228 : ∀ (x0 x2 x3 : M), (d1 x0 x0 (d1 x3 x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h x2 x0)) (fun (h : M) => ⟨(d1 x0 x0 h), (e225 x0 h x2)⟩) (d1 x0 x0 (d1 x3 x2 x0)) x3 (e225 x0 (d1 x3 x2 x0) x2)
  have e229 : ∀ (x0 x1 x2 : M), (d1 x0 x0 (d1 x1 x2 x0)) = x1 := fun x0 x1 x2 => ((e228 x0 x2 x1) : (d1 x0 x0 (d1 x1 x2 x0)) = x1)
  have e231 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (i1 x1 x0 x2) := fun x0 x1 x2 => (((e106 (d1 x0 x0 x1) x0 x0 x2).symm : (d1 x0 x0 x1) = (i1 (d1 (d1 x0 x0 x1) x0 x0) x0 x2)).trans ((congrArg (fun (h : M) => (i1 h x0 x2)) (e225 x0 x1 x0)) : (i1 (d1 (d1 x0 x0 x1) x0 x0) x0 x2) = (i1 x1 x0 x2)))
  have e243 : ∀ (x0 x1 x2 x3 : M), (i1 x0 (d1 x0 x1 x2) x3) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (d1 x0 x1 x2) x3)) (e229 x2 x0 x1).symm) : (i1 x0 (d1 x0 x1 x2) x3) = (i1 (d1 x2 x2 (d1 x0 x1 x2)) (d1 x0 x1 x2) x3)).trans ((e106 x2 x2 (d1 x0 x1 x2) x3) : (i1 (d1 x2 x2 (d1 x0 x1 x2)) (d1 x0 x1 x2) x3) = x2))
  have e265 : ∀ (x0 x1 x2 : M), (i1 x0 (op x0 x1) x2) = (d4 x0 (d2 x1 x0)) := fun x0 x1 x2 => (((e231 (op x0 x1) x0 x2).symm : (i1 x0 (op x0 x1) x2) = (d1 (op x0 x1) (op x0 x1) x0)).trans ((e169 x0 x1 (op x0 x1)) : (d1 (op x0 x1) (op x0 x1) x0) = (d4 x0 (d2 x1 x0))))
  have e407 : ∀ (x0 x1 x2 : M), (d4 x0 (d2 (op (op x1 x2) (op x2 x0)) x0)) = x2 := fun x0 x1 x2 => ((((e265 x0 (op (op x1 x2) (op x2 x0)) x0).symm : (d4 x0 (d2 (op (op x1 x2) (op x2 x0)) x0)) = (i1 x0 (op x0 (op (op x1 x2) (op x2 x0))) x0)).trans ((congrArg (fun (h : M) => (i1 x0 h x0)) (e9 x0 x1 x2)) : (i1 x0 (op x0 (op (op x1 x2) (op x2 x0))) x0) = (i1 x0 (d1 x0 x1 x2) x0))).trans ((e243 x0 x1 x2 x0) : (i1 x0 (d1 x0 x1 x2) x0) = x2))
  have e602 : ∀ (x0 x1 x3 : M), (d2 (op (op x1 (d4 x0 x3)) (op (d4 x0 x3) x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d2 (op (op x1 h) (op h x0)) x0), (e407 x0 x1 h)⟩) (d2 (op (op x1 (d4 x0 x3)) (op (d4 x0 x3) x0)) x0) x3 (e407 x0 x1 (d4 x0 x3))
  obtain ⟨d5, e603⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d2 (op (op x0 x0) (op x0 x1)) x1) := ⟨fun x0 x1 => (d2 (op (op x0 x0) (op x0 x1)) x1), fun x0 x1 => rfl⟩
  have e605 : ∀ (x0 x1 : M), (d4 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e603 x1 x0)) : (d4 x0 (d5 x1 x0)) = (d4 x0 (d2 (op (op x1 x1) (op x1 x0)) x0))).trans ((e407 x0 x1 x1) : (d4 x0 (d2 (op (op x1 x1) (op x1 x0)) x0)) = x1))
  have e607 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 (d4 x1 x2)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op (op x0 (d4 x1 x2)) h) x1)) (e141 x1 x2).symm) : (d2 (op (op x0 (d4 x1 x2)) x2) x1) = (d2 (op (op x0 (d4 x1 x2)) (op (d4 x1 x2) x1)) x1)).trans ((e602 x1 x0 x2) : (d2 (op (op x0 (d4 x1 x2)) (op (d4 x1 x2) x1)) x1) = x2))
  have e644 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e605 x1 x0).symm) : (op x0 x1) = (op (d4 x1 (d5 x0 x1)) x1)).trans ((e141 x1 (d5 x0 x1)) : (op (d4 x1 (d5 x0 x1)) x1) = (d5 x0 x1)))
  have e752 : ∀ (x0 x1 x2 : M), (op x0 (d4 x1 x2)) = x1 := fun x0 x1 x2 => ((((e144 x2 (op x0 (d4 x1 x2))).symm : (op x0 (d4 x1 x2)) = (d4 x2 (op (op x0 (d4 x1 x2)) x2))).trans ((congrArg (fun (h : M) => (d4 h (op (op x0 (d4 x1 x2)) x2))) (e607 x0 x1 x2).symm) : (d4 x2 (op (op x0 (d4 x1 x2)) x2)) = (d4 (d2 (op (op x0 (d4 x1 x2)) x2) x1) (op (op x0 (d4 x1 x2)) x2)))).trans ((e135 (op (op x0 (d4 x1 x2)) x2) x1) : (d4 (d2 (op (op x0 (d4 x1 x2)) x2) x1) (op (op x0 (d4 x1 x2)) x2)) = x1))
  have e788 : ∀ (x0 x1 x2 : M), (d5 x0 (d4 x1 x2)) = x1 := fun x0 x1 x2 => (((e644 x0 (d4 x1 x2)).symm : (d5 x0 (d4 x1 x2)) = (op x0 (d4 x1 x2))).trans ((e752 x0 x1 x2) : (op x0 (d4 x1 x2)) = x1))
  have e798 : ∀ (x0 x1 x2 : M), (d5 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 x0 h)) (e605 x2 x1).symm) : (d5 x0 x1) = (d5 x0 (d4 x2 (d5 x1 x2)))).trans ((e788 x0 x2 (d5 x1 x2)) : (d5 x0 (d4 x2 (d5 x1 x2))) = x2))
  intro ua ub
  exact (e798 ua ua ua).symm.trans (e798 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x1) (op x1 x0))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
