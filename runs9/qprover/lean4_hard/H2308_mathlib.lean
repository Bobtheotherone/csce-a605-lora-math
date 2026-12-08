import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0)) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op (op c900 c910) c900) (op c910 (op c911 c910))) c900) = (op (op (op (op c901 c910) c901) (op c910 (op c911 c910))) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x1 x0) x1) (op x0 (op x2 x0))) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op (op x1 x0) x1) (op x0 (op x2 x0))) x1)) x0) = x1)
    have s2_4 : (op (op (op (op c900 c910) c900) (op c910 (op c911 c910))) c900) = (op (op (op (op c901 c910) c901) (op c910 (op c911 c910))) c901) := (hyp : (op (op (op (op c900 c910) c900) (op c910 (op c911 c910))) c900) = (op (op (op (op c901 c910) c901) (op c910 (op c911 c910))) c901))
    have s2_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x1 x0) x1) (op x0 x2)) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op (op (op x1 x0) x1) (op x0 h)) x1)) x0)) (s2_3 x0 x2 x0).symm) : (op (op x0 (op (op (op (op x1 x0) x1) (op x0 x2)) x1)) x0) = (op (op x0 (op (op (op (op x1 x0) x1) (op x0 (op (op x0 (op (op (op (op x2 x0) x2) (op x0 (op x0 x0))) x2)) x0))) x1)) x0)).trans ((s2_3 x0 x1 (op x0 (op (op (op (op x2 x0) x2) (op x0 (op x0 x0))) x2))) : (op (op x0 (op (op (op (op x1 x0) x1) (op x0 (op (op x0 (op (op (op (op x2 x0) x2) (op x0 (op x0 x0))) x2)) x0))) x1)) x0) = x1))
    have s2_7 : c900 = c901 := ((((s2_5 c910 c900 (op c911 c910)).symm : c900 = (op (op c910 (op (op (op (op c900 c910) c900) (op c910 (op c911 c910))) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op c910 h) c910)) s2_4) : (op (op c910 (op (op (op (op c900 c910) c900) (op c910 (op c911 c910))) c900)) c910) = (op (op c910 (op (op (op (op c901 c910) c901) (op c910 (op c911 c910))) c901)) c910))).trans ((s2_5 c910 c901 (op c911 c910)) : (op (op c910 (op (op (op (op c901 c910) c901) (op c910 (op c911 c910))) c901)) c910) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op (op (i1 x3 x1 x2) x1) (i1 x3 x1 x2)) (op x1 (op x2 x1))) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0) x1 x2) x0 (e2 x1 x2 (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x1 x0) x1) (op x0 (op x2 x0))) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op (op x1 x0) x1) (op x0 (op x2 x0))) x1)) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0) x1 x2) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (op (op (op (i1 x3 x1 x2) x1) (i1 x3 x1 x2)) (op x1 (op x2 x1))) (i1 x3 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x1 x2)) (fun (h : M) => ⟨(op (op (op (op h x1) h) (op x1 (op x2 x1))) h), (e6 h x1 x2)⟩) (op (op (op (op (i1 x3 x1 x2) x1) (i1 x3 x1 x2)) (op x1 (op x2 x1))) (i1 x3 x1 x2)) x3 (e6 (i1 x3 x1 x2) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0) := ⟨fun x0 x1 x2 => (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0) = (d1 x0 x1 x2))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op (op (op (i1 x0 x1 x2) x1) (i1 x0 x1 x2)) (op x1 (op x2 x1))) (i1 x0 x1 x2))).trans ((e7 x1 x2 x0) : (op (op (op (op (i1 x0 x1 x2) x1) (i1 x0 x1 x2)) (op x1 (op x2 x1))) (i1 x0 x1 x2)) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e9 x1 x0 x2).symm) : (op (op x0 (d1 x1 x0 x2)) x0) = (op (op x0 (op (op (op (op x1 x0) x1) (op x0 (op x2 x0))) x1)) x0)).trans ((e4 x0 x1 x2) : (op (op x0 (op (op (op (op x1 x0) x1) (op x0 (op x2 x0))) x1)) x0) = x1))
  have e16 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e15 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x0 x2)) x3 (e15 x0 (op x3 x0) x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e17 x1 x0).symm : (op x0 (d1 x1 x0 x1)) = (d2 x1 x0))
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x1 (d1 x0 x1 x0)) x1)).trans ((e15 x1 x0 x0) : (op (op x1 (d1 x0 x1 x0)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e16 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e21 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e16 x0 x2 x1) : (op x0 (d1 (op x1 x0) x0 x2)) = x1)
  have e22 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e15 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x0 x2) x3 (e15 x0 (op (op x0 x3) x0) x2)
  have e23 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e22 x0 x2 x1) : (d1 (op (op x0 x1) x0) x0 x2) = x1)
  have e24 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op (op x1 x0) x1) := fun x0 x1 x2 => (((e15 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op (op x1 (d1 (i1 x0 x1 x2) x1 x2)) x1)).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e11 x0 x1 x2)) : (op (op x1 (d1 (i1 x0 x1 x2) x1 x2)) x1) = (op (op x1 x0) x1)))
  have e36 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1 x0))) (e18 x1 x0).symm) : (d2 (d2 x0 x1) (d1 x0 x1 x0)) = (d2 (op x1 (d1 x0 x1 x0)) (d1 x0 x1 x0))).trans ((e20 x1 (d1 x0 x1 x0)) : (d2 (op x1 (d1 x0 x1 x0)) (d1 x0 x1 x0)) = x1))
  have e42 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x1 x2))) (e21 x1 x0 x2).symm) : (d2 x0 (d1 (op x0 x1) x1 x2)) = (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2))).trans ((e20 x1 (d1 (op x0 x1) x1 x2)) : (d2 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2)) = x1))
  have e46 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e15 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2)).trans ((e23 x1 (d1 x0 x1 x3) x2) : (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e60 : ∀ (x0 x1 x2 x3 : M), (op (op (i1 x0 x1 x2) (op x0 (op x3 x0))) x1) = (d1 x1 x0 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op x0 (op x3 x0))) x1)) (e24 x0 x1 x2)) : (op (op (i1 x0 x1 x2) (op x0 (op x3 x0))) x1) = (op (op (op (op x1 x0) x1) (op x0 (op x3 x0))) x1)).trans ((e9 x1 x0 x3) : (op (op (op (op x1 x0) x1) (op x0 (op x3 x0))) x1) = (d1 x1 x0 x3)))
  have e72 : ∀ (x0 x2 x3 : M), (d1 (op x0 (d2 x0 x3)) (d2 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op x0 h) h x2), (e42 x0 h x2)⟩) (d1 (op x0 (d2 x0 x3)) (d2 x0 x3) x2) x3 (e42 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e73⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e74 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1 x1) = (d3 x1 x0) := fun x0 x1 => ((e73 x1 x0).symm : (d1 (op x0 x1) x1 x1) = (d3 x1 x0))
  have e75 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e73 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 x1) x1 x1))).trans ((e42 x0 x1 x1) : (d2 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e76 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e73 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e72 x0 (d2 x0 x1) x1) : (d1 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e81 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e75 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e19 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e85 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((e76 (d2 x0 x1) (d1 x0 x1 x0)).symm : (d1 x0 x1 x0) = (d3 (d2 (d2 x0 x1) (d1 x0 x1 x0)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e36 x0 x1)) : (d3 (d2 (d2 x0 x1) (d1 x0 x1 x0)) (d2 x0 x1)) = (d3 x1 (d2 x0 x1))))
  have e88 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((e74 (d2 x1 x0) x0).symm : (d3 x0 (d2 x1 x0)) = (d1 (op (d2 x1 x0) x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e19 x1 x0)) : (d1 (op (d2 x1 x0) x0) x0 x0) = (d1 x1 x0 x0)))
  have e106 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d1 x0 x1 x1) := fun x0 x1 => (((e85 x0 x1) : (d1 x0 x1 x0) = (d3 x1 (d2 x0 x1))).trans ((e88 x1 x0) : (d3 x1 (d2 x0 x1)) = (d1 x0 x1 x1)))
  have e107 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e106 x0 x1).symm : (d1 x0 x1 x1) = (d1 x0 x1 x0)).trans ((e46 x0 x1 x0 x2) : (d1 x0 x1 x0) = (d1 x0 x1 x2)))
  have e358 : ∀ (x0 x1 x2 x3 : M), (op (op (i1 x0 x1 x2) (op x0 x3)) x1) = (d1 x1 x0 x0) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (i1 x0 x1 x2) (op x0 h)) x1)) (e19 x3 x0).symm) : (op (op (i1 x0 x1 x2) (op x0 x3)) x1) = (op (op (i1 x0 x1 x2) (op x0 (op (d2 x3 x0) x0))) x1)).trans ((e60 x0 x1 x2 (d2 x3 x0)) : (op (op (i1 x0 x1 x2) (op x0 (op (d2 x3 x0) x0))) x1) = (d1 x1 x0 (d2 x3 x0)))).trans ((e107 x1 x0 (d2 x3 x0)).symm : (d1 x1 x0 (d2 x3 x0)) = (d1 x1 x0 x0)))
  have e386 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x1) = (op (op (i1 x1 x0 x2) x3) x0) := fun x0 x1 x2 x3 => (((e358 x1 x0 x2 (d3 x1 x3)).symm : (d1 x0 x1 x1) = (op (op (i1 x1 x0 x2) (op x1 (d3 x1 x3))) x0)).trans ((congrArg (fun (h : M) => (op (op (i1 x1 x0 x2) h) x0)) (e81 x1 x3)) : (op (op (i1 x1 x0 x2) (op x1 (d3 x1 x3))) x0) = (op (op (i1 x1 x0 x2) x3) x0)))
  have e423 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x1 x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e81 (i1 x2 x1 x0) x0).symm) : (op x0 x1) = (op (op (i1 x2 x1 x0) (d3 (i1 x2 x1 x0) x0)) x1)).trans ((e386 x1 x2 x0 (d3 (i1 x2 x1 x0) x0)).symm : (op (op (i1 x2 x1 x0) (d3 (i1 x2 x1 x0) x0)) x1) = (d1 x1 x2 x2)))
  have e467 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = x2 := fun x0 x1 x2 => (((e423 (d2 x2 x0) x0 x1).symm : (d1 x0 x1 x1) = (op (d2 x2 x0) x0)).trans ((e19 x2 x0) : (op (d2 x2 x0) x0) = x2))
  intro ua ub
  exact (e467 ua ua ua).symm.trans (e467 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x0 x1) x0) (op x1 (op x2 x1))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
