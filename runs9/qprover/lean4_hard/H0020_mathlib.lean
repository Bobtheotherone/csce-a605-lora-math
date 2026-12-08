import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) x1) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c910 (op c911 c900))) c900) = (op (op c910 (op c910 (op c911 c901))) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x0 (op x1 x2))) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x0 (op x1 x2))) x2) x0) x0) x0) = x2)
    have s2_4 : (op (op c910 (op c910 (op c911 c900))) c900) = (op (op c910 (op c910 (op c911 c901))) c901) := (hyp : (op (op c910 (op c910 (op c911 c900))) c900) = (op (op c910 (op c910 (op c911 c901))) c901))
    have s2_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 (op x0 h)) x2) x0) x0) x0)) (s2_3 x2 x0 x1).symm) : (op (op (op (op (op x0 (op x0 x1)) x2) x0) x0) x0) = (op (op (op (op (op x0 (op x0 (op (op (op (op (op x2 (op x2 (op x0 x1))) x1) x2) x2) x2))) x2) x0) x0) x0)).trans ((s2_3 x0 (op (op (op (op x2 (op x2 (op x0 x1))) x1) x2) x2) x2) : (op (op (op (op (op x0 (op x0 (op (op (op (op (op x2 (op x2 (op x0 x1))) x1) x2) x2) x2))) x2) x0) x0) x0) = x2))
    have s2_6 : c900 = c901 := ((((s2_5 c910 (op c911 c900) c900).symm : c900 = (op (op (op (op (op c910 (op c910 (op c911 c900))) c900) c910) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op h c910) c910) c910)) s2_4) : (op (op (op (op (op c910 (op c910 (op c911 c900))) c900) c910) c910) c910) = (op (op (op (op (op c910 (op c910 (op c911 c901))) c901) c910) c910) c910))).trans ((s2_5 c910 (op c911 c901) c901) : (op (op (op (op (op c910 (op c910 (op c911 c901))) c901) c910) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x1 (op x2 (i1 x3 x1 x2)))) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 (op x2 x0))) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 (op x2 x0))) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op x1 (op x2 x0))) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op x1 (op x2 x0))) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 (op x1 (op x2 x0))) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x0 (op x1 x2))) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x0 (op x1 x2))) x2) x0) x0) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x0 (op x1 x2))) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op x0 (op x0 (op x1 x2))) x2) x0 x1) = x2)
  have e7 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 (op x1 (i1 x3 x0 x1)))) (i1 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x0 x1)) (fun (h : M) => ⟨(op (op x0 (op x0 (op x1 h))) h), (e6 x0 x1 h)⟩) (op (op x0 (op x0 (op x1 (i1 x3 x0 x1)))) (i1 x3 x0 x1)) x3 (e6 x0 x1 (i1 x3 x0 x1))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x1 (op x2 x0))) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 (op x2 x0))) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x1 x2))) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op x0 (op x0 (op x1 x2))) x2) = (d1 x2 x0 x1))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 (op x1 (op x2 x0))) x0) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op x1 (op x1 (op x2 x0))) x0) x1 x2) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = (op (op x1 (op x1 (op x2 (i1 x0 x1 x2)))) (i1 x0 x1 x2))).trans ((e7 x1 x2 x0) : (op (op x1 (op x1 (op x2 (i1 x0 x1 x2)))) (i1 x0 x1 x2)) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1 x2) x1) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (e9 x1 x2 x0).symm) : (op (op (op (d1 x0 x1 x2) x1) x1) x1) = (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) x1) x1) x1)).trans ((e4 x1 x2 x0) : (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) x1) x1) x1) = x0))
  have e17 : ∀ (x1 x2 x3 : M), (op (op (d1 (op x3 x1) x1 x2) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (d1 h x1 x2) x1) x1), (e16 h x1 x2)⟩) (op (op (d1 (op x3 x1) x1 x2) x1) x1) x3 (e16 (op x3 x1) x1 x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e18 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (d1 x0 x1 x0) x1) x1) x1)).trans ((e16 x0 x1 x0) : (op (op (op (d1 x0 x1 x0) x1) x1) x1) = x0))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e18 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (d1 (op x0 x1) x1 (op x0 x1)) x1) x1)).trans ((e17 x1 (op x0 x1) x0) : (op (op (d1 (op x0 x1) x1 (op x0 x1)) x1) x1) = x0))
  have e22 : ∀ (x0 x1 x2 : M), (op (op (d1 (op x0 x1) x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((e17 x1 x2 x0) : (op (op (d1 (op x0 x1) x1 x2) x1) x1) = x0)
  have e23 : ∀ (x1 x2 x3 : M), (op (d1 (op (op x3 x1) x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e16 h x1 x2)⟩) (op (d1 (op (op x3 x1) x1) x1 x2) x1) x3 (e16 (op (op x3 x1) x1) x1 x2)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d3 x0 x1) := fun x0 x1 => ((e24 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d3 x0 x1))
  have e26 : ∀ (x0 x1 : M), (op (op (d3 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e24 x0 x1)) : (op (op (d3 x0 x1) x1) x1) = (op (op (op (d1 x0 x1 x0) x1) x1) x1)).trans ((e16 x0 x1 x0) : (op (op (op (d1 x0 x1 x0) x1) x1) x1) = x0))
  have e27 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e24 (op (op x0 x1) x1) x1) : (d3 (op (op x0 x1) x1) x1) = (op (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1)) x1)).trans ((e23 x1 (op (op x0 x1) x1) x0) : (op (d1 (op (op x0 x1) x1) x1 (op (op x0 x1) x1)) x1) = x0))
  have e29 : ∀ (x1 x2 x3 : M), (d1 (op (op (op x3 x1) x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op (op h x1) x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e16 h x1 x2)⟩) (d1 (op (op (op x3 x1) x1) x1) x1 x2) x3 (e16 (op (op (op x3 x1) x1) x1) x1 x2)
  have e30 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e29 x1 x2 x0) : (d1 (op (op (op x0 x1) x1) x1) x1 x2) = x0)
  have e36 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d2 x2 x0)) = (op (op x1 (op x1 x2)) x0) := fun x0 x1 x2 => (((e9 x1 (d2 x2 x0) x0).symm : (d1 x0 x1 (d2 x2 x0)) = (op (op x1 (op x1 (op (d2 x2 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 h)) x0)) (e20 x2 x0)) : (op (op x1 (op x1 (op (d2 x2 x0) x0))) x0) = (op (op x1 (op x1 x2)) x0)))
  have e45 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((e21 (op (d3 x0 x1) x1) x1).symm : (op (d3 x0 x1) x1) = (d2 (op (op (d3 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e26 x0 x1)) : (d2 (op (op (d3 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e50 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e20 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d2 x0 x1) x1) x1) x1)).trans ((e27 (d2 x0 x1) x1) : (d3 (op (op (d2 x0 x1) x1) x1) x1) = (d2 x0 x1)))
  have e67 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x1 x2) = (d3 x0 x1) := fun x0 x1 x2 => (((e27 (d1 (op x0 x1) x1 x2) x1).symm : (d1 (op x0 x1) x1 x2) = (d3 (op (op (d1 (op x0 x1) x1 x2) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e22 x0 x1 x2)) : (d3 (op (op (d1 (op x0 x1) x1 x2) x1) x1) x1) = (d3 x0 x1)))
  have e85 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (d1 x0 x1 x3) x1) x1) x1) x1 x2)).trans ((e30 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (op (d1 x0 x1 x3) x1) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e86 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e30 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d1 (op (op (op (d1 x0 x1 x0) x1) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op (op h x1) x1) x1 x2)) (e25 x0 x1)) : (d1 (op (op (op (d1 x0 x1 x0) x1) x1) x1) x1 x2) = (d1 (op (op (d3 x0 x1) x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e26 x0 x1)) : (d1 (op (op (d3 x0 x1) x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e97 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e85 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e98 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e85 (i1 x0 x1 x2) x1 x2 x3).symm : (d1 (i1 x0 x1 x2) x1 x3) = (d1 (i1 x0 x1 x2) x1 x2)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x1 x2) = x0))
  have e112 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d3 (d2 x0 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e20 x0 x1).symm) : (d1 x0 x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2)).trans ((e67 (d2 x0 x1) x1 x2) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d3 (d2 x0 x1) x1)))
  have e121 : ∀ (x0 x1 x2 : M), (d3 (d2 (i1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((e112 (i1 x0 x1 x2) x1 x0).symm : (d3 (d2 (i1 x0 x1 x2) x1) x1) = (d1 (i1 x0 x1 x2) x1 x0)).trans ((e98 x0 x1 x2 x0) : (d1 (i1 x0 x1 x2) x1 x0) = x0))
  have e129 : ∀ (x1 x2 x3 : M), (d2 (i1 (d3 x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(d2 (i1 h x1 x2) x1), (e121 h x1 x2)⟩) (d2 (i1 (d3 x3 x1) x1 x2) x1) x3 (e121 (d3 x3 x1) x1 x2)
  obtain ⟨d4, e130⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 (i1 x0 x1 x0) x1) := ⟨fun x0 x1 => (d2 (i1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e132 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e130 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (d2 (i1 x0 x1 x0) x1) x1)).trans ((e121 x0 x1 x0) : (d3 (d2 (i1 x0 x1 x0) x1) x1) = x0))
  have e133 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e130 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (d2 (i1 (d3 x0 x1) x1 (d3 x0 x1)) x1)).trans ((e129 x1 (d3 x0 x1) x0) : (d2 (i1 (d3 x0 x1) x1 (d3 x0 x1)) x1) = x0))
  have e138 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e45 (d4 x0 x1) x1).symm : (d2 (d4 x0 x1) x1) = (op (d3 (d4 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e132 x0 x1)) : (op (d3 (d4 x0 x1) x1) x1) = (op x0 x1)))
  have e143 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e50 x0 x1).symm) : (d4 (d2 x0 x1) x1) = (d4 (d3 (op x0 x1) x1) x1)).trans ((e133 (op x0 x1) x1) : (d4 (d3 (op x0 x1) x1) x1) = (op x0 x1)))
  have e150 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e138 x0 x1).symm) : (op (op x0 x1) x1) = (op (d2 (d4 x0 x1) x1) x1)).trans ((e20 (d4 x0 x1) x1) : (op (d2 (d4 x0 x1) x1) x1) = (d4 x0 x1)))
  have e239 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (op (op x1 (op x1 x2)) x0) := fun x0 x1 x2 => (((e86 x0 x1 (d2 x2 x0)) : (d1 x0 x1 x0) = (d1 x0 x1 (d2 x2 x0))).trans ((e36 x0 x1 x2) : (d1 x0 x1 (d2 x2 x0)) = (op (op x1 (op x1 x2)) x0)))
  have e244 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 (d1 x2 x0 x2) x2) := fun x0 x1 x2 => (((e21 (op x0 (op x0 x1)) x2).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e239 x2 x0 x1).symm) : (d2 (op (op x0 (op x0 x1)) x2) x2) = (d2 (d1 x2 x0 x2) x2)))
  have e248 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op x0 (op x0 x1)) x2) x0 x3) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x0 x3)) (e239 x2 x0 x1).symm) : (i1 (op (op x0 (op x0 x1)) x2) x0 x3) = (i1 (d1 x2 x0 x2) x0 x3)).trans ((e97 x2 x0 x2 x3) : (i1 (d1 x2 x0 x2) x0 x3) = x2))
  have e283 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 x1)) = (d2 x2 (i1 x2 x0 x3)) := fun x0 x1 x2 x3 => (((e244 x0 x1 (i1 x2 x0 x3)) : (op x0 (op x0 x1)) = (d2 (d1 (i1 x2 x0 x3) x0 (i1 x2 x0 x3)) (i1 x2 x0 x3))).trans ((congrArg (fun (h : M) => (d2 h (i1 x2 x0 x3))) (e98 x2 x0 x3 (i1 x2 x0 x3))) : (d2 (d1 (i1 x2 x0 x3) x0 (i1 x2 x0 x3)) (i1 x2 x0 x3)) = (d2 x2 (i1 x2 x0 x3))))
  have e437 : ∀ (x0 x1 x2 : M), (i1 (d4 x0 (op x0 x1)) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x0 x2)) (e150 x0 (op x0 x1)).symm) : (i1 (d4 x0 (op x0 x1)) x0 x2) = (i1 (op (op x0 (op x0 x1)) (op x0 x1)) x0 x2)).trans ((e248 x0 x1 (op x0 x1) x2) : (i1 (op (op x0 (op x0 x1)) (op x0 x1)) x0 x2) = (op x0 x1)))
  have e817 : ∀ (x0 x1 x2 : M), (i1 (d4 (d2 x0 x1) x0) (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 (d4 (d2 x0 x1) h) (d2 x0 x1) x2)) (e20 x0 x1).symm) : (i1 (d4 (d2 x0 x1) x0) (d2 x0 x1) x2) = (i1 (d4 (d2 x0 x1) (op (d2 x0 x1) x1)) (d2 x0 x1) x2)).trans ((e437 (d2 x0 x1) x1 x2) : (i1 (d4 (d2 x0 x1) (op (d2 x0 x1) x1)) (d2 x0 x1) x2) = (op (d2 x0 x1) x1))).trans ((e20 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e1069 : ∀ (x0 x1 : M), (i1 (op x0 x0) (d2 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 x0 x0) x1)) (e143 x0 x0).symm) : (i1 (op x0 x0) (d2 x0 x0) x1) = (i1 (d4 (d2 x0 x0) x0) (d2 x0 x0) x1)).trans ((e817 x0 x0 x1) : (i1 (d4 (d2 x0 x0) x0) (d2 x0 x0) x1) = x0))
  have e1103 : ∀ (x0 x1 : M), (op (d2 x0 x0) (op (d2 x0 x0) x1)) = x0 := fun x0 x1 => ((((e283 (d2 x0 x0) x1 (op x0 x0) x0) : (op (d2 x0 x0) (op (d2 x0 x0) x1)) = (d2 (op x0 x0) (i1 (op x0 x0) (d2 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d2 (op x0 x0) h)) (e1069 x0 x0)) : (d2 (op x0 x0) (i1 (op x0 x0) (d2 x0 x0) x0)) = (d2 (op x0 x0) x0))).trans ((e21 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e1114 : ∀ (x0 x1 : M), (d2 (d1 x0 (d2 x1 x1) x0) x0) = x1 := fun x0 x1 => (((e244 (d2 x1 x1) x0 x0).symm : (d2 (d1 x0 (d2 x1 x1) x0) x0) = (op (d2 x1 x1) (op (d2 x1 x1) x0))).trans ((e1103 x1 x0) : (op (d2 x1 x1) (op (d2 x1 x1) x0)) = x1))
  have e1120 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 x0 (d2 x1 x1) x2)) = x1 := fun x0 x1 x2 => (((e283 (d2 x1 x1) x0 x0 x2).symm : (d2 x0 (i1 x0 (d2 x1 x1) x2)) = (op (d2 x1 x1) (op (d2 x1 x1) x0))).trans ((e1103 x1 x0) : (op (d2 x1 x1) (op (d2 x1 x1) x0)) = x1))
  obtain ⟨d5, e1131⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x1 (d2 x0 x0) x1) := ⟨fun x0 x1 => (d1 x1 (d2 x0 x0) x1), fun x0 x1 => rfl⟩
  have e1133 : ∀ (x0 x1 : M), (d2 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e1131 x0 x1)) : (d2 (d5 x0 x1) x1) = (d2 (d1 x1 (d2 x0 x0) x1) x1)).trans ((e1114 x1 x0) : (d2 (d1 x1 (d2 x0 x0) x1) x1) = x0))
  have e1152 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e1133 x0 x1).symm) : (op x0 x1) = (op (d2 (d5 x0 x1) x1) x1)).trans ((e20 (d5 x0 x1) x1) : (op (d2 (d5 x0 x1) x1) x1) = (d5 x0 x1)))
  have e1286 : ∀ (x0 x1 x2 : M), (i1 (d4 x0 x1) x0 x2) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 (d4 x0 x1) h x2)) (e1120 x1 x0 x0).symm) : (i1 (d4 x0 x1) x0 x2) = (i1 (d4 x0 x1) (d2 x1 (i1 x1 (d2 x0 x0) x0)) x2)).trans ((congrArg (fun (h : M) => (i1 (d4 h x1) (d2 x1 (i1 x1 (d2 x0 x0) x0)) x2)) (e1120 x1 x0 x0).symm) : (i1 (d4 x0 x1) (d2 x1 (i1 x1 (d2 x0 x0) x0)) x2) = (i1 (d4 (d2 x1 (i1 x1 (d2 x0 x0) x0)) x1) (d2 x1 (i1 x1 (d2 x0 x0) x0)) x2))).trans ((e817 x1 (i1 x1 (d2 x0 x0) x0) x2) : (i1 (d4 (d2 x1 (i1 x1 (d2 x0 x0) x0)) x1) (d2 x1 (i1 x1 (d2 x0 x0) x0)) x2) = x1))
  have e1308 : ∀ (x0 x1 : M), (d5 (d2 x0 x0) x1) = x0 := fun x0 x1 => (((((e1152 (d2 x0 x0) x1).symm : (d5 (d2 x0 x0) x1) = (op (d2 x0 x0) x1)).trans ((e138 (d2 x0 x0) x1).symm : (op (d2 x0 x0) x1) = (d2 (d4 (d2 x0 x0) x1) x1))).trans ((congrArg (fun (h : M) => (d2 (d4 (d2 x0 x0) x1) h)) (e1286 (d2 x0 x0) x1 x0).symm) : (d2 (d4 (d2 x0 x0) x1) x1) = (d2 (d4 (d2 x0 x0) x1) (i1 (d4 (d2 x0 x0) x1) (d2 x0 x0) x0)))).trans ((e1120 (d4 (d2 x0 x0) x1) x0 x0) : (d2 (d4 (d2 x0 x0) x1) (i1 (d4 (d2 x0 x0) x1) (d2 x0 x0) x0)) = x0))
  have e1322 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 x0 x1) := fun x0 x1 => (((e1133 (d2 x0 x0) x1).symm : (d2 x0 x0) = (d2 (d5 (d2 x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e1308 x0 x1)) : (d2 (d5 (d2 x0 x0) x1) x1) = (d2 x0 x1)))
  have e1349 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => (((e1322 x0 (i1 x0 (d2 x1 x1) x0)) : (d2 x0 x0) = (d2 x0 (i1 x0 (d2 x1 x1) x0))).trans ((e1120 x0 x1 x0) : (d2 x0 (i1 x0 (d2 x1 x1) x0)) = x1))
  intro ua ub
  exact (e1349 ua ua).symm.trans (e1349 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
