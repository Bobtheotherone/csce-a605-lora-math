import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) (op (op x1 x3) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) (op (op x1 x3) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x3) x2)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x3) x2)) x0) = x2)
    have s2_4 : (op (op c910 c900) c900) = (op (op c910 c901) c901) := (hyp : (op (op c910 c900) c900) = (op (op c910 c901) c901))
    have s2_5 : ∀ (x0 : M), (op (op (op (op (op c910 c901) c901) c910) (op (op c910 x0) c900)) c910) = c900 := fun x0 => (((congrArg (fun (h : M) => (op (op (op h c910) (op (op c910 x0) c900)) c910)) s2_4.symm) : (op (op (op (op (op c910 c901) c901) c910) (op (op c910 x0) c900)) c910) = (op (op (op (op (op c910 c900) c900) c910) (op (op c910 x0) c900)) c910)).trans ((s2_3 c910 c900 c900 x0) : (op (op (op (op (op c910 c900) c900) c910) (op (op c910 x0) c900)) c910) = c900))
    have s2_11 : c900 = c901 := ((((s2_5 c900).symm : c900 = (op (op (op (op (op c910 c901) c901) c910) (op (op c910 c900) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) c901) c910) h) c910)) s2_4) : (op (op (op (op (op c910 c901) c901) c910) (op (op c910 c900) c900)) c910) = (op (op (op (op (op c910 c901) c901) c910) (op (op c910 c901) c901)) c910))).trans ((s2_3 c910 c901 c901 c901) : (op (op (op (op (op c910 c901) c901) c910) (op (op c910 c901) c901)) c910) = c901))
    exact (s2_11 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i1 x2 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 x0) x0) x1) x0 (e2 x1 (op (op x1 x0) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x3) x2)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x3) x2)) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x1 x2) (i1 x0 x1))) x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op (op x1 x2) (i1 x0 x1))) x1)) (s4_6 x1 x0).symm) : (op (op (op x0 x1) (op (op x1 x2) (i1 x0 x1))) x1) = (op (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) x1) (op (op x1 x2) (i1 x0 x1))) x1)).trans ((s4_5 x1 (i1 x0 x1) (i1 x0 x1) x2) : (op (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) x1) (op (op x1 x2) (i1 x0 x1))) x1) = (i1 x0 x1)))
    have s4_22 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x1)) (s4_6 x1 x0).symm) : (op (op (op x0 x1) x0) x1) = (op (op (op x0 x1) (op (op x1 (i1 x0 x1)) (i1 x0 x1))) x1)).trans ((s4_12 x0 x1 (i1 x0 x1)) : (op (op (op x0 x1) (op (op x1 (i1 x0 x1)) (i1 x0 x1))) x1) = (i1 x0 x1)))
    have s4_38 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 x1) x2) x0) = x2 := fun x0 x1 x2 => (((s4_22 (op (op x0 x1) x2) x0).symm : (i1 (op (op x0 x1) x2) x0) = (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x1) x2)) x0)).trans ((s4_5 x0 x1 x2 x1) : (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x1) x2)) x0) = x2))
    have s4_51 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x0 x2) x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (s4_38 x0 x2 x1).symm) : (op (op x0 x1) x1) = (op (op x0 x1) (i1 (op (op x0 x2) x1) x0))).trans ((congrArg (fun (h : M) => (op (op x0 h) (i1 (op (op x0 x2) x1) x0))) (s4_38 x0 x2 x1).symm) : (op (op x0 x1) (i1 (op (op x0 x2) x1) x0)) = (op (op x0 (i1 (op (op x0 x2) x1) x0)) (i1 (op (op x0 x2) x1) x0)))).trans ((s4_6 x0 (op (op x0 x2) x1)) : (op (op x0 (i1 (op (op x0 x2) x1) x0)) (i1 (op (op x0 x2) x1) x0)) = (op (op x0 x2) x1)))
    have s4_106 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x0) x0) x0) = x2 := fun x0 x1 x2 => ((((s4_51 (op (op (op x0 x1) x0) x0) x0 (op (op x0 x0) x2)) : (op (op (op (op (op x0 x1) x0) x0) x0) x0) = (op (op (op (op (op x0 x1) x0) x0) (op (op x0 x0) x2)) x0)).trans ((congrArg (fun (h : M) => (op (op h (op (op x0 x0) x2)) x0)) (s4_51 (op x0 x1) x0 x2)) : (op (op (op (op (op x0 x1) x0) x0) (op (op x0 x0) x2)) x0) = (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x0) x2)) x0))).trans ((s4_5 x0 x1 x2 x0) : (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x0) x2)) x0) = x2))
    exact (((s4_106 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 c900) c900) c900) c900) c900)).trans ((s4_106 c900 c900 c901) : (op (op (op (op (op c900 c900) c900) c900) c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c900) c911) = (op (op c910 c901) c911) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x3) x2)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x3) x2)) x0) = x2)
    have s6_10 : ∀ (x0 x1 : M), (op (op x0 (i2 x1 x0)) x0) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 (i2 x1 x0)) x0) = x1)
    have s6_23 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x1 x2) x1)) x1) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) (op (op x1 x2) x1)) x1)) (s6_10 x1 x0).symm) : (op (op (op x0 x1) (op (op x1 x2) x1)) x1) = (op (op (op (op (op x1 (i2 x0 x1)) x1) x1) (op (op x1 x2) x1)) x1)).trans ((s6_7 x1 (i2 x0 x1) x1 x2) : (op (op (op (op (op x1 (i2 x0 x1)) x1) x1) (op (op x1 x2) x1)) x1) = x1))
    have s6_39 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x1) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x1)) (s6_10 x1 x2).symm) : (op (op (op x0 x1) x2) x1) = (op (op (op x0 x1) (op (op x1 (i2 x2 x1)) x1)) x1)).trans ((s6_23 x0 x1 (i2 x2 x1)) : (op (op (op x0 x1) (op (op x1 (i2 x2 x1)) x1)) x1) = x1))
    have s6_61 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (s6_39 x0 x0 x1).symm) : (op x0 x1) = (op (op (op (op x0 x0) x1) x0) x1)).trans ((s6_39 (op x0 x0) x1 x0) : (op (op (op (op x0 x0) x1) x0) x1) = x1))
    have s6_65 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((s6_61 (i2 x1 x0) x0).symm : x0 = (op (i2 x1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (s6_61 x0 (i2 x1 x0)).symm) : (op (i2 x1 x0) x0) = (op (op x0 (i2 x1 x0)) x0))).trans ((s6_10 x0 x1) : (op (op x0 (i2 x1 x0)) x0) = x1))
    exact (((s6_65 c900 c900).symm : c900 = c900).trans ((s6_65 c900 c901) : c900 = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (i3 x3 x1 x2)) x2) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x2)) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x2)) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x1 x0) x2) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x1 x0) x2) x1 x2) x0 (e6 x1 x2 (op (op x1 x0) x2))
  have e12 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x3) x2)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) x2) x0) (op (op x0 x3) x2)) x0) = x2)
  have e14 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) x1) x0) = x1)
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 (i3 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => ((e6 x0 x2 x1) : (op (op x0 (i3 x1 x0 x2)) x2) = x1)
  have e18 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x2) x0 x2) = x1 := fun x0 x1 x2 => ((e7 x1 x0 x2) : (i3 (op (op x0 x1) x2) x0 x2) = x1)
  have e48 : ∀ (x0 x2 x3 : M), (op x0 (i3 (op x3 x2) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (i3 h x0 x2)), (e17 x0 h x2)⟩) (op x0 (i3 (op x3 x2) x0 x2)) x3 (e17 x0 (op x3 x2) x2)
  obtain ⟨d2, e49⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i3 x0 x0 x1)) := ⟨fun x0 x1 => (op x0 (i3 x0 x0 x1)), fun x0 x1 => rfl⟩
  have e51 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e49 x0 x1)) : (op (d2 x0 x1) x1) = (op (op x0 (i3 x0 x0 x1)) x1)).trans ((e17 x0 x0 x1) : (op (op x0 (i3 x0 x0 x1)) x1) = x0))
  have e52 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e49 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x0 x1) (i3 (op x0 x1) (op x0 x1) x1))).trans ((e48 (op x0 x1) x1 x0) : (op (op x0 x1) (i3 (op x0 x1) (op x0 x1) x1)) = x0))
  have e53 : ∀ (x0 x1 x2 : M), (op x0 (i3 (op x1 x2) x0 x2)) = x1 := fun x0 x1 x2 => ((e48 x0 x2 x1) : (op x0 (i3 (op x1 x2) x0 x2)) = x1)
  have e61 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op h x1) (d2 x0 x1))) (e51 x0 x1).symm) : (i1 (op x0 x1) (d2 x0 x1)) = (i1 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1))).trans ((e14 (d2 x0 x1) x1) : (i1 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1)) = x1))
  have e82 : ∀ (x0 x1 x2 : M), (d2 x0 (i3 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (i3 (op x0 x1) x2 x1))) (e53 x2 x0 x1).symm) : (d2 x0 (i3 (op x0 x1) x2 x1)) = (d2 (op x2 (i3 (op x0 x1) x2 x1)) (i3 (op x0 x1) x2 x1))).trans ((e52 x2 (i3 (op x0 x1) x2 x1)) : (d2 (op x2 (i3 (op x0 x1) x2 x1)) (i3 (op x0 x1) x2 x1)) = x2))
  have e91 : ∀ (x0 x1 : M), (i1 x0 (d2 (d2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (d2 x0 x1) x1))) (e51 x0 x1).symm) : (i1 x0 (d2 (d2 x0 x1) x1)) = (i1 (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x1))).trans ((e61 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x1)) = x1))
  have e105 : ∀ (x0 x2 : M), (d2 (d2 x0 (i1 x0 x2)) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (d2 x0 h) h), (e91 x0 h)⟩) (d2 (d2 x0 (i1 x0 x2)) (i1 x0 x2)) x2 (e91 x0 (i1 x0 x2))
  have e106 : ∀ (x0 x1 : M), (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => ((e105 x0 x1) : (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)) = x1)
  have e107 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = (d2 x1 (i1 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i1 x1 x0))) (e106 x1 x0).symm) : (op x0 (i1 x1 x0)) = (op (d2 (d2 x1 (i1 x1 x0)) (i1 x1 x0)) (i1 x1 x0))).trans ((e51 (d2 x1 (i1 x1 x0)) (i1 x1 x0)) : (op (d2 (d2 x1 (i1 x1 x0)) (i1 x1 x0)) (i1 x1 x0)) = (d2 x1 (i1 x1 x0))))
  have e114 : ∀ (x0 x1 x2 : M), (i3 (op x0 x1) (d2 x0 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h x1) (d2 x0 x2) x1)) (e51 x0 x2).symm) : (i3 (op x0 x1) (d2 x0 x2) x1) = (i3 (op (op (d2 x0 x2) x2) x1) (d2 x0 x2) x1)).trans ((e18 (d2 x0 x2) x2 x1) : (i3 (op (op (d2 x0 x2) x2) x1) (d2 x0 x2) x1) = x2))
  have e137 : ∀ (x0 x1 x3 : M), (i3 (op x0 x1) (d2 x0 x3) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(i3 (op x0 x1) h x1), (e82 x0 x1 h)⟩) (i3 (op x0 x1) (d2 x0 x3) x1) x3 (e82 x0 x1 (d2 x0 x3))
  obtain ⟨d3, e138⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i3 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (i3 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e140 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e138 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (i3 (op x0 x1) x1 x1))).trans ((e82 x0 x1 x1) : (d2 x0 (i3 (op x0 x1) x1 x1)) = x1))
  have e141 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e138 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (i3 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e137 x0 (d2 x0 x1) x1) : (i3 (op x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e147 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e140 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e51 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e158 : ∀ (x0 x1 x2 : M), (i3 (op x0 x1) x2 x1) = (d3 x2 x0) := fun x0 x1 x2 => (((e141 x0 (i3 (op x0 x1) x2 x1)).symm : (i3 (op x0 x1) x2 x1) = (d3 (d2 x0 (i3 (op x0 x1) x2 x1)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e82 x0 x1 x2)) : (d3 (d2 x0 (i3 (op x0 x1) x2 x1)) x0) = (d3 x2 x0)))
  have e190 : ∀ (x0 x1 x2 : M), (i3 x0 (d2 (d2 x0 x1) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (d2 (d2 x0 x1) x2) x1)) (e51 x0 x1).symm) : (i3 x0 (d2 (d2 x0 x1) x2) x1) = (i3 (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x2) x1)).trans ((e114 (d2 x0 x1) x1 x2) : (i3 (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x2) x1) = x2))
  have e297 : ∀ (x0 x1 x2 : M), (i3 x0 (d2 (op x1 (i1 x0 x1)) x2) (i1 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 x0 (d2 h x2) (i1 x0 x1))) (e107 x1 x0)) : (i3 x0 (d2 (op x1 (i1 x0 x1)) x2) (i1 x0 x1)) = (i3 x0 (d2 (d2 x0 (i1 x0 x1)) x2) (i1 x0 x1))).trans ((e190 x0 (i1 x0 x1) x2) : (i3 x0 (d2 (d2 x0 (i1 x0 x1)) x2) (i1 x0 x1)) = x2))
  obtain ⟨d6, e1531⟩ : ∃ d6 : M → M → M → M, ∀ (x0 x1 x2 : M), (d6 x0 x1 x2) = (d2 (op x2 (i1 x1 x2)) x0) := ⟨fun x0 x1 x2 => (d2 (op x2 (i1 x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e1533 : ∀ (x0 x1 x2 : M), (i3 x0 (d6 x1 x0 x2) (i1 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 x0 h (i1 x0 x2))) (e1531 x1 x0 x2)) : (i3 x0 (d6 x1 x0 x2) (i1 x0 x2)) = (i3 x0 (d2 (op x2 (i1 x0 x2)) x1) (i1 x0 x2))).trans ((e297 x0 x2 x1) : (i3 x0 (d2 (op x2 (i1 x0 x2)) x1) (i1 x0 x2)) = x1))
  have e1542 : ∀ (x0 x1 x2 : M), (d3 (d6 x0 (op x1 x2) (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => ((((e158 x1 x2 (d6 x0 (op x1 x2) (d2 x1 x2))).symm : (d3 (d6 x0 (op x1 x2) (d2 x1 x2)) x1) = (i3 (op x1 x2) (d6 x0 (op x1 x2) (d2 x1 x2)) x2)).trans ((congrArg (fun (h : M) => (i3 (op x1 x2) (d6 x0 (op x1 x2) (d2 x1 x2)) h)) (e61 x1 x2).symm) : (i3 (op x1 x2) (d6 x0 (op x1 x2) (d2 x1 x2)) x2) = (i3 (op x1 x2) (d6 x0 (op x1 x2) (d2 x1 x2)) (i1 (op x1 x2) (d2 x1 x2))))).trans ((e1533 (op x1 x2) x0 (d2 x1 x2)) : (i3 (op x1 x2) (d6 x0 (op x1 x2) (d2 x1 x2)) (i1 (op x1 x2) (d2 x1 x2))) = x0))
  obtain ⟨d7, e1700⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d6 x0 (op x1 x0) (d2 x1 x0)) := ⟨fun x0 x1 => (d6 x0 (op x1 x0) (d2 x1 x0)), fun x0 x1 => rfl⟩
  have e1702 : ∀ (x0 x1 : M), (d3 (d7 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e1700 x0 x1)) : (d3 (d7 x0 x1) x1) = (d3 (d6 x0 (op x1 x0) (d2 x1 x0)) x1)).trans ((e1542 x0 x1 x0) : (d3 (d6 x0 (op x1 x0) (d2 x1 x0)) x1) = x0))
  have e1745 : ∀ (x0 x1 : M), (op (d7 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d7 x0 x1) h)) (e1702 x0 x1).symm) : (op (d7 x0 x1) x0) = (op (d7 x0 x1) (d3 (d7 x0 x1) x1))).trans ((e147 (d7 x0 x1) x1) : (op (d7 x0 x1) (d3 (d7 x0 x1) x1)) = x1))
  have e33021 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) (op (op x2 x3) x1)) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op h x1) x2) (op (op x2 x3) x1)) x2)) (e147 x2 x0).symm) : (op (op (op (op x0 x1) x2) (op (op x2 x3) x1)) x2) = (op (op (op (op (op x2 (d3 x2 x0)) x1) x2) (op (op x2 x3) x1)) x2)).trans ((e12 x2 (d3 x2 x0) x1 x3) : (op (op (op (op (op x2 (d3 x2 x0)) x1) x2) (op (op x2 x3) x1)) x2) = x1))
  have e33546 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) (op x3 x1)) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x2) (op h x1)) x2)) (e147 x2 x3).symm) : (op (op (op (op x0 x1) x2) (op x3 x1)) x2) = (op (op (op (op x0 x1) x2) (op (op x2 (d3 x2 x3)) x1)) x2)).trans ((e33021 x0 x1 x2 (d3 x2 x3)) : (op (op (op (op x0 x1) x2) (op (op x2 (d3 x2 x3)) x1)) x2) = x1))
  have e33790 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op x4 x2)) x2) (op x3 (op x4 x2))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op (op x0 h) x2) (op x3 h)), (e33546 x0 h x2 x3)⟩) (op (op (op x0 (op x4 x2)) x2) (op x3 (op x4 x2))) x4 (e33546 x0 (op x4 x2) x2 x3)
  have e33791 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) x2) (op x3 (op x1 x2))) = x1 := fun x0 x1 x2 x3 => ((e33790 x0 x2 x3 x1) : (op (op (op x0 (op x1 x2)) x2) (op x3 (op x1 x2))) = x1)
  have e34201 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x2 x0)))) (e33546 x0 x0 x0 x2).symm) : (op x0 (op x1 (op x2 x0))) = (op (op (op (op (op x0 x0) x0) (op x2 x0)) x0) (op x1 (op x2 x0)))).trans ((e33791 (op (op x0 x0) x0) x2 x0 x1) : (op (op (op (op (op x0 x0) x0) (op x2 x0)) x0) (op x1 (op x2 x0))) = x2))
  have e34237 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e1745 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (d7 (op x2 x0) x1) (op x2 x0)))).trans ((e34201 x0 (d7 (op x2 x0) x1) x2) : (op x0 (op (d7 (op x2 x0) x1) (op x2 x0))) = x2))
  intro ua ub
  exact (e34237 ua ua ua).symm.trans (e34237 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) (op (op x1 x3) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
