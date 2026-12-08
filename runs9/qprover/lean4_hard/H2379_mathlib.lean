import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x2 x1) (op x0 (op x1 x0))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x2 x1) (op x0 (op x1 x0))) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x0 x2))) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x0 x2))) x0))) = x2)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op c910 (op (op (op c900 c910) (op c900 (op c910 c900))) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op (op (op c900 c910) h) c910)))) s2_4) : (op c910 (op c910 (op (op (op c900 c910) (op c900 (op c910 c900))) c910))) = (op c910 (op c910 (op (op (op c900 c910) (op c901 (op c910 c901))) c910))))).trans ((s2_3 c910 c900 c901) : (op c910 (op c910 (op (op (op c900 c910) (op c901 (op c910 c901))) c910))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c910) (op c900 (op c910 c900))) = (op (op c911 c910) (op c901 (op c910 c901))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x0 x2))) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x0 x2))) x0))) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
    have s4_8 : (op (op c911 c910) (op c900 (op c910 c900))) = (op (op c911 c910) (op c901 (op c910 c901))) := (hyp : (op (op c911 c910) (op c900 (op c910 c900))) = (op (op c911 c910) (op c901 (op c910 c901))))
    have s4_12 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op x1 x0) h) x0)))) (s4_6 x2 x0).symm) : (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 x0) (op x0 (i1 x2 x0)))) x0)))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 x0) (op x0 (i1 x2 x0)))) x0))) = (i1 x2 x0)))
    have s4_19 : c900 = c901 := ((((((s4_7 c900 c910).symm : c900 = (i1 (op c900 (op c910 c900)) c910)).trans ((s4_12 c910 c911 (op c900 (op c910 c900))).symm : (i1 (op c900 (op c910 c900)) c910) = (op c910 (op c910 (op (op (op c911 c910) (op c900 (op c910 c900))) c910))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h c910)))) s4_8) : (op c910 (op c910 (op (op (op c911 c910) (op c900 (op c910 c900))) c910))) = (op c910 (op c910 (op (op (op c911 c910) (op c901 (op c910 c901))) c910))))).trans ((s4_12 c910 c911 (op c901 (op c910 c901))) : (op c910 (op c910 (op (op (op c911 c910) (op c901 (op c910 c901))) c910))) = (i1 (op c901 (op c910 c901)) c910))).trans ((s4_7 c901 c910) : (i1 (op c901 (op c910 c901)) c910) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 x1) (op (i2 x3 x1 x2) (op x1 (i2 x3 x1 x2)))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x1) (op x0 (op x1 x0)))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x1) (op x0 (op x1 x0)))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x2 x1) (op x0 (op x1 x0))) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x2 x1) (op x0 (op x1 x0))) x1 x2) x0 (e4 x1 x2 (op (op x2 x1) (op x0 (op x1 x0))))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x0 x2))) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x0 x2))) x0))) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s6_12 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s6_25 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op x1 x0) h) x0)))) (s6_8 x2 x0).symm) : (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 x0) (op x0 (i1 x2 x0)))) x0)))).trans ((s6_7 x0 x1 (i1 x2 x0)) : (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 x0) (op x0 (i1 x2 x0)))) x0))) = (i1 x2 x0)))
    have s6_35 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_25 c910 c900 c900).symm : (i1 c900 c910) = (op c910 (op c910 (op (op (op c900 c910) c900) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h c910)))) s6_12) : (op c910 (op c910 (op (op (op c900 c910) c900) c910))) = (op c910 (op c910 (op (op (op c901 c910) c901) c910))))).trans ((s6_25 c910 c901 c901) : (op c910 (op c910 (op (op (op c901 c910) c901) c910))) = (i1 c901 c910)))
    have s6_41 : c900 = c901 := (((((s6_8 c900 c910).symm : c900 = (op (i1 c900 c910) (op c910 (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (op c910 (i1 c900 c910)))) s6_35) : (op (i1 c900 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op c910 h))) s6_35) : (op (i1 c901 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c901 c910))))).trans ((s6_8 c901 c910) : (op (i1 c901 c910) (op c910 (i1 c901 c910))) = c901))
    exact (s6_41 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x0 x2))) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x0 x2))) x0))) = x2)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e12 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x2 (op x1 x2))) x1 x0) = x2 := fun x0 x1 x2 => ((e5 x2 x1 x0) : (i2 (op (op x0 x1) (op x2 (op x1 x2))) x1 x0) = x2)
  have e13 : ∀ (x0 x1 : M), (op (op (i3 x0 x1) x1) (i3 x0 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (op (i3 x0 x1) x1) (i3 x0 x1)) = x0)
  have e21 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (op (i2 x3 x1 x0) (op x1 (i2 x3 x1 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i2 h x1 x0)) (fun (h : M) => ⟨(op (op x0 x1) (op h (op x1 h))), (e12 x0 x1 h)⟩) (op (op x0 x1) (op (i2 x3 x1 x0) (op x1 (i2 x3 x1 x0)))) x3 (e12 x0 x1 (i2 x3 x1 x0))
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 x2) (op x0 (op x2 x0))) := ⟨fun x0 x1 x2 => (op (op x1 x2) (op x0 (op x2 x0))), fun x0 x1 x2 => rfl⟩
  have e23 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (op x1 x2))) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e22 x2 x0 x1).symm : (op (op x0 x1) (op x2 (op x1 x2))) = (d1 x2 x0 x1))
  have e25 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e22 (i2 x0 x1 x2) x2 x1) : (d1 (i2 x0 x1 x2) x2 x1) = (op (op x2 x1) (op (i2 x0 x1 x2) (op x1 (i2 x0 x1 x2))))).trans ((e21 x2 x1 x0) : (op (op x2 x1) (op (i2 x0 x1 x2) (op x1 (i2 x0 x1 x2)))) = x0))
  have e29 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) x1 x0) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 x1) h) x1 x0)) (e9 x2 x1).symm) : (i2 (op (op x0 x1) x2) x1 x0) = (i2 (op (op x0 x1) (op (i1 x2 x1) (op x1 (i1 x2 x1)))) x1 x0)).trans ((e12 x0 x1 (i1 x2 x1)) : (i2 (op (op x0 x1) (op (i1 x2 x1) (op x1 (i1 x2 x1)))) x1 x0) = (i1 x2 x1)))
  have e40 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1) x2 x1) = (op (op x2 x1) x0) := fun x0 x1 x2 => (((e23 x2 x1 (i1 x0 x1)).symm : (d1 (i1 x0 x1) x2 x1) = (op (op x2 x1) (op (i1 x0 x1) (op x1 (i1 x0 x1))))).trans ((congrArg (fun (h : M) => (op (op x2 x1) h)) (e9 x0 x1)) : (op (op x2 x1) (op (i1 x0 x1) (op x1 (i1 x0 x1)))) = (op (op x2 x1) x0)))
  have e48 : ∀ (x0 x1 : M), (i2 x0 x1 (i3 x0 x1)) = (i1 (i3 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1 (i3 x0 x1))) (e13 x0 x1).symm) : (i2 x0 x1 (i3 x0 x1)) = (i2 (op (op (i3 x0 x1) x1) (i3 x0 x1)) x1 (i3 x0 x1))).trans ((e29 (i3 x0 x1) x1 (i3 x0 x1)) : (i2 (op (op (i3 x0 x1) x1) (i3 x0 x1)) x1 (i3 x0 x1)) = (i1 (i3 x0 x1) x1)))
  have e68 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e23 x2 x0 x1).symm) : (op x0 (op x0 (op (d1 x1 x2 x0) x0))) = (op x0 (op x0 (op (op (op x2 x0) (op x1 (op x0 x1))) x0)))).trans ((e8 x0 x2 x1) : (op x0 (op x0 (op (op (op x2 x0) (op x1 (op x0 x1))) x0))) = x1))
  have e75 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op x0 x3)) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e68 x0 h x2)⟩) (op (d1 (op x0 (op x0 x3)) x2 x0) x0) x3 (e68 x0 (op x0 (op x0 x3)) x2)
  have e80 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e75 x0 x2 x1) : (op (d1 (op x0 (op x0 x1)) x2 x0) x0) = x1)
  have e81 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 (op x3 x0))) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d1 h x2 x0), (e68 x0 h x2)⟩) (d1 (op x0 (op x0 (op x3 x0))) x2 x0) x3 (e68 x0 (op x0 (op x0 (op x3 x0))) x2)
  have e82 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1 := fun x0 x1 x2 => ((e81 x0 x2 x1) : (d1 (op x0 (op x0 (op x1 x0))) x2 x0) = x1)
  have e202 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e68 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op x2 (op (d1 x0 x3 x2) x2))) x1 x2)).trans ((e82 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op x2 (op (d1 x0 x3 x2) x2))) x1 x2) = (d1 x0 x3 x2)))
  have e243 : ∀ (x0 x1 x2 x3 : M), (d1 (i2 x0 x1 x2) x3 x1) = x0 := fun x0 x1 x2 x3 => (((e202 (i2 x0 x1 x2) x2 x1 x3).symm : (d1 (i2 x0 x1 x2) x3 x1) = (d1 (i2 x0 x1 x2) x2 x1)).trans ((e25 x0 x1 x2) : (d1 (i2 x0 x1 x2) x2 x1) = x0))
  have e260 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i3 x2 x1)) = x2 := fun x0 x1 x2 => ((((e40 (i3 x2 x1) x1 x0).symm : (op (op x0 x1) (i3 x2 x1)) = (d1 (i1 (i3 x2 x1) x1) x0 x1)).trans ((congrArg (fun (h : M) => (d1 h x0 x1)) (e48 x2 x1).symm) : (d1 (i1 (i3 x2 x1) x1) x0 x1) = (d1 (i2 x2 x1 (i3 x2 x1)) x0 x1))).trans ((e243 x2 x1 (i3 x2 x1) x0) : (d1 (i2 x2 x1 (i3 x2 x1)) x0 x1) = x2))
  have e285 : ∀ (x0 x1 x2 : M), (op x0 (i3 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i3 x1 x2))) (e80 x2 x0 x0).symm) : (op x0 (i3 x1 x2)) = (op (op (d1 (op x2 (op x2 x0)) x0 x2) x2) (i3 x1 x2))).trans ((e260 (d1 (op x2 (op x2 x0)) x0 x2) x2 x1) : (op (op (d1 (op x2 (op x2 x0)) x0 x2) x2) (i3 x1 x2)) = x1))
  have e321 : ∀ (x0 x1 x2 : M), (op (i3 x0 x1) (op (i3 x0 x1) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i3 x0 x1) (op (i3 x0 x1) h))) (e285 (d1 x2 x0 (i3 x0 x1)) x0 x1).symm) : (op (i3 x0 x1) (op (i3 x0 x1) x0)) = (op (i3 x0 x1) (op (i3 x0 x1) (op (d1 x2 x0 (i3 x0 x1)) (i3 x0 x1))))).trans ((e68 (i3 x0 x1) x2 x0) : (op (i3 x0 x1) (op (i3 x0 x1) (op (d1 x2 x0 (i3 x0 x1)) (i3 x0 x1)))) = x2))
  intro ua ub
  exact (e321 ua ua ua).symm.trans (e321 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x2 x1) (op x0 (op x1 x0))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
