import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op x2 (op x0 x3)))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op x2 (op x0 x3)))) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := (((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 c900) (op c900 (op c900 c900)))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op (op c900 c900) (op c900 h))) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 c900) (op c900 (op c900 c900)))) c900) c900) = (op (op (op c900 (op (op c900 c900) (op c900 (op c901 c901)))) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 (op h (op c900 (op c901 c901)))) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 c900) (op c900 (op c901 c901)))) c900) c900) = (op (op (op c900 (op (op c901 c901) (op c900 (op c901 c901)))) c900) c900))).trans ((s2_3 c900 c901 c900 c901) : (op (op (op c900 (op (op c901 c901) (op c900 (op c901 c901)))) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) h)) x0) x0)) (s4_5 (op x1 x0) x2 x0 x0).symm) : (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (op (op (op x1 x0) (op (op x2 x2) (op x0 (op x2 x0)))) (op x1 x0)) (op x1 x0)))) x0) x0)).trans ((s4_5 x0 x1 (op (op (op x1 x0) (op (op x2 x2) (op x0 (op x2 x0)))) (op x1 x0)) x0) : (op (op (op x0 (op (op x1 x1) (op (op (op (op x1 x0) (op (op x2 x2) (op x0 (op x2 x0)))) (op x1 x0)) (op x1 x0)))) x0) x0) = x1))
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (s4_6 x1).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0)).trans ((s4_12 x0 (i1 x1) x2) : (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0) = (i1 x1)))
    have s4_16 : (i1 c900) = (i1 c901) := ((((s4_13 c900 c900 c910).symm : (i1 c900) = (op (op (op c900 (op c900 c910)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s4_8) : (op (op (op c900 (op c900 c910)) c900) c900) = (op (op (op c900 (op c901 c910)) c900) c900))).trans ((s4_13 c900 c901 c910) : (op (op (op c900 (op c901 c910)) c900) c900) = (i1 c901)))
    have s4_19 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_16) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_16) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_12 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s6_18 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) h)) x0) x0)) (s6_10 x2 (op x1 x0)).symm) : (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (i2 x2 (op x1 x0)) (op x1 x0)))) x0) x0)).trans ((s6_7 x0 x1 (i2 x2 (op x1 x0)) x0) : (op (op (op x0 (op (op x1 x1) (op (i2 x2 (op x1 x0)) (op x1 x0)))) x0) x0) = x1))
    have s6_21 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0)).trans ((s6_18 x0 (i1 x1) x2) : (op (op (op x0 (op (op (i1 x1) (i1 x1)) x2)) x0) x0) = (i1 x1)))
    have s6_25 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0)).trans ((s6_21 x0 (i1 x1) (i1 x1)) : (op (op (op x0 (op (i1 x1) (i1 x1))) x0) x0) = (i1 (i1 x1))))
    have s6_34 : (i1 (i1 c900)) = (i1 (i1 c901)) := ((((s6_25 c910 c900).symm : (i1 (i1 c900)) = (op (op (op c910 c900) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s6_12) : (op (op (op c910 c900) c910) c910) = (op (op (op c910 c901) c910) c910))).trans ((s6_25 c910 c901) : (op (op (op c910 c901) c910) c910) = (i1 (i1 c901))))
    have s6_36 : (i1 c900) = (i1 c901) := (((((s6_8 (i1 c900)).symm : (i1 c900) = (op (i1 (i1 c900)) (i1 (i1 c900)))).trans ((congrArg (fun (h : M) => (op h (i1 (i1 c900)))) s6_34) : (op (i1 (i1 c900)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c900))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 c901)) h)) s6_34) : (op (i1 (i1 c901)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c901))))).trans ((s6_8 (i1 c901)) : (op (i1 (i1 c901)) (i1 (i1 c901))) = (i1 c901)))
    have s6_38 : c900 = c901 := (((((s6_8 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s6_36) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s6_36) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s6_8 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s6_38 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 x0) x1) x0 (e6 x1 (op x1 x0))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c900) (op c910 (op c900 c911))) = (op (op c901 c901) (op c910 (op c901 c911))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1)
    have s8_12 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s8_14 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
    have s8_24 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 x1) h)) x0) x0)) (s8_12 x2 (op x1 x0)).symm) : (op (op (op x0 (op (op x1 x1) x2)) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (i2 x2 (op x1 x0)) (op x1 x0)))) x0) x0)).trans ((s8_9 x0 x1 (i2 x2 (op x1 x0)) x0) : (op (op (op x0 (op (op x1 x1) (op (i2 x2 (op x1 x0)) (op x1 x0)))) x0) x0) = x1))
    have s8_32 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s8_14 (op x2 x2) x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (op x2 x2) (i3 x1 (op x2 x2)))) x0) x0)).trans ((s8_24 x0 x2 (i3 x1 (op x2 x2))) : (op (op (op x0 (op (op x2 x2) (i3 x1 (op x2 x2)))) x0) x0) = x2))
    exact (((s8_32 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s8_32 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i4 x3 x1 x2) (i4 x3 x1 x2)) (op x1 (op (i4 x3 x1 x2) x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) (op x1 (op x0 x2)))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) (op x1 (op x0 x2)))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x0) (op x1 (op x0 x2))) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op (op x0 x0) (op x1 (op x0 x2))) x1 x2) x0 (e8 x1 x2 (op (op x0 x0) (op x1 (op x0 x2))))
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1)
  have e19 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  have e20 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 x1) x0) = x1)
  have e22 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x0) (op x1 (op x0 x2))) x1 x2) = x0 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (i4 (op (op x0 x0) (op x1 (op x0 x2))) x1 x2) = x0)
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x0) (op x1 (op x0 x2))) := ⟨fun x0 x1 x2 => (op (op x0 x0) (op x1 (op x0 x2))), fun x0 x1 x2 => rfl⟩
  have e40 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op x0 x2))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e39 x0 x1 x2).symm : (op (op x0 x0) (op x1 (op x0 x2))) = (d1 x0 x1 x2))
  have e41 : ∀ (x0 x1 x2 : M), (i4 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x1 x2)) (e39 x0 x1 x2)) : (i4 (d1 x0 x1 x2) x1 x2) = (i4 (op (op x0 x0) (op x1 (op x0 x2))) x1 x2)).trans ((e22 x0 x1 x2) : (i4 (op (op x0 x0) (op x1 (op x0 x2))) x1 x2) = x0))
  have e47 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x0) (op x1 x2)) x1 (i3 x2 x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op (op x0 x0) (op x1 h)) x1 (i3 x2 x0))) (e19 x0 x2).symm) : (i4 (op (op x0 x0) (op x1 x2)) x1 (i3 x2 x0)) = (i4 (op (op x0 x0) (op x1 (op x0 (i3 x2 x0)))) x1 (i3 x2 x0))).trans ((e22 x0 x1 (i3 x2 x0)) : (i4 (op (op x0 x0) (op x1 (op x0 (i3 x2 x0)))) x1 (i3 x2 x0)) = x0))
  have e55 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 x2)) = (d1 x0 x1 (i3 x2 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x1 h))) (e19 x0 x2).symm) : (op (op x0 x0) (op x1 x2)) = (op (op x0 x0) (op x1 (op x0 (i3 x2 x0))))).trans ((e40 x0 x1 (i3 x2 x0)) : (op (op x0 x0) (op x1 (op x0 (i3 x2 x0)))) = (d1 x0 x1 (i3 x2 x0))))
  have e78 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x0) x1) x2 (i3 (i3 x1 x2) x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op (op x0 x0) h) x2 (i3 (i3 x1 x2) x0))) (e19 x2 x1).symm) : (i4 (op (op x0 x0) x1) x2 (i3 (i3 x1 x2) x0)) = (i4 (op (op x0 x0) (op x2 (i3 x1 x2))) x2 (i3 (i3 x1 x2) x0))).trans ((e47 x0 x2 (i3 x1 x2)) : (i4 (op (op x0 x0) (op x2 (i3 x1 x2))) x2 (i3 (i3 x1 x2) x0)) = x0))
  have e161 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (i3 (i3 (i3 x0 (op x2 x2)) x1) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x1 (i3 (i3 (i3 x0 (op x2 x2)) x1) x2))) (e19 (op x2 x2) x0).symm) : (i4 x0 x1 (i3 (i3 (i3 x0 (op x2 x2)) x1) x2)) = (i4 (op (op x2 x2) (i3 x0 (op x2 x2))) x1 (i3 (i3 (i3 x0 (op x2 x2)) x1) x2))).trans ((e78 x2 (i3 x0 (op x2 x2)) x1) : (i4 (op (op x2 x2) (i3 x0 (op x2 x2))) x1 (i3 (i3 (i3 x0 (op x2 x2)) x1) x2)) = x2))
  have e240 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (d1 x1 x2 x3)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op x0 (d1 x1 x2 h)) x0) x0)) (e20 x1 x3).symm) : (op (op (op x0 (d1 x1 x2 x3)) x0) x0) = (op (op (op x0 (d1 x1 x2 (i3 (op x1 x3) x1))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e55 x1 x2 (op x1 x3)).symm) : (op (op (op x0 (d1 x1 x2 (i3 (op x1 x3) x1))) x0) x0) = (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0))).trans ((e14 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 x1) (op x2 (op x1 x3)))) x0) x0) = x1))
  have e253 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op (op x0 x4) x0) x0) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(d1 h x2 x3), (e240 x0 h x2 x3)⟩) (d1 (op (op (op x0 x4) x0) x0) x2 x3) x4 (e240 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  have e254 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 x1) x0) x0) x2 x3) = x1 := fun x0 x1 x2 x3 => ((e253 x0 x2 x3 x1) : (d1 (op (op (op x0 x1) x0) x0) x2 x3) = x1)
  have e471 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2) = (d1 x0 x3 x4) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e240 x0 x0 x3 x4).symm) : (d1 x0 x1 x2) = (d1 (op (op (op x0 (d1 x0 x3 x4)) x0) x0) x1 x2)).trans ((e254 x0 (d1 x0 x3 x4) x1 x2) : (d1 (op (op (op x0 (d1 x0 x3 x4)) x0) x0) x1 x2) = (d1 x0 x3 x4)))
  have e514 : ∀ (x0 x1 x2 x3 x4 : M), (i4 (d1 x0 x1 x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (i4 h x3 x4)) (e471 x0 x3 x4 x1 x2).symm) : (i4 (d1 x0 x1 x2) x3 x4) = (i4 (d1 x0 x3 x4) x3 x4)).trans ((e41 x0 x3 x4) : (i4 (d1 x0 x3 x4) x3 x4) = x0))
  have e540 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e161 (d1 x1 x0 x0) x0 x0).symm : x0 = (i4 (d1 x1 x0 x0) x0 (i3 (i3 (i3 (d1 x1 x0 x0) (op x0 x0)) x0) x0))).trans ((e514 x1 x0 x0 x0 (i3 (i3 (i3 (d1 x1 x0 x0) (op x0 x0)) x0) x0)) : (i4 (d1 x1 x0 x0) x0 (i3 (i3 (i3 (d1 x1 x0 x0) (op x0 x0)) x0) x0)) = x1))
  intro ua ub
  exact (e540 ua ua).symm.trans (e540 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op x2 (op x0 x3)))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
