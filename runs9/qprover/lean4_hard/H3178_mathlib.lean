import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op x2 (op x0 x1))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op x2 (op x0 x1))) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op c910 (op (op (op c900 c910) (op c900 (op c900 c910))) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op (op h (op c900 (op c900 c910))) c910)))) s2_4) : (op c910 (op c910 (op (op (op c900 c910) (op c900 (op c900 c910))) c910))) = (op c910 (op c910 (op (op (op c901 c910) (op c900 (op c900 c910))) c910))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op (op (op c901 c910) (op c900 h)) c910)))) s2_4) : (op c910 (op c910 (op (op (op c901 c910) (op c900 (op c900 c910))) c910))) = (op c910 (op c910 (op (op (op c901 c910) (op c900 (op c901 c910))) c910))))).trans ((s2_3 c910 c901 c900) : (op c910 (op c910 (op (op (op c901 c910) (op c900 (op c901 c910))) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op x1 x0) h) x0)))) (s4_6 x2 (op x1 x0)).symm) : (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))) x0)))).trans ((s4_5 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))) x0))) = x1))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (s4_11 (op x2 x0) x1 x0).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (op (op x2 x0) (op (op x2 x0) (op (op (op x1 (op x2 x0)) x0) (op x2 x0)))) x0)))).trans ((s4_11 x0 x2 (op (op x2 x0) (op (op (op x1 (op x2 x0)) x0) (op x2 x0)))) : (op x0 (op x0 (op (op (op x2 x0) (op (op x2 x0) (op (op (op x1 (op x2 x0)) x0) (op x2 x0)))) x0))) = x2))
    exact (((s4_17 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s4_17 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op c911 (op c900 c910))) = (op (op c901 c910) (op c911 (op c901 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_16 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op x1 x0) h) x0)))) (s6_8 x2 (op x1 x0)).symm) : (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))) x0)))).trans ((s6_7 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))) x0))) = x1))
    have s6_22 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (s6_10 (op x2 x0) x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (op (op x2 x0) (i2 x1 (op x2 x0))) x0)))).trans ((s6_16 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op x0 (op (op (op x2 x0) (i2 x1 (op x2 x0))) x0))) = x2))
    exact (((s6_22 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s6_22 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x1) (op x2 (op (i3 x3 x1 x2) x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x2 (op x0 x1)))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x2 (op x0 x1)))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x2 (op x0 x1))) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x0 x1) (op x2 (op x0 x1))) x1 x2) x0 (e6 x1 x2 (op (op x0 x1) (op x2 (op x0 x1))))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c900) (op c911 (op c910 c900))) = (op (op c910 c901) (op c911 (op c910 c901))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_27 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op x1 x0) h) x0)))) (s8_10 x2 (op x1 x0)).symm) : (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))) x0)))).trans ((s8_9 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))) x0))) = x1))
    have s8_35 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (s8_12 (op x2 x0) x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (op (op x2 x0) (i2 x1 (op x2 x0))) x0)))).trans ((s8_27 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op x0 (op (op (op x2 x0) (i2 x1 (op x2 x0))) x0))) = x2))
    exact (((s8_35 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s8_35 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (i4 x3 x1 x2)) (op x2 (op x1 (i4 x3 x1 x2)))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op x2 (op x1 x0)))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op x2 (op x1 x0)))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op (op x1 x0) (op x2 (op x1 x0))) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op (op x1 x0) (op x2 (op x1 x0))) x1 x2) x0 (e8 x1 x2 (op (op x1 x0) (op x2 (op x1 x0))))
  have j10 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) (op c900 (op c910 c911))) = (op (op c910 c911) (op c901 (op c910 c911))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s10_11 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1)
    have s10_12 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s10_14 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s10_43 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op x1 x0) h) x0)))) (s10_12 x2 (op x1 x0)).symm) : (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))) x0)))).trans ((s10_11 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op x0 (op (op (op x1 x0) (op (i1 x2 (op x1 x0)) (op x1 x0))) x0))) = x1))
    have s10_53 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (s10_14 (op x2 x0) x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (op (op x2 x0) (i2 x1 (op x2 x0))) x0)))).trans ((s10_43 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op x0 (op (op (op x2 x0) (i2 x1 (op x2 x0))) x0))) = x2))
    exact (((s10_53 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s10_53 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i5, e10⟩ : ∃ i5 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (op (i5 x3 x1 x2) (op x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) (op x0 (op x1 x2)))) (fun a b h => j10 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) (op x0 (op x1 x2)))) (fun a b h => j10 x1 x2 a b h) x3)⟩
  have e12 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1)
  have e13 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e18 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x2 (op x0 x1))) x1 x2) = x0 := fun x0 x1 x2 => ((e7 x0 x1 x2) : (i3 (op (op x0 x1) (op x2 (op x0 x1))) x1 x2) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x1) (op x2 (op x0 x1))) x0 x2) = x1 := fun x0 x1 x2 => ((e9 x1 x0 x2) : (i4 (op (op x0 x1) (op x2 (op x0 x1))) x0 x2) = x1)
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (i5 x2 x0 x1) (op x0 x1))) = x2 := fun x0 x1 x2 => ((e10 x0 x1 x2) : (op (op x0 x1) (op (i5 x2 x0 x1) (op x0 x1))) = x2)
  have e31 : ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x1) (op x2 (op (i3 x3 x1 x2) x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i3 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op x2 (op h x1))), (e18 h x1 x2)⟩) (op (op (i3 x3 x1 x2) x1) (op x2 (op (i3 x3 x1 x2) x1))) x3 (e18 (i3 x3 x1 x2) x1 x2)
  obtain ⟨d1, e32⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x2 (op x0 x1))) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x2 (op x0 x1))), fun x0 x1 x2 => rfl⟩
  have e33 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (op x0 x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e32 x0 x1 x2).symm : (op (op x0 x1) (op x2 (op x0 x1))) = (d1 x0 x1 x2))
  have e35 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e32 (i3 x0 x1 x2) x1 x2) : (d1 (i3 x0 x1 x2) x1 x2) = (op (op (i3 x0 x1 x2) x1) (op x2 (op (i3 x0 x1 x2) x1)))).trans ((e31 x1 x2 x0) : (op (op (i3 x0 x1 x2) x1) (op x2 (op (i3 x0 x1 x2) x1))) = x0))
  have e36 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x0)) x2 x1) = (i1 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i3 (op x0 (op x1 h)) x2 x1)) (e13 x0 x2).symm) : (i3 (op x0 (op x1 x0)) x2 x1) = (i3 (op x0 (op x1 (op (i1 x0 x2) x2))) x2 x1)).trans ((congrArg (fun (h : M) => (i3 (op h (op x1 (op (i1 x0 x2) x2))) x2 x1)) (e13 x0 x2).symm) : (i3 (op x0 (op x1 (op (i1 x0 x2) x2))) x2 x1) = (i3 (op (op (i1 x0 x2) x2) (op x1 (op (i1 x0 x2) x2))) x2 x1))).trans ((e18 (i1 x0 x2) x2 x1) : (i3 (op (op (i1 x0 x2) x2) (op x1 (op (i1 x0 x2) x2))) x2 x1) = (i1 x0 x2)))
  have e41 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = (d1 (i1 x0 x2) x2 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e13 x0 x2).symm) : (op x0 (op x1 x0)) = (op x0 (op x1 (op (i1 x0 x2) x2)))).trans ((congrArg (fun (h : M) => (op h (op x1 (op (i1 x0 x2) x2)))) (e13 x0 x2).symm) : (op x0 (op x1 (op (i1 x0 x2) x2))) = (op (op (i1 x0 x2) x2) (op x1 (op (i1 x0 x2) x2))))).trans ((e33 (i1 x0 x2) x2 x1) : (op (op (i1 x0 x2) x2) (op x1 (op (i1 x0 x2) x2))) = (d1 (i1 x0 x2) x2 x1)))
  have e50 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 x1 x2) x3 x2) = (i1 (op x0 x1) x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h x3 x2)) (e33 x0 x1 x2).symm) : (i3 (d1 x0 x1 x2) x3 x2) = (i3 (op (op x0 x1) (op x2 (op x0 x1))) x3 x2)).trans ((e36 (op x0 x1) x2 x3) : (i3 (op (op x0 x1) (op x2 (op x0 x1))) x3 x2) = (i1 (op x0 x1) x3)))
  have e125 : ∀ (x0 x1 x2 : M), (i4 (d1 x0 x1 x2) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x0 x2)) (e33 x0 x1 x2).symm) : (i4 (d1 x0 x1 x2) x0 x2) = (i4 (op (op x0 x1) (op x2 (op x0 x1))) x0 x2)).trans ((e20 x0 x1 x2) : (i4 (op (op x0 x1) (op x2 (op x0 x1))) x0 x2) = x1))
  have e128 : ∀ (x0 x1 x2 : M), (i4 x0 (i3 x0 x1 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i3 x0 x1 x2) x2)) (e35 x0 x1 x2).symm) : (i4 x0 (i3 x0 x1 x2) x2) = (i4 (d1 (i3 x0 x1 x2) x1 x2) (i3 x0 x1 x2) x2)).trans ((e125 (i3 x0 x1 x2) x1 x2) : (i4 (d1 (i3 x0 x1 x2) x1 x2) (i3 x0 x1 x2) x2) = x1))
  have e141 : ∀ (x0 x2 x3 : M), (i3 x0 (i4 x0 x3 x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i4 x0 h x2)) (fun (h : M) => ⟨(i3 x0 h x2), (e128 x0 h x2)⟩) (i3 x0 (i4 x0 x3 x2) x2) x3 (e128 x0 (i4 x0 x3 x2) x2)
  have e142 : ∀ (x0 x1 x2 : M), (i3 x0 (i4 x0 x1 x2) x2) = x1 := fun x0 x1 x2 => ((e141 x0 x2 x1) : (i3 x0 (i4 x0 x1 x2) x2) = x1)
  have e149 : ∀ (x0 x1 x2 x3 : M), (i1 (op x0 x1) (i4 (d1 x0 x1 x2) x3 x2)) = x3 := fun x0 x1 x2 x3 => (((e50 x0 x1 x2 (i4 (d1 x0 x1 x2) x3 x2)).symm : (i1 (op x0 x1) (i4 (d1 x0 x1 x2) x3 x2)) = (i3 (d1 x0 x1 x2) (i4 (d1 x0 x1 x2) x3 x2) x2)).trans ((e142 (d1 x0 x1 x2) x3 x2) : (i3 (d1 x0 x1 x2) (i4 (d1 x0 x1 x2) x3 x2) x2) = x3))
  obtain ⟨d3, e326⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (i4 (d1 x1 x2 x0) x0 x0) := ⟨fun x0 x1 x2 => (i4 (d1 x1 x2 x0) x0 x0), fun x0 x1 x2 => rfl⟩
  have e328 : ∀ (x0 x1 x2 : M), (i1 (op x0 x1) (d3 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op x0 x1) h)) (e326 x2 x0 x1)) : (i1 (op x0 x1) (d3 x2 x0 x1)) = (i1 (op x0 x1) (i4 (d1 x0 x1 x2) x2 x2))).trans ((e149 x0 x1 x2 x2) : (i1 (op x0 x1) (i4 (d1 x0 x1 x2) x2 x2)) = x2))
  have e351 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (d3 x0 x1 x2) x3) = (d1 x1 x2 x3) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (d1 h (d3 x0 x1 x2) x3)) (e328 x1 x2 x0).symm) : (d1 x0 (d3 x0 x1 x2) x3) = (d1 (i1 (op x1 x2) (d3 x0 x1 x2)) (d3 x0 x1 x2) x3)).trans ((e41 (op x1 x2) x3 (d3 x0 x1 x2)).symm : (d1 (i1 (op x1 x2) (d3 x0 x1 x2)) (d3 x0 x1 x2) x3) = (op (op x1 x2) (op x3 (op x1 x2))))).trans ((e33 x1 x2 x3) : (op (op x1 x2) (op x3 (op x1 x2))) = (d1 x1 x2 x3)))
  have e534 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i5 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((e33 x0 x1 (i5 x2 x0 x1)).symm : (d1 x0 x1 (i5 x2 x0 x1)) = (op (op x0 x1) (op (i5 x2 x0 x1) (op x0 x1)))).trans ((e21 x0 x1 x2) : (op (op x0 x1) (op (i5 x2 x0 x1) (op x0 x1))) = x2))
  have e537 : ∀ (x0 x1 x2 : M), (op x0 (op (i5 x1 (i1 x0 x2) x2) x0)) = x1 := fun x0 x1 x2 => (((e41 x0 (i5 x1 (i1 x0 x2) x2) x2) : (op x0 (op (i5 x1 (i1 x0 x2) x2) x0)) = (d1 (i1 x0 x2) x2 (i5 x1 (i1 x0 x2) x2))).trans ((e534 (i1 x0 x2) x2 x1) : (d1 (i1 x0 x2) x2 (i5 x1 (i1 x0 x2) x2)) = x1))
  have e547 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 (i5 x2 x3 (d3 x3 x0 x1))) = x2 := fun x0 x1 x2 x3 => (((e351 x3 x0 x1 (i5 x2 x3 (d3 x3 x0 x1))).symm : (d1 x0 x1 (i5 x2 x3 (d3 x3 x0 x1))) = (d1 x3 (d3 x3 x0 x1) (i5 x2 x3 (d3 x3 x0 x1)))).trans ((e534 x3 (d3 x3 x0 x1) x2) : (d1 x3 (d3 x3 x0 x1) (i5 x2 x3 (d3 x3 x0 x1))) = x2))
  have e580 : ∀ (x0 x2 x3 : M), (i5 (op x0 (op x3 x0)) (i1 x0 x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(i5 h (i1 x0 x2) x2), (e537 x0 h x2)⟩) (i5 (op x0 (op x3 x0)) (i1 x0 x2) x2) x3 (e537 x0 (op x0 (op x3 x0)) x2)
  obtain ⟨d5, e581⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (i5 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i5 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e583 : ∀ (x0 x1 : M), (op x0 (op (d5 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e581 x1 x0)) : (op x0 (op (d5 x1 x0) x0)) = (op x0 (op (i5 x1 (i1 x0 x1) x1) x0))).trans ((e537 x0 x1 x1) : (op x0 (op (i5 x1 (i1 x0 x1) x1) x0)) = x1))
  have e584 : ∀ (x0 x1 : M), (d5 (op x0 (op x1 x0)) x0) = x1 := fun x0 x1 => (((e581 (op x0 (op x1 x0)) x0) : (d5 (op x0 (op x1 x0)) x0) = (i5 (op x0 (op x1 x0)) (i1 x0 (op x0 (op x1 x0))) (op x0 (op x1 x0)))).trans ((e580 x0 (op x0 (op x1 x0)) x1) : (i5 (op x0 (op x1 x0)) (i1 x0 (op x0 (op x1 x0))) (op x0 (op x1 x0))) = x1))
  have e635 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d5 x2 (op x0 x1))) = x2 := fun x0 x1 x2 => (((e33 x0 x1 (d5 x2 (op x0 x1))).symm : (d1 x0 x1 (d5 x2 (op x0 x1))) = (op (op x0 x1) (op (d5 x2 (op x0 x1)) (op x0 x1)))).trans ((e583 (op x0 x1) x2) : (op (op x0 x1) (op (d5 x2 (op x0 x1)) (op x0 x1))) = x2))
  have e654 : ∀ (x0 x1 x2 : M), (d5 (d1 (i1 x0 x1) x1 x2) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x0)) (e41 x0 x2 x1).symm) : (d5 (d1 (i1 x0 x1) x1 x2) x0) = (d5 (op x0 (op x2 x0)) x0)).trans ((e584 x0 x2) : (d5 (op x0 (op x2 x0)) x0) = x2))
  obtain ⟨d6, e851⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d1 (i1 x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (i1 x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e852 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1 x1) = (d6 x1 x0) := fun x0 x1 => ((e851 x1 x0).symm : (d1 (i1 x0 x1) x1 x1) = (d6 x1 x0))
  have e853 : ∀ (x0 x1 : M), (d5 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e851 x0 x1)) : (d5 (d6 x0 x1) x1) = (d5 (d1 (i1 x1 x0) x0 x0) x1)).trans ((e654 x1 x0 x0) : (d5 (d1 (i1 x1 x0) x0 x0) x1) = x0))
  have e859 : ∀ (x0 x1 x2 : M), (d6 x0 (op x1 x2)) = (d1 x1 x2 x0) := fun x0 x1 x2 => (((e635 x1 x2 (d6 x0 (op x1 x2))).symm : (d6 x0 (op x1 x2)) = (d1 x1 x2 (d5 (d6 x0 (op x1 x2)) (op x1 x2)))).trans ((congrArg (fun (h : M) => (d1 x1 x2 h)) (e853 x0 (op x1 x2))) : (d1 x1 x2 (d5 (d6 x0 (op x1 x2)) (op x1 x2))) = (d1 x1 x2 x0)))
  have e865 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d6 x1 x0) := fun x0 x1 => (((e41 x0 x1 x1) : (op x0 (op x1 x0)) = (d1 (i1 x0 x1) x1 x1)).trans ((e852 x0 x1) : (d1 (i1 x0 x1) x1 x1) = (d6 x1 x0)))
  obtain ⟨d7, e989⟩ : ∃ d7 : M → M → M → M, ∀ (x0 x1 x2 : M), (d7 x0 x1 x2) = (i5 x0 x0 (d3 x0 x1 x2)) := ⟨fun x0 x1 x2 => (i5 x0 x0 (d3 x0 x1 x2)), fun x0 x1 x2 => rfl⟩
  have e991 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d7 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 x1 h)) (e989 x2 x0 x1)) : (d1 x0 x1 (d7 x2 x0 x1)) = (d1 x0 x1 (i5 x2 x2 (d3 x2 x0 x1)))).trans ((e547 x0 x1 x2 x2) : (d1 x0 x1 (i5 x2 x2 (d3 x2 x0 x1))) = x2))
  have e5871 : ∀ (x0 x1 x2 : M), (op x0 (d6 (d1 x1 x0 x2) x0)) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 h)) (e865 x0 (d1 x1 x0 x2)).symm) : (op x0 (d6 (d1 x1 x0 x2) x0)) = (op x0 (op x0 (op (d1 x1 x0 x2) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e859 x2 x1 x0).symm) : (op x0 (op x0 (op (d1 x1 x0 x2) x0))) = (op x0 (op x0 (op (d6 x2 (op x1 x0)) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e865 (op x1 x0) x2).symm) : (op x0 (op x0 (op (d6 x2 (op x1 x0)) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))))).trans ((e12 x0 x1 x2) : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1))
  have e5884 : ∀ (x0 x1 x2 : M), (op x0 (d6 x1 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d6 h x0))) (e991 x2 x0 x1).symm) : (op x0 (d6 x1 x0)) = (op x0 (d6 (d1 x2 x0 (d7 x1 x2 x0)) x0))).trans ((e5871 x0 x2 (d7 x1 x2 x0)) : (op x0 (d6 (d1 x2 x0 (d7 x1 x2 x0)) x0)) = x2))
  intro ua ub
  exact (e5884 ua ua ua).symm.trans (e5884 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op x2 (op x0 x1))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
