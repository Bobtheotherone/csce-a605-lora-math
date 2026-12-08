import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op x2 x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 c900)) (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 c910)))) s2_4) : (op c910 (op (op c900 (op c910 c900)) (op c900 c910))) = (op c910 (op (op c901 (op c910 c901)) (op c900 c910))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 (op c910 c901)) (op c900 c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s4_8 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s4_12 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s4_6 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s4_22 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_12 c910 c900 c900).symm : (i1 c900 c910) = (op c910 (op c900 (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_8) : (op c910 (op c900 (op c900 c910))) = (op c910 (op c901 (op c901 c910))))).trans ((s4_12 c910 c901 c901) : (op c910 (op c901 (op c901 c910))) = (i1 c901 c910)))
    have s4_26 : c900 = c901 := (((((s4_6 c900 c910).symm : c900 = (op (i1 c900 c910) (op c910 (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (op c910 (i1 c900 c910)))) s4_22) : (op (i1 c900 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op c910 h))) s4_22) : (op (i1 c901 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c901 c910))))).trans ((s4_6 c901 c910) : (op (i1 c901 c910) (op c910 (i1 c901 c910))) = c901))
    exact (s4_26 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op (i2 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x0 x1)) x1) x0 (e4 x1 (op x0 (op x0 x1)))
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s6_12 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s6_21 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s6_8 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s6_7 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s6_36 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_21 c910 c900 c910).symm : (i1 c900 c910) = (op c910 (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op c910 h)) s6_12) : (op c910 (op c900 (op c910 c910))) = (op c910 (op c901 (op c910 c910))))).trans ((s6_21 c910 c901 c910) : (op c910 (op c901 (op c910 c910))) = (i1 c901 c910)))
    have s6_39 : c900 = c901 := (((((s6_8 c900 c910).symm : c900 = (op (i1 c900 c910) (op c910 (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (op c910 (i1 c900 c910)))) s6_36) : (op (i1 c900 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op c910 h))) s6_36) : (op (i1 c901 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c901 c910))))).trans ((s6_8 c901 c910) : (op (i1 c901 c910) (op c910 (i1 c901 c910))) = c901))
    exact (s6_39 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x1 x1)) x1) x0 (e6 x1 (op x0 (op x1 x1)))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 c911)) = (op c901 (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s8_16 : (op c900 (op c910 c911)) = (op c901 (op c910 c911)) := (hyp : (op c900 (op c910 c911)) = (op c901 (op c910 c911)))
    have s8_29 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s8_10 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s8_9 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s8_47 : (i1 c900 c911) = (i1 c901 c911) := ((((s8_29 c911 c900 c910).symm : (i1 c900 c911) = (op c911 (op c900 (op c910 c911)))).trans ((congrArg (fun (h : M) => (op c911 h)) s8_16) : (op c911 (op c900 (op c910 c911))) = (op c911 (op c901 (op c910 c911))))).trans ((s8_29 c911 c901 c910) : (op c911 (op c901 (op c910 c911))) = (i1 c901 c911)))
    have s8_50 : c900 = c901 := (((((s8_10 c900 c911).symm : c900 = (op (i1 c900 c911) (op c911 (i1 c900 c911)))).trans ((congrArg (fun (h : M) => (op h (op c911 (i1 c900 c911)))) s8_47) : (op (i1 c900 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c900 c911))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c911) (op c911 h))) s8_47) : (op (i1 c901 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c901 c911))))).trans ((s8_10 c901 c911) : (op (i1 c901 c911) (op c911 (i1 c901 c911))) = c901))
    exact (s8_50 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i4 x3 x1 x2) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op x0 (op x1 x2)) x1 x2) x0 (e8 x1 x2 (op x0 (op x1 x2)))
  have j10 : ∀ (c910 c900 c901 : M), (op c910 (op c900 c900)) = (op c910 (op c901 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s10_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1)
    have s10_12 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s10_13 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
    have s10_16 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 x1)) = x0)
    have s10_17 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x1 x1)) x1) = x0)
    have s10_18 : ∀ (x0 x1 x2 : M), (op (i4 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e8 x1 x2 x0) : (op (i4 x0 x1 x2) (op x1 x2)) = x0)
    have s10_19 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (i4 (op x0 (op x1 x2)) x1 x2) = x0)
    have s10_25 : ∀ (x0 x1 x2 : M), (op (i4 x0 (i3 x1 x2) (op x2 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i4 x0 (i3 x1 x2) (op x2 x2)) h)) (s10_16 x1 x2).symm) : (op (i4 x0 (i3 x1 x2) (op x2 x2)) x1) = (op (i4 x0 (i3 x1 x2) (op x2 x2)) (op (i3 x1 x2) (op x2 x2)))).trans ((s10_18 x0 (i3 x1 x2) (op x2 x2)) : (op (i4 x0 (i3 x1 x2) (op x2 x2)) (op (i3 x1 x2) (op x2 x2))) = x0))
    have s10_26 : ∀ (x0 x1 : M), (i4 x0 x1 x1) = (i3 x0 x1) := fun x0 x1 => (((s10_17 (i4 x0 x1 x1) x1).symm : (i4 x0 x1 x1) = (i3 (op (i4 x0 x1 x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (s10_18 x0 x1 x1)) : (i3 (op (i4 x0 x1 x1) (op x1 x1)) x1) = (i3 x0 x1)))
    have s10_33 : ∀ (x0 x1 : M), (i4 x0 x1 (i1 x0 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h x1 (i1 x0 x1))) (s10_12 x0 x1).symm) : (i4 x0 x1 (i1 x0 x1)) = (i4 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1))).trans ((s10_19 (i1 x0 x1) x1 (i1 x0 x1)) : (i4 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1)) = (i1 x0 x1)))
    have s10_64 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s10_12 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s10_11 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s10_94 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (s10_25 x2 x0 x0).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op (i4 x2 (i3 x0 x0) (op x0 x0)) x0)))).trans ((s10_64 x0 x1 (i4 x2 (i3 x0 x0) (op x0 x0))) : (op x0 (op x1 (op (i4 x2 (i3 x0 x0) (op x0 x0)) x0))) = (i1 x1 x0)))
    have s10_126 : ∀ (x0 x1 : M), (i1 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x0)) (s10_94 x1 x0 x1).symm) : (i1 (i1 x0 x1) x0) = (i1 (op x1 (op x0 x1)) x0)).trans ((s10_13 x1 x0) : (i1 (op x1 (op x0 x1)) x0) = x1))
    have s10_139 : ∀ (x0 x1 : M), (i1 x0 (i3 x1 x0)) = x1 := fun x0 x1 => (((s10_94 (i3 x1 x0) x0 x0).symm : (i1 x0 (i3 x1 x0)) = (op (i3 x1 x0) (op x0 x0))).trans ((s10_16 x1 x0) : (op (i3 x1 x0) (op x0 x0)) = x1))
    have s10_140 : ∀ (x0 x1 : M), (i4 x0 (i3 x1 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i4 x0 (i3 x1 x0) h)) (s10_139 x0 x1).symm) : (i4 x0 (i3 x1 x0) x1) = (i4 x0 (i3 x1 x0) (i1 x0 (i3 x1 x0)))).trans ((s10_33 x0 (i3 x1 x0)) : (i4 x0 (i3 x1 x0) (i1 x0 (i3 x1 x0))) = (i1 x0 (i3 x1 x0)))).trans ((s10_139 x0 x1) : (i1 x0 (i3 x1 x0)) = x1))
    have s10_141 : ∀ (x0 x1 : M), (i1 x0 x1) = (i3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (s10_139 x1 x0).symm) : (i1 x0 x1) = (i1 (i1 x1 (i3 x0 x1)) x1)).trans ((s10_126 x1 (i3 x0 x1)) : (i1 (i1 x1 (i3 x0 x1)) x1) = (i3 x0 x1)))
    have s10_150 : ∀ (x0 x1 : M), (i3 (i3 x0 x1) x0) = x1 := fun x0 x1 => ((((s10_141 (i3 x0 x1) x0).symm : (i3 (i3 x0 x1) x0) = (i1 (i3 x0 x1) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (s10_141 x0 x1).symm) : (i1 (i3 x0 x1) x0) = (i1 (i1 x0 x1) x0))).trans ((s10_126 x0 x1) : (i1 (i1 x0 x1) x0) = x1))
    have s10_153 : ∀ (x0 x1 : M), (i3 x0 (i3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i3 x1 x0))) (s10_150 x1 x0).symm) : (i3 x0 (i3 x1 x0)) = (i3 (i3 (i3 x1 x0) x1) (i3 x1 x0))).trans ((s10_150 (i3 x1 x0) x1) : (i3 (i3 (i3 x1 x0) x1) (i3 x1 x0)) = x1))
    have s10_156 : ∀ (x0 : M), (i3 x0 (op x0 x0)) = x0 := fun x0 => (((((s10_141 x0 (op x0 x0)).symm : (i3 x0 (op x0 x0)) = (i1 x0 (op x0 x0))).trans ((s10_94 (op x0 x0) x0 x0).symm : (i1 x0 (op x0 x0)) = (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (s10_140 x0 (op x0 x0)).symm) : (op (op x0 x0) (op x0 x0)) = (op (i4 x0 (i3 (op x0 x0) x0) (op x0 x0)) (op x0 x0)))).trans ((s10_25 x0 (op x0 x0) x0) : (op (i4 x0 (i3 (op x0 x0) x0) (op x0 x0)) (op x0 x0)) = x0))
    have s10_157 : ∀ (x0 x1 : M), (op (i3 x0 x1) x1) = x0 := fun x0 x1 => (((((((congrArg (fun (h : M) => (op h x1)) (s10_26 x0 x1).symm) : (op (i3 x0 x1) x1) = (op (i4 x0 x1 x1) x1)).trans ((congrArg (fun (h : M) => (op (i4 x0 x1 h) x1)) (s10_156 x1).symm) : (op (i4 x0 x1 x1) x1) = (op (i4 x0 x1 (i3 x1 (op x1 x1))) x1))).trans ((congrArg (fun (h : M) => (op (i4 x0 x1 h) x1)) (s10_141 x1 (op x1 x1)).symm) : (op (i4 x0 x1 (i3 x1 (op x1 x1))) x1) = (op (i4 x0 x1 (i1 x1 (op x1 x1))) x1))).trans ((congrArg (fun (h : M) => (op (i4 x0 x1 h) x1)) (s10_94 (op x1 x1) x1 x1).symm) : (op (i4 x0 x1 (i1 x1 (op x1 x1))) x1) = (op (i4 x0 x1 (op (op x1 x1) (op x1 x1))) x1))).trans ((congrArg (fun (h : M) => (op (i4 x0 h (op (op x1 x1) (op x1 x1))) x1)) (s10_156 x1).symm) : (op (i4 x0 x1 (op (op x1 x1) (op x1 x1))) x1) = (op (i4 x0 (i3 x1 (op x1 x1)) (op (op x1 x1) (op x1 x1))) x1))).trans ((s10_25 x0 x1 (op x1 x1)) : (op (i4 x0 (i3 x1 (op x1 x1)) (op (op x1 x1) (op x1 x1))) x1) = x0))
    have s10_159 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((((s10_156 (op x0 x1)).symm : (op x0 x1) = (i3 (op x0 x1) (op (op x0 x1) (op x0 x1)))).trans ((congrArg (fun (h : M) => (i3 (op x0 x1) h)) (s10_94 (op x0 x1) x0 x1)) : (i3 (op x0 x1) (op (op x0 x1) (op x0 x1))) = (i3 (op x0 x1) (i1 x0 (op x0 x1))))).trans ((congrArg (fun (h : M) => (i3 (op x0 x1) h)) (s10_141 x0 (op x0 x1))) : (i3 (op x0 x1) (i1 x0 (op x0 x1))) = (i3 (op x0 x1) (i3 x0 (op x0 x1))))).trans ((s10_153 (op x0 x1) x0) : (i3 (op x0 x1) (i3 x0 (op x0 x1))) = x0))
    have s10_164 : ∀ (x0 x1 : M), (i3 x0 x1) = x0 := fun x0 x1 => (((s10_159 (i3 x0 x1) x1).symm : (i3 x0 x1) = (op (i3 x0 x1) x1)).trans ((s10_157 x0 x1) : (op (i3 x0 x1) x1) = x0))
    have s10_165 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((s10_164 x0 x0).symm : x0 = (i3 x0 x0)).trans ((congrArg (fun (h : M) => (i3 h x0)) (s10_164 x0 x1).symm) : (i3 x0 x0) = (i3 (i3 x0 x1) x0))).trans ((s10_150 x0 x1) : (i3 (i3 x0 x1) x0) = x1))
    exact (((s10_165 c900 c900).symm : c900 = c900).trans ((s10_165 c900 c901) : c900 = c901))
  obtain ⟨i5, e10⟩ : ∃ i5 : M → M → M, ∀ (x1 x2 : M), (op x1 (op (i5 x2 x1) (i5 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x0 x0))) (fun a b h => j10 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x0 x0))) (fun a b h => j10 x1 a b h) x2)⟩
  have e11 : ∀ (x0 x1 : M), (i5 (op x1 (op x0 x0)) x1) = x0 := fun x0 x1 => j10 x1 (i5 (op x1 (op x0 x0)) x1) x0 (e10 x1 (op x1 (op x0 x0)))
  have e12 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1)
  have e13 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e15 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0)
  have e16 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x0 x1)) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 x1)) = x0)
  have e18 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x1 x1)) x1) = x0)
  have e19 : ∀ (x0 x1 x2 : M), (op (i4 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e8 x1 x2 x0) : (op (i4 x0 x1 x2) (op x1 x2)) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (i4 (op x0 (op x1 x2)) x1 x2) = x0)
  have e22 : ∀ (x0 x1 : M), (i5 (op x0 (op x1 x1)) x0) = x1 := fun x0 x1 => ((e11 x1 x0) : (i5 (op x0 (op x1 x1)) x0) = x1)
  have e30 : ∀ (x0 x2 : M), (op (i5 (op x0 x2) x0) (i5 (op x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i5 (op x0 h) x0)) (fun (h : M) => ⟨(op h h), (e22 x0 h)⟩) (op (i5 (op x0 x2) x0) (i5 (op x0 x2) x0)) x2 (e22 x0 (i5 (op x0 x2) x0))
  have e31 : ∀ (x0 x1 : M), (op (i5 (op x0 x1) x0) (i5 (op x0 x1) x0)) = x1 := fun x0 x1 => ((e30 x0 x1) : (op (i5 (op x0 x1) x0) (i5 (op x0 x1) x0)) = x1)
  have e32 : ∀ (x0 x1 : M), (i5 x0 (i3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i5 h (i3 x0 x1))) (e17 x0 x1).symm) : (i5 x0 (i3 x0 x1)) = (i5 (op (i3 x0 x1) (op x1 x1)) (i3 x0 x1))).trans ((e22 (i3 x0 x1) x1) : (i5 (op (i3 x0 x1) (op x1 x1)) (i3 x0 x1)) = x1))
  have e38 : ∀ (x0 x1 x2 : M), (op (i3 x0 (i5 (op x1 x2) x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i3 x0 (i5 (op x1 x2) x1)) h)) (e31 x1 x2).symm) : (op (i3 x0 (i5 (op x1 x2) x1)) x2) = (op (i3 x0 (i5 (op x1 x2) x1)) (op (i5 (op x1 x2) x1) (i5 (op x1 x2) x1)))).trans ((e17 x0 (i5 (op x1 x2) x1)) : (op (i3 x0 (i5 (op x1 x2) x1)) (op (i5 (op x1 x2) x1) (i5 (op x1 x2) x1))) = x0))
  have e46 : ∀ (x0 x1 : M), (i4 x0 x1 x1) = (i3 x0 x1) := fun x0 x1 => (((e18 (i4 x0 x1 x1) x1).symm : (i4 x0 x1 x1) = (i3 (op (i4 x0 x1 x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e19 x0 x1 x1)) : (i3 (op (i4 x0 x1 x1) (op x1 x1)) x1) = (i3 x0 x1)))
  have e58 : ∀ (x0 x1 : M), (i4 x0 x1 (i1 x0 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h x1 (i1 x0 x1))) (e13 x0 x1).symm) : (i4 x0 x1 (i1 x0 x1)) = (i4 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1))).trans ((e20 (i1 x0 x1) x1 (i1 x0 x1)) : (i4 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1)) = (i1 x0 x1)))
  have e64 : ∀ (x0 x1 : M), (i4 x0 (i2 x0 x1) x1) = (i2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h (i2 x0 x1) x1)) (e15 x0 x1).symm) : (i4 x0 (i2 x0 x1) x1) = (i4 (op (i2 x0 x1) (op (i2 x0 x1) x1)) (i2 x0 x1) x1)).trans ((e20 (i2 x0 x1) (i2 x0 x1) x1) : (i4 (op (i2 x0 x1) (op (i2 x0 x1) x1)) (i2 x0 x1) x1) = (i2 x0 x1)))
  have e70 : ∀ (x1 x2 x3 : M), (i3 (op x3 x2) (i5 (op x1 x2) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(i3 h (i5 (op x1 x2) x1)), (e38 h x1 x2)⟩) (i3 (op x3 x2) (i5 (op x1 x2) x1)) x3 (e38 (op x3 x2) x1 x2)
  obtain ⟨d1, e71⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i3 x0 (i5 (op x0 x1) x0)) := ⟨fun x0 x1 => (i3 x0 (i5 (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e73 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e71 x0 x1)) : (op (d1 x0 x1) x1) = (op (i3 x0 (i5 (op x0 x1) x0)) x1)).trans ((e38 x0 x0 x1) : (op (i3 x0 (i5 (op x0 x1) x0)) x1) = x0))
  have e74 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e71 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (i3 (op x0 x1) (i5 (op (op x0 x1) x1) (op x0 x1)))).trans ((e70 (op x0 x1) x1 x0) : (i3 (op x0 x1) (i5 (op (op x0 x1) x1) (op x0 x1))) = x0))
  have e90 : ∀ (x0 x1 x2 : M), (op (i4 x0 (d1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i4 x0 (d1 x1 x2) x2) h)) (e73 x1 x2).symm) : (op (i4 x0 (d1 x1 x2) x2) x1) = (op (i4 x0 (d1 x1 x2) x2) (op (d1 x1 x2) x2))).trans ((e19 x0 (d1 x1 x2) x2) : (op (i4 x0 (d1 x1 x2) x2) (op (d1 x1 x2) x2)) = x0))
  have e91 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (i4 x0 x1 x2) := fun x0 x1 x2 => (((e20 (d1 x0 (op x1 x2)) x1 x2).symm : (d1 x0 (op x1 x2)) = (i4 (op (d1 x0 (op x1 x2)) (op x1 x2)) x1 x2)).trans ((congrArg (fun (h : M) => (i4 h x1 x2)) (e73 x0 (op x1 x2))) : (i4 (op (d1 x0 (op x1 x2)) (op x1 x2)) x1 x2) = (i4 x0 x1 x2)))
  have e127 : ∀ (x0 x1 x2 : M), (i4 x0 (d1 x1 x2) x2) = (d1 x0 x1) := fun x0 x1 x2 => (((e74 (i4 x0 (d1 x1 x2) x2) x1).symm : (i4 x0 (d1 x1 x2) x2) = (d1 (op (i4 x0 (d1 x1 x2) x2) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e90 x0 x1 x2)) : (d1 (op (i4 x0 (d1 x1 x2) x2) x1) x1) = (d1 x0 x1)))
  have e226 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e13 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((e12 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
  have e269 : ∀ (x0 x1 : M), (i2 (i1 x0 x0) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op x1 x0))) (e226 x0 x0 x1).symm) : (i2 (i1 x0 x0) (op x1 x0)) = (i2 (op x0 (op x0 (op x1 x0))) (op x1 x0))).trans ((e16 x0 (op x1 x0)) : (i2 (op x0 (op x0 (op x1 x0))) (op x1 x0)) = x0))
  have e271 : ∀ (x0 x1 : M), (i1 (i3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e226 x1 (i3 x0 x1) x1).symm : (i1 (i3 x0 x1) x1) = (op x1 (op (i3 x0 x1) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e17 x0 x1)) : (op x1 (op (i3 x0 x1) (op x1 x1))) = (op x1 x0)))
  have e285 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e73 x2 x0).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op (d1 x2 x0) x0)))).trans ((e226 x0 x1 (d1 x2 x0)) : (op x0 (op x1 (op (d1 x2 x0) x0))) = (i1 x1 x0)))
  have e300 : ∀ (x0 x1 : M), (i2 (i1 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (i1 x0 x0) h)) (e73 x1 x0).symm) : (i2 (i1 x0 x0) x1) = (i2 (i1 x0 x0) (op (d1 x1 x0) x0))).trans ((e269 x0 (d1 x1 x0)) : (i2 (i1 x0 x0) (op (d1 x1 x0) x0)) = x0))
  have e305 : ∀ (x0 x1 : M), (i4 (i1 x0 x0) x0 x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i4 (i1 x0 x0) h x1)) (e300 x0 x1).symm) : (i4 (i1 x0 x0) x0 x1) = (i4 (i1 x0 x0) (i2 (i1 x0 x0) x1) x1)).trans ((e64 (i1 x0 x0) x1) : (i4 (i1 x0 x0) (i2 (i1 x0 x0) x1) x1) = (i2 (i1 x0 x0) x1))).trans ((e300 x0 x1) : (i2 (i1 x0 x0) x1) = x0))
  have e364 : ∀ (x0 x1 x2 : M), (i1 x0 (i4 x1 x0 x2)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 x0 h)) (e91 x1 x0 x2).symm) : (i1 x0 (i4 x1 x0 x2)) = (i1 x0 (d1 x1 (op x0 x2)))).trans ((e285 (d1 x1 (op x0 x2)) x0 x2).symm : (i1 x0 (d1 x1 (op x0 x2))) = (op (d1 x1 (op x0 x2)) (op x0 x2)))).trans ((e73 x1 (op x0 x2)) : (op (d1 x1 (op x0 x2)) (op x0 x2)) = x1))
  have e375 : ∀ (x0 x1 : M), (i1 x0 (i3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e46 x1 x0).symm) : (i1 x0 (i3 x1 x0)) = (i1 x0 (i4 x1 x0 x0))).trans ((e364 x0 x1 x0) : (i1 x0 (i4 x1 x0 x0)) = x1))
  have e376 : ∀ (x0 x1 : M), (i1 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e58 x1 x0).symm) : (i1 x0 (i1 x1 x0)) = (i1 x0 (i4 x1 x0 (i1 x1 x0)))).trans ((e364 x0 x1 (i1 x1 x0)) : (i1 x0 (i4 x1 x0 (i1 x1 x0))) = x1))
  have e380 : ∀ (x0 x2 : M), (i3 (i1 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(i3 h x0), (e375 x0 h)⟩) (i3 (i1 x0 x2) x0) x2 (e375 x0 (i1 x0 x2))
  have e381 : ∀ (x0 x1 : M), (i3 (i1 x0 x1) x0) = x1 := fun x0 x1 => ((e380 x0 x1) : (i3 (i1 x0 x1) x0) = x1)
  have e386 : ∀ (x0 x1 : M), (i5 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i5 (i1 x0 x1) h)) (e381 x0 x1).symm) : (i5 (i1 x0 x1) x1) = (i5 (i1 x0 x1) (i3 (i1 x0 x1) x0))).trans ((e32 (i1 x0 x1) x0) : (i5 (i1 x0 x1) (i3 (i1 x0 x1) x0)) = x0))
  have e405 : ∀ (x0 x1 : M), (i1 (i3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (i3 x0 x1) h)) (e375 x1 x0).symm) : (i1 (i3 x0 x1) x0) = (i1 (i3 x0 x1) (i1 x1 (i3 x0 x1)))).trans ((e376 (i3 x0 x1) x1) : (i1 (i3 x0 x1) (i1 x1 (i3 x0 x1))) = x1))
  have e406 : ∀ (x0 x1 : M), (i1 x0 x1) = (i3 x0 x1) := fun x0 x1 => (((e381 x1 (i1 x0 x1)).symm : (i1 x0 x1) = (i3 (i1 x1 (i1 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e376 x1 x0)) : (i3 (i1 x1 (i1 x0 x1)) x1) = (i3 x0 x1)))
  have e434 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((e271 x0 x0).symm : (op x0 x0) = (i1 (i3 x0 x0) x0)).trans ((e405 x0 x0) : (i1 (i3 x0 x0) x0) = x0))
  have e436 : ∀ (x0 x1 : M), (i3 x0 x1) = (i5 x1 x0) := fun x0 x1 => (((e386 (i3 x0 x1) x0).symm : (i3 x0 x1) = (i5 (i1 (i3 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (i5 h x0)) (e405 x0 x1)) : (i5 (i1 (i3 x0 x1) x0) x0) = (i5 x1 x0)))
  have e437 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e434 x0).symm) : (d1 x0 x0) = (d1 (op x0 x0) x0)).trans ((e74 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e439 : ∀ (x0 x1 : M), (i3 x0 x1) = (d1 x0 x1) := fun x0 x1 => ((((e46 x0 x1).symm : (i3 x0 x1) = (i4 x0 x1 x1)).trans ((e91 x0 x1 x1).symm : (i4 x0 x1 x1) = (d1 x0 (op x1 x1)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e434 x1)) : (d1 x0 (op x1 x1)) = (d1 x0 x1)))
  have e442 : ∀ (x0 x1 : M), (op x0 x1) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e434 x1).symm) : (op x0 x1) = (op x0 (op x1 x1))).trans ((e285 x0 x1 x1) : (op x0 (op x1 x1)) = (i1 x1 x0)))
  have e467 : ∀ (x0 x1 : M), (i5 x0 x1) = (d1 x1 x0) := fun x0 x1 => (((e436 x1 x0).symm : (i5 x0 x1) = (i3 x1 x0)).trans ((e439 x1 x0) : (i3 x1 x0) = (d1 x1 x0)))
  have e468 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1 x0) := fun x0 x1 => (((((e442 x0 x1) : (op x0 x1) = (i1 x1 x0)).trans ((e406 x1 x0) : (i1 x1 x0) = (i3 x1 x0))).trans ((e436 x1 x0) : (i3 x1 x0) = (i5 x0 x1))).trans ((e467 x0 x1) : (i5 x0 x1) = (d1 x1 x0)))
  have e469 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((e468 (d1 x1 x0) x0).symm : (d1 x0 (d1 x1 x0)) = (op (d1 x1 x0) x0)).trans ((e73 x1 x0) : (op (d1 x1 x0) x0) = x1))
  have e470 : ∀ (x0 x2 : M), (d1 (d1 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d1 h x0), (e469 x0 h)⟩) (d1 (d1 x0 x2) x0) x2 (e469 x0 (d1 x0 x2))
  have e471 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x0) = x1 := fun x0 x1 => ((e470 x0 x1) : (d1 (d1 x0 x1) x0) = x1)
  have e475 : ∀ (x0 x1 : M), (i4 x0 x0 x1) = x0 := fun x0 x1 => ((((((congrArg (fun (h : M) => (i4 h x0 x1)) (e437 x0).symm) : (i4 x0 x0 x1) = (i4 (d1 x0 x0) x0 x1)).trans ((congrArg (fun (h : M) => (i4 h x0 x1)) (e467 x0 x0).symm) : (i4 (d1 x0 x0) x0 x1) = (i4 (i5 x0 x0) x0 x1))).trans ((congrArg (fun (h : M) => (i4 h x0 x1)) (e436 x0 x0).symm) : (i4 (i5 x0 x0) x0 x1) = (i4 (i3 x0 x0) x0 x1))).trans ((congrArg (fun (h : M) => (i4 h x0 x1)) (e406 x0 x0).symm) : (i4 (i3 x0 x0) x0 x1) = (i4 (i1 x0 x0) x0 x1))).trans ((e305 x0 x1) : (i4 (i1 x0 x0) x0 x1) = x0))
  have e476 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => ((((e475 (d1 x0 x1) x1).symm : (d1 x0 x1) = (i4 (d1 x0 x1) (d1 x0 x1) x1)).trans ((e127 (d1 x0 x1) x0 x1) : (i4 (d1 x0 x1) (d1 x0 x1) x1) = (d1 (d1 x0 x1) x0))).trans ((e471 x0 x1) : (d1 (d1 x0 x1) x0) = x1))
  have e477 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e476 x0 x0).symm : x0 = (d1 x0 x0)).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e476 x1 x0).symm) : (d1 x0 x0) = (d1 x0 (d1 x1 x0)))).trans ((e469 x0 x1) : (d1 x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e477 ua ua).symm.trans (e477 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
