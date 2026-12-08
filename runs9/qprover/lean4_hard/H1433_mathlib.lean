import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op (op (op x0 x1) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op (op (op x0 x1) x0) x1)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op c910 (op c900 c900)) (op (op (op c900 c910) c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c900 c900)) (op h c910)) c910)) s2_4) : (op (op (op c910 (op c900 c900)) (op (op (op c900 c910) c900) c910)) c910) = (op (op (op c910 (op c900 c900)) (op (op (op c901 c910) c901) c910)) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op c910 (op c900 c900)) (op (op (op c901 c910) c901) c910)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op (op (op c900 c910) c900) c910) = (op (op (op c901 c910) c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3)
    have s4_8 : (op (op (op c900 c910) c900) c910) = (op (op (op c901 c910) c901) c910) := (hyp : (op (op (op c900 c910) c900) c910) = (op (op (op c901 c910) c901) c910))
    have s4_15 : c900 = c901 := ((((s4_5 c910 c900 c900 c900).symm : c900 = (op (op (op c910 (op c900 c900)) (op (op (op c900 c910) c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c900 c900)) h) c910)) s4_8) : (op (op (op c910 (op c900 c900)) (op (op (op c900 c910) c900) c910)) c910) = (op (op (op c910 (op c900 c900)) (op (op (op c901 c910) c901) c910)) c910))).trans ((s4_5 c910 c900 c900 c901) : (op (op (op c910 (op c900 c900)) (op (op (op c901 c910) c901) c910)) c910) = c901))
    exact (s4_15 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i2 x2 x1) x1) (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3)
    have s6_8 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (op (op (i2 x0 x1) x1) (i2 x0 x1)) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (op (i2 x0 x1) x1) (i2 x0 x1)) x1) = x0)
    have s6_12 : (op (op c910 c900) c900) = (op (op c910 c901) c901) := (hyp : (op (op c910 c900) c900) = (op (op c910 c901) c901))
    have s6_28 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) x3) x0) = (i2 x3 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x2)) h) x0)) (s6_10 x3 x0).symm) : (op (op (op x0 (op x1 x2)) x3) x0) = (op (op (op x0 (op x1 x2)) (op (op (op (i2 x3 x0) x0) (i2 x3 x0)) x0)) x0)).trans ((s6_7 x0 x1 x2 (i2 x3 x0)) : (op (op (op x0 (op x1 x2)) (op (op (op (i2 x3 x0) x0) (i2 x3 x0)) x0)) x0) = (i2 x3 x0)))
    have s6_33 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (i2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x2) x0)) (s6_8 x1 x0).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x2) x0)).trans ((s6_28 x0 (op (i1 x1 x0) x0) (i1 x1 x0) x2) : (op (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x2) x0) = (i2 x2 x0)))
    have s6_43 : (i2 c900 c910) = (i2 c901 c910) := ((((s6_33 c910 c900 c900).symm : (i2 c900 c910) = (op (op (op c910 c900) c900) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s6_12) : (op (op (op c910 c900) c900) c910) = (op (op (op c910 c901) c901) c910))).trans ((s6_33 c910 c901 c901) : (op (op (op c910 c901) c901) c910) = (i2 c901 c910)))
    have s6_49 : c900 = c901 := (((((s6_10 c900 c910).symm : c900 = (op (op (op (i2 c900 c910) c910) (i2 c900 c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op h c910) (i2 c900 c910)) c910)) s6_43) : (op (op (op (i2 c900 c910) c910) (i2 c900 c910)) c910) = (op (op (op (i2 c901 c910) c910) (i2 c900 c910)) c910))).trans ((congrArg (fun (h : M) => (op (op (op (i2 c901 c910) c910) h) c910)) s6_43) : (op (op (op (i2 c901 c910) c910) (i2 c900 c910)) c910) = (op (op (op (i2 c901 c910) c910) (i2 c901 c910)) c910))).trans ((s6_10 c901 c910) : (op (op (op (i2 c901 c910) c910) (i2 c901 c910)) c910) = c901))
    exact (s6_49 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x0) x0) x1) x0 (e6 x1 (op (op x1 x0) x0))
  have j8 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3)
    have s8_10 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op (op (op (i2 x0 x1) x1) (i2 x0 x1)) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (op (i2 x0 x1) x1) (i2 x0 x1)) x1) = x0)
    have s8_16 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s8_47 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) x3) x0) = (i2 x3 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x2)) h) x0)) (s8_12 x3 x0).symm) : (op (op (op x0 (op x1 x2)) x3) x0) = (op (op (op x0 (op x1 x2)) (op (op (op (i2 x3 x0) x0) (i2 x3 x0)) x0)) x0)).trans ((s8_9 x0 x1 x2 (i2 x3 x0)) : (op (op (op x0 (op x1 x2)) (op (op (op (i2 x3 x0) x0) (i2 x3 x0)) x0)) x0) = (i2 x3 x0)))
    have s8_55 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (i2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x2) x0)) (s8_10 x1 x0).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x2) x0)).trans ((s8_47 x0 (op (i1 x1 x0) x0) (i1 x1 x0) x2) : (op (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) x2) x0) = (i2 x2 x0)))
    have s8_81 : (i2 c900 c910) = (i2 c901 c910) := ((((s8_55 c910 c910 c900).symm : (i2 c900 c910) = (op (op (op c910 c910) c900) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s8_16) : (op (op (op c910 c910) c900) c910) = (op (op (op c910 c910) c901) c910))).trans ((s8_55 c910 c910 c901) : (op (op (op c910 c910) c901) c910) = (i2 c901 c910)))
    have s8_88 : c900 = c901 := (((((s8_12 c900 c910).symm : c900 = (op (op (op (i2 c900 c910) c910) (i2 c900 c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op h c910) (i2 c900 c910)) c910)) s8_81) : (op (op (op (i2 c900 c910) c910) (i2 c900 c910)) c910) = (op (op (op (i2 c901 c910) c910) (i2 c900 c910)) c910))).trans ((congrArg (fun (h : M) => (op (op (op (i2 c901 c910) c910) h) c910)) s8_81) : (op (op (op (i2 c901 c910) c910) (i2 c900 c910)) c910) = (op (op (op (i2 c901 c910) c910) (i2 c901 c910)) c910))).trans ((s8_12 c901 c910) : (op (op (op (i2 c901 c910) c910) (i2 c901 c910)) c910) = c901))
    exact (s8_88 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i4 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op (op x1 x1) x0) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op (op x1 x1) x0) x1) x0 (e8 x1 (op (op x1 x1) x0))
  have e10 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3)
  have e16 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x1) x1) x0) = x1)
  have e17 : ∀ (x0 x1 : M), (op (op x0 x0) (i4 x1 x0)) = x1 := fun x0 x1 => ((e8 x0 x1) : (op (op x0 x0) (i4 x1 x0)) = x1)
  have e18 : ∀ (x0 x1 : M), (i4 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((e9 x1 x0) : (i4 (op (op x0 x0) x1) x0) = x1)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) x1), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (d1 x0 x1) := fun x0 x1 => ((e28 x0 x1).symm : (op (op (op x0 x1) x0) x1) = (d1 x0 x1))
  have e76 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (d1 x3 x0)) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x2)) h) x0)) (e29 x3 x0).symm) : (op (op (op x0 (op x1 x2)) (d1 x3 x0)) x0) = (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0)).trans ((e10 x0 x1 x2 x3) : (op (op (op x0 (op x1 x2)) (op (op (op x3 x0) x3) x0)) x0) = x3))
  have e77 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op x1 x2)) (d1 (op x4 x0) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x1 x2)) (d1 h x0)), (e76 x0 x1 x2 h)⟩) (op (op x0 (op x1 x2)) (d1 (op x4 x0) x0)) x4 (e76 x0 x1 x2 (op x4 x0))
  obtain ⟨d2, e78⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x0)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e81 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e78 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op (op x0 x1) (op x0 x1))) (d1 (op x0 x1) x1))).trans ((e77 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op x0 x1) (op x0 x1))) (d1 (op x0 x1) x1)) = x0))
  have e82 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x2)) (d1 (op x3 x0) x0)) = x3 := fun x0 x1 x2 x3 => ((e77 x0 x1 x2 x3) : (op (op x0 (op x1 x2)) (d1 (op x3 x0) x0)) = x3)
  have e108 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 (i4 x1 x0)) := fun x0 x1 => (((e81 (op x0 x0) (i4 x1 x0)).symm : (op x0 x0) = (d2 (op (op x0 x0) (i4 x1 x0)) (i4 x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (i4 x1 x0))) (e17 x0 x1)) : (d2 (op (op x0 x0) (i4 x1 x0)) (i4 x1 x0)) = (d2 x1 (i4 x1 x0))))
  have e130 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (d1 (op x2 x0) x0))) (e17 x0 x1).symm) : (op (op x0 x1) (d1 (op x2 x0) x0)) = (op (op x0 (op (op x0 x0) (i4 x1 x0))) (d1 (op x2 x0) x0))).trans ((e82 x0 (op x0 x0) (i4 x1 x0) x2) : (op (op x0 (op (op x0 x0) (i4 x1 x0))) (d1 (op x2 x0) x0)) = x2))
  have e295 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = (i3 x0 x1) := fun x0 x1 => (((e16 x1 (d1 (op x0 x1) x1)).symm : (d1 (op x0 x1) x1) = (i3 (op (op x1 (d1 (op x0 x1) x1)) (d1 (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e130 x1 (d1 (op x0 x1) x1) x0)) : (i3 (op (op x1 (d1 (op x0 x1) x1)) (d1 (op x0 x1) x1)) x1) = (i3 x0 x1)))
  have e299 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = (i4 x0 x1) := fun x0 x1 => (((e18 x1 (d1 (op x0 x1) x1)).symm : (d1 (op x0 x1) x1) = (i4 (op (op x1 x1) (d1 (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (i4 h x1)) (e130 x1 x1 x0)) : (i4 (op (op x1 x1) (d1 (op x0 x1) x1)) x1) = (i4 x0 x1)))
  have e343 : ∀ (x0 x1 : M), (i3 x0 x1) = (i4 x0 x1) := fun x0 x1 => (((e295 x0 x1).symm : (i3 x0 x1) = (d1 (op x0 x1) x1)).trans ((e299 x0 x1) : (d1 (op x0 x1) x1) = (i4 x0 x1)))
  have e344 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => (((e343 (op (op x0 x1) x1) x0).symm : (i4 (op (op x0 x1) x1) x0) = (i3 (op (op x0 x1) x1) x0)).trans ((e16 x0 x1) : (i3 (op (op x0 x1) x1) x0) = x1))
  have e357 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e108 x0 (op (op x0 x1) x1)) : (op x0 x0) = (d2 (op (op x0 x1) x1) (i4 (op (op x0 x1) x1) x0))).trans ((congrArg (fun (h : M) => (d2 (op (op x0 x1) x1) h)) (e344 x0 x1)) : (d2 (op (op x0 x1) x1) (i4 (op (op x0 x1) x1) x0)) = (d2 (op (op x0 x1) x1) x1))).trans ((e81 (op x0 x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op x0 x1)))
  have e372 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x0)) = x1 := fun x0 x1 => (((e357 (op x0 x0) (i4 x1 x0)) : (op (op x0 x0) (op x0 x0)) = (op (op x0 x0) (i4 x1 x0))).trans ((e17 x0 x1) : (op (op x0 x0) (i4 x1 x0)) = x1))
  intro ua ub
  exact (e372 ua ua).symm.trans (e372 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op (op (op x0 x1) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
