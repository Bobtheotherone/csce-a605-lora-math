import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x0) (op x1 x2)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x0) (op x1 x2)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1)
    have s2_4 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c910) c900) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op h (op c910 c900)) c910)) s2_4) : (op (op (op (op c910 c910) c900) (op c910 c900)) c910) = (op (op (op (op c910 c910) c901) (op c910 c900)) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op (op c910 c910) c901) (op c910 c900)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 x1) x0) x1) x0 (e2 x1 (op (op x1 x1) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op x0 x0) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 x0) (i1 x1 x0)) = x1)
    have s4_8 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s4_6 x1 x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 x1) (i1 x0 x1)) (op x1 x2)) x1)).trans ((s4_5 x1 (i1 x0 x1) x2) : (op (op (op (op x1 x1) (i1 x0 x1)) (op x1 x2)) x1) = (i1 x0 x1)))
    have s4_15 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_9 c900 c910 c900).symm : (i1 c900 c910) = (op (op c900 (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s4_8) : (op (op c900 (op c910 c900)) c910) = (op (op c901 (op c910 c901)) c910))).trans ((s4_9 c901 c910 c901) : (op (op c901 (op c910 c901)) c910) = (i1 c901 c910)))
    have s4_19 : c900 = c901 := ((((s4_6 c910 c900).symm : c900 = (op (op c910 c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op c910 c910) h)) s4_15) : (op (op c910 c910) (i1 c900 c910)) = (op (op c910 c910) (i1 c901 c910)))).trans ((s4_6 c910 c901) : (op (op c910 c910) (i1 c901 c910)) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x0)) x1) x0 (e4 x1 (op x0 (op x1 x0)))
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (op x0 x0) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 x0) (i1 x1 x0)) = x1)
    have s6_12 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s6_16 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s6_8 x1 x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 x1) (i1 x0 x1)) (op x1 x2)) x1)).trans ((s6_7 x1 (i1 x0 x1) x2) : (op (op (op (op x1 x1) (i1 x0 x1)) (op x1 x2)) x1) = (i1 x0 x1)))
    have s6_27 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_16 c900 c910 c910).symm : (i1 c900 c910) = (op (op c900 (op c910 c910)) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s6_12) : (op (op c900 (op c910 c910)) c910) = (op (op c901 (op c910 c910)) c910))).trans ((s6_16 c901 c910 c910) : (op (op c901 (op c910 c910)) c910) = (i1 c901 c910)))
    have s6_31 : c900 = c901 := ((((s6_8 c910 c900).symm : c900 = (op (op c910 c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op c910 c910) h)) s6_27) : (op (op c910 c910) (i1 c900 c910)) = (op (op c910 c910) (i1 c901 c910)))).trans ((s6_8 c910 c901) : (op (op c910 c910) (i1 c901 c910)) = c901))
    exact (s6_31 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x1 x1)) x1) x0 (e6 x1 (op x0 (op x1 x1)))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 c911)) = (op c901 (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (op x0 x0) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 x0) (i1 x1 x0)) = x1)
    have s8_16 : (op c900 (op c910 c911)) = (op c901 (op c910 c911)) := (hyp : (op c900 (op c910 c911)) = (op c901 (op c910 c911)))
    have s8_21 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s8_10 x1 x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 x1) (i1 x0 x1)) (op x1 x2)) x1)).trans ((s8_9 x1 (i1 x0 x1) x2) : (op (op (op (op x1 x1) (i1 x0 x1)) (op x1 x2)) x1) = (i1 x0 x1)))
    have s8_37 : (i1 c900 c910) = (i1 c901 c910) := ((((s8_21 c900 c910 c911).symm : (i1 c900 c910) = (op (op c900 (op c910 c911)) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s8_16) : (op (op c900 (op c910 c911)) c910) = (op (op c901 (op c910 c911)) c910))).trans ((s8_21 c901 c910 c911) : (op (op c901 (op c910 c911)) c910) = (i1 c901 c910)))
    have s8_41 : c900 = c901 := ((((s8_10 c910 c900).symm : c900 = (op (op c910 c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op c910 c910) h)) s8_37) : (op (op c910 c910) (i1 c900 c910)) = (op (op c910 c910) (i1 c901 c910)))).trans ((s8_10 c910 c901) : (op (op c910 c910) (i1 c901 c910)) = c901))
    exact (s8_41 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i4 x3 x1 x2) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op x0 (op x1 x2)) x1 x2) x0 (e8 x1 x2 (op x0 (op x1 x2)))
  have e10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x1) (op x0 x2)) x0) = x1)
  have e11 : ∀ (x0 x1 : M), (op (op x0 x0) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 x0) (i1 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x0) x1) x0) = x1)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x0)) x1) = x0)
  have e15 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 x1)) = x0)
  have e16 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x1 x1)) x1) = x0)
  have e17 : ∀ (x0 x1 x2 : M), (op (i4 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e8 x1 x2 x0) : (op (i4 x0 x1 x2) (op x1 x2)) = x0)
  have e18 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (i4 (op x0 (op x1 x2)) x1 x2) = x0)
  have e27 : ∀ (x0 x1 x2 : M), (op (i4 x0 (op x1 x1) (i1 x2 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i4 x0 (op x1 x1) (i1 x2 x1)) h)) (e11 x1 x2).symm) : (op (i4 x0 (op x1 x1) (i1 x2 x1)) x2) = (op (i4 x0 (op x1 x1) (i1 x2 x1)) (op (op x1 x1) (i1 x2 x1)))).trans ((e17 x0 (op x1 x1) (i1 x2 x1)) : (op (i4 x0 (op x1 x1) (i1 x2 x1)) (op (op x1 x1) (i1 x2 x1))) = x0))
  have e30 : ∀ (x0 x1 : M), (i4 x0 x1 x1) = (i3 x0 x1) := fun x0 x1 => (((e16 (i4 x0 x1 x1) x1).symm : (i4 x0 x1 x1) = (i3 (op (i4 x0 x1 x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e17 x0 x1 x1)) : (i3 (op (i4 x0 x1 x1) (op x1 x1)) x1) = (i3 x0 x1)))
  have e40 : ∀ (x1 x2 x3 : M), (i4 (op x3 x2) (op x1 x1) (i1 x2 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(i4 h (op x1 x1) (i1 x2 x1)), (e27 h x1 x2)⟩) (i4 (op x3 x2) (op x1 x1) (i1 x2 x1)) x3 (e27 (op x3 x2) x1 x2)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i4 x0 (op x0 x0) (i1 x1 x0)) := ⟨fun x0 x1 => (i4 x0 (op x0 x0) (i1 x1 x0)), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e41 x0 x1)) : (op (d1 x0 x1) x1) = (op (i4 x0 (op x0 x0) (i1 x1 x0)) x1)).trans ((e27 x0 x0 x1) : (op (i4 x0 (op x0 x0) (i1 x1 x0)) x1) = x0))
  have e44 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e41 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (i4 (op x0 x1) (op (op x0 x1) (op x0 x1)) (i1 x1 (op x0 x1)))).trans ((e40 (op x0 x1) x1 x0) : (i4 (op x0 x1) (op (op x0 x1) (op x0 x1)) (i1 x1 (op x0 x1))) = x0))
  have e51 : ∀ (x0 x1 : M), (i2 (op x0 x1) (d1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) (d1 x1 x0))) (e43 x1 x0).symm) : (i2 (op x0 x1) (d1 x1 x0)) = (i2 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0))).trans ((e14 x0 (d1 x1 x0)) : (i2 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0)) = x0))
  have e54 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (i4 x0 x1 x2) := fun x0 x1 x2 => (((e18 (d1 x0 (op x1 x2)) x1 x2).symm : (d1 x0 (op x1 x2)) = (i4 (op (d1 x0 (op x1 x2)) (op x1 x2)) x1 x2)).trans ((congrArg (fun (h : M) => (i4 h x1 x2)) (e43 x0 (op x1 x2))) : (i4 (op (d1 x0 (op x1 x2)) (op x1 x2)) x1 x2) = (i4 x0 x1 x2)))
  have e57 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x1 (i1 x1 x0)) := fun x0 x1 => (((e44 (op x0 x0) (i1 x1 x0)).symm : (op x0 x0) = (d1 (op (op x0 x0) (i1 x1 x0)) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1 x0))) (e11 x0 x1)) : (d1 (op (op x0 x0) (i1 x1 x0)) (i1 x1 x0)) = (d1 x1 (i1 x1 x0))))
  have e67 : ∀ (x0 x1 x2 : M), (op (d1 x0 (i1 x0 x1)) (i1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i1 x2 x1))) (e57 x1 x0).symm) : (op (d1 x0 (i1 x0 x1)) (i1 x2 x1)) = (op (op x1 x1) (i1 x2 x1))).trans ((e11 x1 x2) : (op (op x1 x1) (i1 x2 x1)) = x2))
  have e69 : ∀ (x0 x1 x2 : M), (i1 (op (d1 x0 (i1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op h x2) x1)) (e57 x1 x0).symm) : (i1 (op (d1 x0 (i1 x0 x1)) x2) x1) = (i1 (op (op x1 x1) x2) x1)).trans ((e12 x1 x2) : (i1 (op (op x1 x1) x2) x1) = x2))
  have e71 : ∀ (x0 x1 x2 : M), (op (i3 x0 x1) (d1 x2 (i1 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i3 x0 x1) h)) (e57 x1 x2).symm) : (op (i3 x0 x1) (d1 x2 (i1 x2 x1))) = (op (i3 x0 x1) (op x1 x1))).trans ((e15 x0 x1) : (op (i3 x0 x1) (op x1 x1)) = x0))
  have e73 : ∀ (x0 x1 x2 : M), (i3 (op x0 (d1 x1 (i1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op x0 h) x2)) (e57 x2 x1).symm) : (i3 (op x0 (d1 x1 (i1 x1 x2))) x2) = (i3 (op x0 (op x2 x2)) x2)).trans ((e16 x0 x2) : (i3 (op x0 (op x2 x2)) x2) = x0))
  have e104 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x0 x1)) = (d1 x2 (i1 x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e67 x2 x1 x0).symm) : (d1 x0 (i1 x0 x1)) = (d1 (op (d1 x2 (i1 x2 x1)) (i1 x0 x1)) (i1 x0 x1))).trans ((e44 (d1 x2 (i1 x2 x1)) (i1 x0 x1)) : (d1 (op (d1 x2 (i1 x2 x1)) (i1 x0 x1)) (i1 x0 x1)) = (d1 x2 (i1 x2 x1))))
  have e107 : ∀ (x0 x1 x3 : M), (op (d1 x0 (i1 x0 x1)) (i1 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (d1 x0 (i1 x0 x1)) h), (e69 x0 x1 h)⟩) (op (d1 x0 (i1 x0 x1)) (i1 x3 x1)) x3 (e69 x0 x1 (i1 x3 x1))
  obtain ⟨d2, e108⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 (i1 x0 x1)) x0) := ⟨fun x0 x1 => (op (d1 x0 (i1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e110 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e108 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (op (d1 x0 (i1 x0 x1)) x0) x1)).trans ((e69 x0 x1 x0) : (i1 (op (d1 x0 (i1 x0 x1)) x0) x1) = x0))
  have e111 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e108 (i1 x0 x1) x1) : (d2 (i1 x0 x1) x1) = (op (d1 (i1 x0 x1) (i1 (i1 x0 x1) x1)) (i1 x0 x1))).trans ((e107 (i1 x0 x1) x1 x0) : (op (d1 (i1 x0 x1) (i1 (i1 x0 x1) x1)) (i1 x0 x1)) = x0))
  have e117 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e110 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (i1 (d2 x1 x0) x0))).trans ((e11 x0 (d2 x1 x0)) : (op (op x0 x0) (i1 (d2 x1 x0) x0)) = (d2 x1 x0)))
  have e140 : ∀ (x0 x1 : M), (op x0 x0) = (i3 (d2 (op x1 x1) x0) x1) := fun x0 x1 => (((e16 (op x0 x0) x1).symm : (op x0 x0) = (i3 (op (op x0 x0) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e117 x0 (op x1 x1))) : (i3 (op (op x0 x0) (op x1 x1)) x1) = (i3 (d2 (op x1 x1) x0) x1)))
  have e176 : ∀ (x1 x2 x3 : M), (op (i3 x3 x2) (d1 x1 (i1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i3 h x2)) (fun (h : M) => ⟨(op h (d1 x1 (i1 x1 x2))), (e73 h x1 x2)⟩) (op (i3 x3 x2) (d1 x1 (i1 x1 x2))) x3 (e73 (i3 x3 x2) x1 x2)
  obtain ⟨d3, e177⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (d1 x0 (i1 x0 x1))) := ⟨fun x0 x1 => (op x0 (d1 x0 (i1 x0 x1))), fun x0 x1 => rfl⟩
  have e179 : ∀ (x0 x1 : M), (i3 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1)) (e177 x0 x1)) : (i3 (d3 x0 x1) x1) = (i3 (op x0 (d1 x0 (i1 x0 x1))) x1)).trans ((e73 x0 x0 x1) : (i3 (op x0 (d1 x0 (i1 x0 x1))) x1) = x0))
  have e180 : ∀ (x0 x1 : M), (d3 (i3 x0 x1) x1) = x0 := fun x0 x1 => (((e177 (i3 x0 x1) x1) : (d3 (i3 x0 x1) x1) = (op (i3 x0 x1) (d1 (i3 x0 x1) (i1 (i3 x0 x1) x1)))).trans ((e176 (i3 x0 x1) x1 x0) : (op (i3 x0 x1) (d1 (i3 x0 x1) (i1 (i3 x0 x1) x1))) = x0))
  have e188 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e179 x0 x1).symm) : (op x0 (op x1 x1)) = (op (i3 (d3 x0 x1) x1) (op x1 x1))).trans ((e15 (d3 x0 x1) x1) : (op (i3 (d3 x0 x1) x1) (op x1 x1)) = (d3 x0 x1)))
  have e189 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (i1 x1 x2))) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (i1 x1 x2)))) (e179 x0 x2).symm) : (op x0 (d1 x1 (i1 x1 x2))) = (op (i3 (d3 x0 x2) x2) (d1 x1 (i1 x1 x2)))).trans ((e71 (d3 x0 x2) x2 x1) : (op (i3 (d3 x0 x2) x2) (d1 x1 (i1 x1 x2))) = (d3 x0 x2)))
  have e214 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = (d3 (op x1 x1) x0) := fun x0 x1 => (((e117 x1 (op x0 x0)).symm : (d2 (op x0 x0) x1) = (op (op x1 x1) (op x0 x0))).trans ((e188 (op x1 x1) x0) : (op (op x1 x1) (op x0 x0)) = (d3 (op x1 x1) x0)))
  have e319 : ∀ (x0 x1 : M), (op x0 x0) = (i1 (d3 (op x1 x1) x0) x1) := fun x0 x1 => (((e110 (op x0 x0) x1).symm : (op x0 x0) = (i1 (d2 (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e214 x0 x1)) : (i1 (d2 (op x0 x0) x1) x1) = (i1 (d3 (op x1 x1) x0) x1)))
  have e547 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e117 x1 x0).symm) : (op (op (d2 x0 x1) (op x1 x2)) x1) = (op (op (op (op x1 x1) x0) (op x1 x2)) x1)).trans ((e10 x1 x0 x2) : (op (op (op (op x1 x1) x0) (op x1 x2)) x1) = x0))
  have e548 : ∀ (x1 x2 x3 : M), (op (d2 (op x3 x1) x1) (op x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d2 h x1) (op x1 x2)), (e547 h x1 x2)⟩) (op (d2 (op x3 x1) x1) (op x1 x2)) x3 (e547 (op x3 x1) x1 x2)
  have e549 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x1) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e548 x1 x2 x0) : (op (d2 (op x0 x1) x1) (op x1 x2)) = x0)
  have e561 : ∀ (x0 x1 : M), (op (d3 (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h x1)) (e189 (d2 x0 x1) x0 x1).symm) : (op (d3 (d2 x0 x1) x1) x1) = (op (op (d2 x0 x1) (d1 x0 (i1 x0 x1))) x1)).trans ((congrArg (fun (h : M) => (op (op (d2 x0 x1) h) x1)) (e57 x1 x0).symm) : (op (op (d2 x0 x1) (d1 x0 (i1 x0 x1))) x1) = (op (op (d2 x0 x1) (op x1 x1)) x1))).trans ((e547 x0 x1 x1) : (op (op (d2 x0 x1) (op x1 x1)) x1) = x0))
  have e575 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (i2 x0 x1) := fun x0 x1 => (((e14 (d2 (op x0 x1) x1) x1).symm : (d2 (op x0 x1) x1) = (i2 (op (d2 (op x0 x1) x1) (op x1 (d2 (op x0 x1) x1))) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e549 x0 x1 (d2 (op x0 x1) x1))) : (i2 (op (d2 (op x0 x1) x1) (op x1 (d2 (op x0 x1) x1))) x1) = (i2 x0 x1)))
  have e586 : ∀ (x0 x1 : M), (d3 (d2 (op x0 x1) x1) x1) = x0 := fun x0 x1 => ((((e189 (d2 (op x0 x1) x1) x0 x1).symm : (d3 (d2 (op x0 x1) x1) x1) = (op (d2 (op x0 x1) x1) (d1 x0 (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (op (d2 (op x0 x1) x1) h)) (e57 x1 x0).symm) : (op (d2 (op x0 x1) x1) (d1 x0 (i1 x0 x1))) = (op (d2 (op x0 x1) x1) (op x1 x1)))).trans ((e549 x0 x1 x1) : (op (d2 (op x0 x1) x1) (op x1 x1)) = x0))
  have e640 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 h x1) x1)) (e111 x0 x1).symm) : (op (d3 x0 x1) x1) = (op (d3 (d2 (i1 x0 x1) x1) x1) x1)).trans ((e561 (i1 x0 x1) x1) : (op (d3 (d2 (i1 x0 x1) x1) x1) x1) = (i1 x0 x1)))
  have e663 : ∀ (x0 : M), (i3 (i2 x0 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h x0)) (e575 x0 x0).symm) : (i3 (i2 x0 x0) x0) = (i3 (d2 (op x0 x0) x0) x0)).trans ((e140 x0 x0).symm : (i3 (d2 (op x0 x0) x0) x0) = (op x0 x0)))
  have e675 : ∀ (x0 x1 : M), (d3 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e575 x0 x1).symm) : (d3 (i2 x0 x1) x1) = (d3 (d2 (op x0 x1) x1) x1)).trans ((e586 x0 x1) : (d3 (d2 (op x0 x1) x1) x1) = x0))
  have e679 : ∀ (x0 x1 : M), (d3 x0 (d1 x1 x0)) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d1 x1 x0))) (e51 x0 x1).symm) : (d3 x0 (d1 x1 x0)) = (d3 (i2 (op x0 x1) (d1 x1 x0)) (d1 x1 x0))).trans ((e675 (op x0 x1) (d1 x1 x0)) : (d3 (i2 (op x0 x1) (d1 x1 x0)) (d1 x1 x0)) = (op x0 x1)))
  have e681 : ∀ (x0 x1 : M), (i2 x0 x1) = (i3 x0 x1) := fun x0 x1 => (((e179 (i2 x0 x1) x1).symm : (i2 x0 x1) = (i3 (d3 (i2 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e675 x0 x1)) : (i3 (d3 (i2 x0 x1) x1) x1) = (i3 x0 x1)))
  have e698 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => (((e681 (op x0 (op x1 x0)) x1).symm : (i3 (op x0 (op x1 x0)) x1) = (i2 (op x0 (op x1 x0)) x1)).trans ((e14 x0 x1) : (i2 (op x0 (op x1 x0)) x1) = x0))
  have e699 : ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 (i3 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i3 h x1)) (fun (h : M) => ⟨(op h (op x1 h)), (e698 h x1)⟩) (op (i3 x2 x1) (op x1 (i3 x2 x1))) x2 (e698 (i3 x2 x1) x1)
  have e700 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 (i3 x0 x1))) = x0 := fun x0 x1 => ((e699 x1 x0) : (op (i3 x0 x1) (op x1 (i3 x0 x1))) = x0)
  have e702 : ∀ (x0 x1 : M), (i3 (op x0 x1) (d1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op x0 h) (d1 x1 x0))) (e43 x1 x0).symm) : (i3 (op x0 x1) (d1 x1 x0)) = (i3 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0))).trans ((e698 x0 (d1 x1 x0)) : (i3 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0)) = x0))
  have e732 : ∀ (x0 x1 : M), (i1 (i3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e640 (i3 x0 x1) x1).symm : (i1 (i3 x0 x1) x1) = (op (d3 (i3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e180 x0 x1)) : (op (d3 (i3 x0 x1) x1) x1) = (op x0 x1)))
  have e740 : ∀ (x0 : M), (i3 (i3 x0 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h x0)) (e681 x0 x0).symm) : (i3 (i3 x0 x0) x0) = (i3 (i2 x0 x0) x0)).trans ((e663 x0) : (i3 (i2 x0 x0) x0) = (op x0 x0)))
  have e742 : ∀ (x0 : M), (d2 (d3 x0 x0) x0) = (i3 x0 x0) := fun x0 => ((((((e117 x0 (d3 x0 x0)).symm : (d2 (d3 x0 x0) x0) = (op (op x0 x0) (d3 x0 x0))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) (e188 x0 x0).symm) : (op (op x0 x0) (d3 x0 x0)) = (op (op x0 x0) (op x0 (op x0 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (e740 x0).symm) : (op (op x0 x0) (op x0 (op x0 x0))) = (op (op x0 x0) (op x0 (i3 (i3 x0 x0) x0))))).trans ((congrArg (fun (h : M) => (op h (op x0 (i3 (i3 x0 x0) x0)))) (e740 x0).symm) : (op (op x0 x0) (op x0 (i3 (i3 x0 x0) x0))) = (op (i3 (i3 x0 x0) x0) (op x0 (i3 (i3 x0 x0) x0))))).trans ((e700 (i3 x0 x0) x0) : (op (i3 (i3 x0 x0) x0) (op x0 (i3 (i3 x0 x0) x0))) = (i3 x0 x0)))
  have e762 : ∀ (x0 x1 : M), (op (i3 x0 x1) (i3 x0 x1)) = x0 := fun x0 x1 => (((((((((congrArg (fun (h : M) => (op (i3 x0 x1) h)) (e30 x0 x1).symm) : (op (i3 x0 x1) (i3 x0 x1)) = (op (i3 x0 x1) (i4 x0 x1 x1))).trans ((congrArg (fun (h : M) => (op (i3 x0 x1) h)) (e54 x0 x1 x1).symm) : (op (i3 x0 x1) (i4 x0 x1 x1)) = (op (i3 x0 x1) (d1 x0 (op x1 x1))))).trans ((congrArg (fun (h : M) => (op h (d1 x0 (op x1 x1)))) (e30 x0 x1).symm) : (op (i3 x0 x1) (d1 x0 (op x1 x1))) = (op (i4 x0 x1 x1) (d1 x0 (op x1 x1))))).trans ((congrArg (fun (h : M) => (op h (d1 x0 (op x1 x1)))) (e54 x0 x1 x1).symm) : (op (i4 x0 x1 x1) (d1 x0 (op x1 x1))) = (op (d1 x0 (op x1 x1)) (d1 x0 (op x1 x1))))).trans ((e319 (d1 x0 (op x1 x1)) x1) : (op (d1 x0 (op x1 x1)) (d1 x0 (op x1 x1))) = (i1 (d3 (op x1 x1) (d1 x0 (op x1 x1))) x1))).trans ((congrArg (fun (h : M) => (i1 h x1)) (e679 (op x1 x1) x0)) : (i1 (d3 (op x1 x1) (d1 x0 (op x1 x1))) x1) = (i1 (op (op x1 x1) x0) x1))).trans ((congrArg (fun (h : M) => (i1 h x1)) (e117 x1 x0)) : (i1 (op (op x1 x1) x0) x1) = (i1 (d2 x0 x1) x1))).trans ((e110 x0 x1) : (i1 (d2 x0 x1) x1) = x0))
  have e806 : ∀ (x0 : M), (op x0 x0) = (d3 x0 x0) := fun x0 => ((((e732 x0 x0).symm : (op x0 x0) = (i1 (i3 x0 x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e742 x0).symm) : (i1 (i3 x0 x0) x0) = (i1 (d2 (d3 x0 x0) x0) x0))).trans ((e110 (d3 x0 x0) x0) : (i1 (d2 (d3 x0 x0) x0) x0) = (d3 x0 x0)))
  have e843 : ∀ (x0 x1 : M), (d3 (i3 x0 x1) (i3 x0 x1)) = x0 := fun x0 x1 => (((e806 (i3 x0 x1)).symm : (d3 (i3 x0 x1) (i3 x0 x1)) = (op (i3 x0 x1) (i3 x0 x1))).trans ((e762 x0 x1) : (op (i3 x0 x1) (i3 x0 x1)) = x0))
  have e848 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x0 x0) := fun x0 x1 => ((((e843 (op x0 x1) (d1 x1 x0)).symm : (op x0 x1) = (d3 (i3 (op x0 x1) (d1 x1 x0)) (i3 (op x0 x1) (d1 x1 x0)))).trans ((congrArg (fun (h : M) => (d3 h (i3 (op x0 x1) (d1 x1 x0)))) (e702 x0 x1)) : (d3 (i3 (op x0 x1) (d1 x1 x0)) (i3 (op x0 x1) (d1 x1 x0))) = (d3 x0 (i3 (op x0 x1) (d1 x1 x0))))).trans ((congrArg (fun (h : M) => (d3 x0 h)) (e702 x0 x1)) : (d3 x0 (i3 (op x0 x1) (d1 x1 x0))) = (d3 x0 x0)))
  have e866 : ∀ (x0 x1 : M), (d1 (d3 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e848 x0 x1).symm) : (d1 (d3 x0 x0) x1) = (d1 (op x0 x1) x1)).trans ((e44 x0 x1) : (d1 (op x0 x1) x1) = x0))
  have e905 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x0 x1)) = x2 := fun x0 x1 x2 => (((e104 (d3 x2 x2) x1 x0).symm : (d1 x0 (i1 x0 x1)) = (d1 (d3 x2 x2) (i1 (d3 x2 x2) x1))).trans ((e866 x2 (i1 (d3 x2 x2) x1)) : (d1 (d3 x2 x2) (i1 (d3 x2 x2) x1)) = x2))
  intro ua ub
  exact (e905 ua ua ua).symm.trans (e905 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x0) (op x1 x2)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
