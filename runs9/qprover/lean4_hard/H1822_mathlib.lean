import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op x0 x0)) (op (op (op x1 x1) x2) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op x0 x0)) (op (op (op x1 x1) x2) x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op c900 c900)) (op c900 c900)) (op (op (op c900 c900) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 (op c900 c900)) h) (op (op (op c900 c900) c900) c900))) s2_4) : (op (op (op c900 (op c900 c900)) (op c900 c900)) (op (op (op c900 c900) c900) c900)) = (op (op (op c900 (op c900 c900)) (op c901 c901)) (op (op (op c900 c900) c900) c900)))).trans ((s2_3 c900 c900 c900 c901) : (op (op (op c900 (op c900 c900)) (op c901 c901)) (op (op (op c900 c900) c900) c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) (i1 x1)) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op x2 x2)) (op (op (op x0 x0) (i1 x1)) x0))) (s4_6 x1).symm) : (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) (i1 x1)) x0)) = (op (op (op x0 (op (i1 x1) (i1 x1))) (op x2 x2)) (op (op (op x0 x0) (i1 x1)) x0))).trans ((s4_5 x0 (i1 x1) (i1 x1) x2) : (op (op (op x0 (op (i1 x1) (i1 x1))) (op x2 x2)) (op (op (op x0 x0) (i1 x1)) x0)) = x2))
    have s4_15 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (op (op x0 (i1 (i1 x0))) (i1 x0))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op (op h (i1 (i1 x0))) (i1 x0)))) (s4_6 x0).symm) : (op (op x0 (op x1 x1)) (op (op x0 (i1 (i1 x0))) (i1 x0))) = (op (op x0 (op x1 x1)) (op (op (op (i1 x0) (i1 x0)) (i1 (i1 x0))) (i1 x0)))).trans ((congrArg (fun (h : M) => (op (op h (op x1 x1)) (op (op (op (i1 x0) (i1 x0)) (i1 (i1 x0))) (i1 x0)))) (s4_6 x0).symm) : (op (op x0 (op x1 x1)) (op (op (op (i1 x0) (i1 x0)) (i1 (i1 x0))) (i1 x0))) = (op (op (op (i1 x0) (i1 x0)) (op x1 x1)) (op (op (op (i1 x0) (i1 x0)) (i1 (i1 x0))) (i1 x0))))).trans ((s4_9 (i1 x0) (i1 x0) x1) : (op (op (op (i1 x0) (i1 x0)) (op x1 x1)) (op (op (op (i1 x0) (i1 x0)) (i1 (i1 x0))) (i1 x0))) = x1))
    have s4_23 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op x0 (i1 (i1 x0))) (i1 x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op x0 (i1 (i1 x0))) (i1 x0)))) (s4_6 x1).symm) : (op (op x0 x1) (op (op x0 (i1 (i1 x0))) (i1 x0))) = (op (op x0 (op (i1 x1) (i1 x1))) (op (op x0 (i1 (i1 x0))) (i1 x0)))).trans ((s4_15 x0 (i1 x1)) : (op (op x0 (op (i1 x1) (i1 x1))) (op (op x0 (i1 (i1 x0))) (i1 x0))) = (i1 x1)))
    have s4_29 : (i1 c900) = (i1 c901) := ((((s4_23 c910 c900).symm : (i1 c900) = (op (op c910 c900) (op (op c910 (i1 (i1 c910))) (i1 c910)))).trans ((congrArg (fun (h : M) => (op h (op (op c910 (i1 (i1 c910))) (i1 c910)))) s4_8) : (op (op c910 c900) (op (op c910 (i1 (i1 c910))) (i1 c910))) = (op (op c910 c901) (op (op c910 (i1 (i1 c910))) (i1 c910))))).trans ((s4_23 c910 c901) : (op (op c910 c901) (op (op c910 (i1 (i1 c910))) (i1 c910))) = (i1 c901)))
    have s4_37 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_29) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_29) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_37 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_18 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) x3) x0)) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op x2 x2)) (op (op (op x0 x0) x3) x0))) (s6_10 x3 x1).symm) : (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) x3) x0)) = (op (op (op x0 (op x3 (i2 x1 x3))) (op x2 x2)) (op (op (op x0 x0) x3) x0))).trans ((s6_7 x0 x3 (i2 x1 x3) x2) : (op (op (op x0 (op x3 (i2 x1 x3))) (op x2 x2)) (op (op (op x0 x0) x3) x0)) = x2))
    have s6_30 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x2)) (op x3 x0)) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x2 x2)) (op h x0))) (s6_10 (op x0 x0) x3).symm) : (op (op (op x0 x1) (op x2 x2)) (op x3 x0)) = (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) (i2 x3 (op x0 x0))) x0))).trans ((s6_18 x0 x1 x2 (i2 x3 (op x0 x0))) : (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) (i2 x3 (op x0 x0))) x0)) = x2))
    have s6_44 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x2 x3))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 (op x2 x3)))) (s6_30 x2 x3 x0 x2).symm) : (op x0 (op x1 (op x2 x3))) = (op (op (op (op x2 x3) (op x0 x0)) (op x2 x2)) (op x1 (op x2 x3)))).trans ((s6_30 (op x2 x3) (op x0 x0) x2 x1) : (op (op (op (op x2 x3) (op x0 x0)) (op x2 x2)) (op x1 (op x2 x3))) = x2))
    have s6_50 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (s6_10 x3 x2).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op x3 (i2 x2 x3))))).trans ((s6_44 x0 x1 x3 (i2 x2 x3)) : (op x0 (op x1 (op x3 (i2 x2 x3)))) = x3))
    exact (((s6_50 c900 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s6_50 c900 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have j8 : ∀ (c910 c900 c901 : M), (op (op (op c900 c900) c910) c900) = (op (op (op c901 c901) c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_28 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) x3) x0)) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op x2 x2)) (op (op (op x0 x0) x3) x0))) (s8_12 x3 x1).symm) : (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) x3) x0)) = (op (op (op x0 (op x3 (i2 x1 x3))) (op x2 x2)) (op (op (op x0 x0) x3) x0))).trans ((s8_9 x0 x3 (i2 x1 x3) x2) : (op (op (op x0 (op x3 (i2 x1 x3))) (op x2 x2)) (op (op (op x0 x0) x3) x0)) = x2))
    have s8_43 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x2)) (op x3 x0)) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x2 x2)) (op h x0))) (s8_12 (op x0 x0) x3).symm) : (op (op (op x0 x1) (op x2 x2)) (op x3 x0)) = (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) (i2 x3 (op x0 x0))) x0))).trans ((s8_28 x0 x1 x2 (i2 x3 (op x0 x0))) : (op (op (op x0 x1) (op x2 x2)) (op (op (op x0 x0) (i2 x3 (op x0 x0))) x0)) = x2))
    have s8_65 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x2 x3))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 (op x2 x3)))) (s8_43 x2 x3 x0 x2).symm) : (op x0 (op x1 (op x2 x3))) = (op (op (op (op x2 x3) (op x0 x0)) (op x2 x2)) (op x1 (op x2 x3)))).trans ((s8_43 (op x2 x3) (op x0 x0) x2 x1) : (op (op (op (op x2 x3) (op x0 x0)) (op x2 x2)) (op x1 (op x2 x3))) = x2))
    have s8_71 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (s8_12 x3 x2).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op x3 (i2 x2 x3))))).trans ((s8_65 x0 x1 x3 (i2 x2 x3)) : (op x0 (op x1 (op x3 (i2 x2 x3)))) = x3))
    exact (((s8_71 c900 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s8_71 c900 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i4 x2 x1) (i4 x2 x1)) x1) (i4 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x0) x1) x0)) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x0) x1) x0)) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op (op (op x0 x0) x1) x0) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op (op (op x0 x0) x1) x0) x1) x0 (e8 x1 (op (op (op x0 x0) x1) x0))
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3)
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e19 : ∀ (x0 x1 : M), (op (op (i3 x0 x1) (i3 x0 x1)) x1) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (op (i3 x0 x1) (i3 x0 x1)) x1) = x0)
  have e22 : ∀ (x0 x1 : M), (i4 (op (op (op x0 x0) x1) x0) x1) = x0 := fun x0 x1 => ((e9 x0 x1) : (i4 (op (op (op x0 x0) x1) x0) x1) = x0)
  have e38 : ∀ (x0 x1 : M), (i2 x0 (op (i3 x0 x1) (i3 x0 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op (i3 x0 x1) (i3 x0 x1)))) (e19 x0 x1).symm) : (i2 x0 (op (i3 x0 x1) (i3 x0 x1))) = (i2 (op (op (i3 x0 x1) (i3 x0 x1)) x1) (op (i3 x0 x1) (i3 x0 x1)))).trans ((e18 (op (i3 x0 x1) (i3 x0 x1)) x1) : (i2 (op (op (i3 x0 x1) (i3 x0 x1)) x1) (op (i3 x0 x1) (i3 x0 x1))) = x1))
  have e39 : ∀ (x1 x2 : M), (op (op (op (i4 x2 x1) (i4 x2 x1)) x1) (i4 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i4 h x1)) (fun (h : M) => ⟨(op (op (op h h) x1) h), (e22 h x1)⟩) (op (op (op (i4 x2 x1) (i4 x2 x1)) x1) (i4 x2 x1)) x2 (e22 (i4 x2 x1) x1)
  obtain ⟨d1, e40⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x0) x1) x0) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) x0), fun x0 x1 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = (d1 x0 x1) := fun x0 x1 => ((e40 x0 x1).symm : (op (op (op x0 x0) x1) x0) = (d1 x0 x1))
  have e43 : ∀ (x0 x1 : M), (d1 (i4 x0 x1) x1) = x0 := fun x0 x1 => (((e40 (i4 x0 x1) x1) : (d1 (i4 x0 x1) x1) = (op (op (op (i4 x0 x1) (i4 x0 x1)) x1) (i4 x0 x1))).trans ((e39 x1 x0) : (op (op (op (i4 x0 x1) (i4 x0 x1)) x1) (i4 x0 x1)) = x0))
  have e55 : ∀ (x0 x2 : M), (op (i3 x0 (i2 x0 x2)) (i3 x0 (i2 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 x0 h)) (fun (h : M) => ⟨(op (i3 x0 h) (i3 x0 h)), (e38 x0 h)⟩) (op (i3 x0 (i2 x0 x2)) (i3 x0 (i2 x0 x2))) x2 (e38 x0 (i2 x0 x2))
  obtain ⟨d2, e56⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i3 x1 x0) (i3 x1 x0)) := ⟨fun x0 x1 => (op (i3 x1 x0) (i3 x1 x0)), fun x0 x1 => rfl⟩
  have e58 : ∀ (x0 x1 : M), (i2 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e56 x1 x0)) : (i2 x0 (d2 x1 x0)) = (i2 x0 (op (i3 x0 x1) (i3 x0 x1)))).trans ((e38 x0 x1) : (i2 x0 (op (i3 x0 x1) (i3 x0 x1))) = x1))
  have e59 : ∀ (x0 x1 : M), (d2 (i2 x0 x1) x0) = x1 := fun x0 x1 => (((e56 (i2 x0 x1) x0) : (d2 (i2 x0 x1) x0) = (op (i3 x0 (i2 x0 x1)) (i3 x0 (i2 x0 x1)))).trans ((e55 x0 x1) : (op (i3 x0 (i2 x0 x1)) (i3 x0 (i2 x0 x1))) = x1))
  have e61 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e58 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i2 x1 (d2 x0 x1)))).trans ((e17 (d2 x0 x1) x1) : (op (d2 x0 x1) (i2 x1 (d2 x0 x1))) = x1))
  have e64 : ∀ (x0 x1 : M), (d2 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e18 x1 x0).symm) : (d2 x0 (op x1 x0)) = (d2 (i2 (op x1 x0) x1) (op x1 x0))).trans ((e59 (op x1 x0) x1) : (d2 (i2 (op x1 x0) x1) (op x1 x0)) = x1))
  have e71 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 x0 (d1 x0 x1)) := fun x0 x1 => (((e64 x0 (op (op x0 x0) x1)).symm : (op (op x0 x0) x1) = (d2 x0 (op (op (op x0 x0) x1) x0))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e41 x0 x1)) : (d2 x0 (op (op (op x0 x0) x1) x0)) = (d2 x0 (d1 x0 x1))))
  have e108 : ∀ (x0 x1 : M), (i2 (d2 x0 (d1 x0 x1)) (op x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op x0 x0))) (e71 x0 x1).symm) : (i2 (d2 x0 (d1 x0 x1)) (op x0 x0)) = (i2 (op (op x0 x0) x1) (op x0 x0))).trans ((e18 (op x0 x0) x1) : (i2 (op (op x0 x0) x1) (op x0 x0)) = x1))
  have e519 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op x3 x3)) (d1 x0 x1)) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op x0 (op x1 x2)) (op x3 x3)) h)) (e61 x0 (d1 x0 x1)).symm) : (op (op (op x0 (op x1 x2)) (op x3 x3)) (d1 x0 x1)) = (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (d2 x0 (d1 x0 x1)) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 (op x1 x2)) (op x3 x3)) (op h x0))) (e71 x0 x1).symm) : (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (d2 x0 (d1 x0 x1)) x0)) = (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)))).trans ((e14 x0 x1 x2 x3) : (op (op (op x0 (op x1 x2)) (op x3 x3)) (op (op (op x0 x0) x1) x0)) = x3))
  obtain ⟨d3, e521⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op x1 (op x2 x0)) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op x1 (op x2 x0)) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e522 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x2 x2)) = (d3 x2 x0 x1) := fun x0 x1 x2 => ((e521 x2 x0 x1).symm : (op (op x0 (op x1 x2)) (op x2 x2)) = (d3 x2 x0 x1))
  have e523 : ∀ (x0 x1 x2 : M), (op (d3 x0 x1 x2) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 x2))) (e521 x0 x1 x2)) : (op (d3 x0 x1 x2) (d1 x1 x2)) = (op (op (op x1 (op x2 x0)) (op x0 x0)) (d1 x1 x2))).trans ((e519 x1 x2 x0 x0) : (op (op (op x1 (op x2 x0)) (op x0 x0)) (d1 x1 x2)) = x0))
  have e530 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x2 x2)) (d1 x0 x3)) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op x2 x2)) (d1 x0 x3))) (e17 x3 x1).symm) : (op (op (op x0 x1) (op x2 x2)) (d1 x0 x3)) = (op (op (op x0 (op x3 (i2 x1 x3))) (op x2 x2)) (d1 x0 x3))).trans ((e519 x0 x3 (i2 x1 x3) x2) : (op (op (op x0 (op x3 (i2 x1 x3))) (op x2 x2)) (d1 x0 x3)) = x2))
  have e586 : ∀ (x0 x1 x2 : M), (i2 x0 (d3 x0 x1 x2)) = (d1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (d3 x0 x1 x2))) (e523 x0 x1 x2).symm) : (i2 x0 (d3 x0 x1 x2)) = (i2 (op (d3 x0 x1 x2) (d1 x1 x2)) (d3 x0 x1 x2))).trans ((e18 (d3 x0 x1 x2) (d1 x1 x2)) : (i2 (op (d3 x0 x1 x2) (d1 x1 x2)) (d3 x0 x1 x2)) = (d1 x1 x2)))
  have e588 : ∀ (x0 x1 x2 : M), (op (d3 x0 (i4 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d3 x0 (i4 x1 x2) x2) h)) (e43 x1 x2).symm) : (op (d3 x0 (i4 x1 x2) x2) x1) = (op (d3 x0 (i4 x1 x2) x2) (d1 (i4 x1 x2) x2))).trans ((e523 x0 (i4 x1 x2) x2) : (op (d3 x0 (i4 x1 x2) x2) (d1 (i4 x1 x2) x2)) = x0))
  obtain ⟨d4, e680⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d3 x0 (i4 x1 x0) x0) := ⟨fun x0 x1 => (d3 x0 (i4 x1 x0) x0), fun x0 x1 => rfl⟩
  have e682 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e680 x0 x1)) : (op (d4 x0 x1) x1) = (op (d3 x0 (i4 x1 x0) x0) x1)).trans ((e588 x0 x1 x0) : (op (d3 x0 (i4 x1 x0) x0) x1) = x0))
  have e709 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e682 x1 x0).symm) : (d2 x0 x1) = (d2 x0 (op (d4 x1 x0) x0))).trans ((e64 x0 (d4 x1 x0)) : (d2 x0 (op (d4 x1 x0) x0)) = (d4 x1 x0)))
  have e832 : ∀ (x0 x1 : M), (i2 (d4 (d1 x0 x1) x0) (op x0 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op x0 x0))) (e709 x0 (d1 x0 x1)).symm) : (i2 (d4 (d1 x0 x1) x0) (op x0 x0)) = (i2 (d2 x0 (d1 x0 x1)) (op x0 x0))).trans ((e108 x0 x1) : (i2 (d2 x0 (d1 x0 x1)) (op x0 x0)) = x1))
  have e1028 : ∀ (x0 x1 x2 x3 : M), (op (d3 x0 x1 x2) (d1 x1 x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (d1 x1 x3))) (e522 x1 x2 x0).symm) : (op (d3 x0 x1 x2) (d1 x1 x3)) = (op (op (op x1 (op x2 x0)) (op x0 x0)) (d1 x1 x3))).trans ((e530 x1 (op x2 x0) x0 x3) : (op (op (op x1 (op x2 x0)) (op x0 x0)) (d1 x1 x3)) = x0))
  have e1035 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => ((((e586 x0 x0 x1).symm : (d1 x0 x1) = (i2 x0 (d3 x0 x0 x1))).trans ((congrArg (fun (h : M) => (i2 h (d3 x0 x0 x1))) (e1028 x0 x0 x1 x2).symm) : (i2 x0 (d3 x0 x0 x1)) = (i2 (op (d3 x0 x0 x1) (d1 x0 x2)) (d3 x0 x0 x1)))).trans ((e18 (d3 x0 x0 x1) (d1 x0 x2)) : (i2 (op (d3 x0 x0 x1) (d1 x0 x2)) (d3 x0 x0 x1)) = (d1 x0 x2)))
  have e1120 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e832 x0 x0).symm : x0 = (i2 (d4 (d1 x0 x0) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (i2 (d4 h x0) (op x0 x0))) (e1035 x0 x1 x0).symm) : (i2 (d4 (d1 x0 x0) x0) (op x0 x0)) = (i2 (d4 (d1 x0 x1) x0) (op x0 x0)))).trans ((e832 x0 x1) : (i2 (d4 (d1 x0 x1) x0) (op x0 x0)) = x1))
  intro ua ub
  exact (e1120 ua ua).symm.trans (e1120 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op x0 x0)) (op (op (op x1 x1) x2) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
