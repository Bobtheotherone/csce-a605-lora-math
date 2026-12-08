import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x2 x3) x3) x1)) (op (op x0 x0) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x2 x3) x3) x1)) (op (op x0 x0) x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op c900 (op (op (op c900 c900) c900) c900)) (op (op c900 c900) c900))).trans ((congrArg (fun (h : M) => (op (op c900 (op (op (op c900 c900) c900) c900)) (op h c900))) s2_4) : (op (op c900 (op (op (op c900 c900) c900) c900)) (op (op c900 c900) c900)) = (op (op c900 (op (op (op c900 c900) c900) c900)) (op (op c901 c901) c900)))).trans ((s2_3 c900 c900 c900 c901) : (op (op c900 (op (op (op c900 c900) c900) c900)) (op (op c901 c901) c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 (i1 x1)) x0)) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op h (i1 x1)) x0)) (op (op x2 x2) x0))) (s4_6 x1).symm) : (op (op x0 (op (op x1 (i1 x1)) x0)) (op (op x2 x2) x0)) = (op (op x0 (op (op (op (i1 x1) (i1 x1)) (i1 x1)) x0)) (op (op x2 x2) x0))).trans ((s4_5 x0 (i1 x1) (i1 x1) x2) : (op (op x0 (op (op (op (i1 x1) (i1 x1)) (i1 x1)) x0)) (op (op x2 x2) x0)) = x2))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 (i1 x1)) x0)) (op x2 x0)) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x1 (i1 x1)) x0)) (op h x0))) (s4_6 x2).symm) : (op (op x0 (op (op x1 (i1 x1)) x0)) (op x2 x0)) = (op (op x0 (op (op x1 (i1 x1)) x0)) (op (op (i1 x2) (i1 x2)) x0))).trans ((s4_9 x0 x1 (i1 x2)) : (op (op x0 (op (op x1 (i1 x1)) x0)) (op (op (i1 x2) (i1 x2)) x0)) = (i1 x2)))
    have s4_15 : (i1 c900) = (i1 c901) := ((((s4_12 c910 c900 c900).symm : (i1 c900) = (op (op c910 (op (op c900 (i1 c900)) c910)) (op c900 c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c900 (i1 c900)) c910)) h)) s4_8) : (op (op c910 (op (op c900 (i1 c900)) c910)) (op c900 c910)) = (op (op c910 (op (op c900 (i1 c900)) c910)) (op c901 c910)))).trans ((s4_12 c910 c900 c901) : (op (op c910 (op (op c900 (i1 c900)) c910)) (op c901 c910)) = (i1 c901)))
    have s4_20 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_15) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_15) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_20 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_9 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_17 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) x0)) (op (op x3 x3) x0)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op (op h x2) x0)) (op (op x3 x3) x0))) (s6_10 x1 x2).symm) : (op (op x0 (op (op x1 x2) x0)) (op (op x3 x3) x0)) = (op (op x0 (op (op (op (i2 x1 x2) x2) x2) x0)) (op (op x3 x3) x0))).trans ((s6_7 x0 (i2 x1 x2) x2 x3) : (op (op x0 (op (op (op (i2 x1 x2) x2) x2) x0)) (op (op x3 x3) x0)) = x3))
    have s6_21 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x0)) (op (op x2 x2) x0))) (s6_8 x1).symm) : (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = (op (op x0 (op (op (i1 x1) (i1 x1)) x0)) (op (op x2 x2) x0))).trans ((s6_17 x0 (i1 x1) (i1 x1) x2) : (op (op x0 (op (op (i1 x1) (i1 x1)) x0)) (op (op x2 x2) x0)) = x2))
    have s6_27 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op x2 x2) x0))) (s6_10 x1 x0).symm) : (op (op x0 x1) (op (op x2 x2) x0)) = (op (op x0 (op (i2 x1 x0) x0)) (op (op x2 x2) x0))).trans ((s6_21 x0 (i2 x1 x0) x2) : (op (op x0 (op (i2 x1 x0) x0)) (op (op x2 x2) x0)) = x2))
    have s6_30 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (i1 x0) := fun x0 => (((s6_9 (op (op x0 x0) (op x0 x0))).symm : (op (op x0 x0) (op x0 x0)) = (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (i1 h)) (s6_27 (op x0 x0) (op x0 x0) x0)) : (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))) = (i1 x0)))
    have s6_31 : ∀ (x0 x1 : M), (op x0 (op (op x1 x1) (i1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op x1 x1) (i1 x0)))) (s6_8 x0).symm) : (op x0 (op (op x1 x1) (i1 x0))) = (op (op (i1 x0) (i1 x0)) (op (op x1 x1) (i1 x0)))).trans ((s6_27 (i1 x0) (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (op (op x1 x1) (i1 x0))) = x1))
    have s6_32 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) (op h x0))) (s6_8 x2).symm) : (op (op x0 x1) (op x2 x0)) = (op (op x0 x1) (op (op (i1 x2) (i1 x2)) x0))).trans ((s6_27 x0 x1 (i1 x2)) : (op (op x0 x1) (op (op (i1 x2) (i1 x2)) x0)) = (i1 x2)))
    have s6_38 : ∀ (x0 : M), (op x0 x0) = (i1 (i1 x0)) := fun x0 => (((s6_9 (op x0 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (s6_30 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (i1 (i1 x0))))
    have s6_44 : ∀ (x0 : M), (i1 (i1 (i1 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (s6_38 x0).symm) : (i1 (i1 (i1 x0))) = (i1 (op x0 x0))).trans ((s6_9 x0) : (i1 (op x0 x0)) = x0))
    have s6_45 : ∀ (x0 x1 : M), (op x0 (op (i1 (i1 x1)) (i1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (i1 x0)))) (s6_38 x1).symm) : (op x0 (op (i1 (i1 x1)) (i1 x0))) = (op x0 (op (op x1 x1) (i1 x0)))).trans ((s6_31 x0 x1) : (op x0 (op (op x1 x1) (i1 x0))) = x1))
    have s6_47 : ∀ (x0 x1 : M), (op x0 (op x1 (i1 x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (i1 x0)))) (s6_44 x1).symm) : (op x0 (op x1 (i1 x0))) = (op x0 (op (i1 (i1 (i1 x1))) (i1 x0)))).trans ((s6_45 x0 (i1 x1)) : (op x0 (op (i1 (i1 (i1 x1))) (i1 x0))) = (i1 x1)))
    have s6_67 : ∀ (x0 x1 x2 : M), (op (i1 x0) (op x1 x2)) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (s6_47 x2 x0).symm) : (op (i1 x0) (op x1 x2)) = (op (op x2 (op x0 (i1 x2))) (op x1 x2))).trans ((s6_32 x2 (op x0 (i1 x2)) x1) : (op (op x2 (op x0 (i1 x2))) (op x1 x2)) = (i1 x1)))
    have s6_74 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (s6_44 x0).symm) : (op x0 (op x1 x2)) = (op (i1 (i1 (i1 x0))) (op x1 x2))).trans ((s6_67 (i1 (i1 x0)) x1 x2) : (op (i1 (i1 (i1 x0))) (op x1 x2)) = (i1 x1)))
    have s6_80 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((s6_74 (i2 x1 (op x0 x0)) x0 x0).symm : (i1 x0) = (op (i2 x1 (op x0 x0)) (op x0 x0))).trans ((s6_10 x1 (op x0 x0)) : (op (i2 x1 (op x0 x0)) (op x0 x0)) = x1))
    exact (((s6_80 c900 c900).symm : c900 = (i1 c900)).trans ((s6_80 c900 c901) : (i1 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 x0) x1) x0 (e6 x1 (op x1 x0))
  have j8 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3)
    have s8_10 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s8_14 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
    have s8_25 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) x0)) (op (op x3 x3) x0)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op (op h x2) x0)) (op (op x3 x3) x0))) (s8_12 x1 x2).symm) : (op (op x0 (op (op x1 x2) x0)) (op (op x3 x3) x0)) = (op (op x0 (op (op (op (i2 x1 x2) x2) x2) x0)) (op (op x3 x3) x0))).trans ((s8_9 x0 (i2 x1 x2) x2 x3) : (op (op x0 (op (op (op (i2 x1 x2) x2) x2) x0)) (op (op x3 x3) x0)) = x3))
    have s8_33 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x0)) (op (op x2 x2) x0))) (s8_10 x1).symm) : (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = (op (op x0 (op (op (i1 x1) (i1 x1)) x0)) (op (op x2 x2) x0))).trans ((s8_25 x0 (i1 x1) (i1 x1) x2) : (op (op x0 (op (op (i1 x1) (i1 x1)) x0)) (op (op x2 x2) x0)) = x2))
    have s8_43 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op x2 x2) x0))) (s8_12 x1 x0).symm) : (op (op x0 x1) (op (op x2 x2) x0)) = (op (op x0 (op (i2 x1 x0) x0)) (op (op x2 x2) x0))).trans ((s8_33 x0 (i2 x1 x0) x2) : (op (op x0 (op (i2 x1 x0) x0)) (op (op x2 x2) x0)) = x2))
    have s8_53 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x1) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 x1) x2))) (s8_14 x2 x0).symm) : (op x0 (op (op x1 x1) x2)) = (op (op x2 (i3 x0 x2)) (op (op x1 x1) x2))).trans ((s8_43 x2 (i3 x0 x2) x1) : (op (op x2 (i3 x0 x2)) (op (op x1 x1) x2)) = x1))
    have s8_62 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s8_12 x0 (op (op x1 x1) x0)).symm : x0 = (op (i2 x0 (op (op x1 x1) x0)) (op (op x1 x1) x0))).trans ((s8_53 (i2 x0 (op (op x1 x1) x0)) x1 x0) : (op (i2 x0 (op (op x1 x1) x0)) (op (op x1 x1) x0)) = x1))
    exact (((s8_62 c900 c900).symm : c900 = c900).trans ((s8_62 c900 c901) : c900 = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i4 x2 x1)) (i4 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op (op x1 x0) x0) x1) x0 (e8 x1 (op (op x1 x0) x0))
  have e10 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op (op x1 x2) x2) x0)) (op (op x3 x3) x0)) = x3)
  have e11 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e12 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e13 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e15 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 x1) x0) = x1)
  have e17 : ∀ (x0 x1 : M), (op (op x0 (i4 x1 x0)) (i4 x1 x0)) = x1 := fun x0 x1 => ((e8 x0 x1) : (op (op x0 (i4 x1 x0)) (i4 x1 x0)) = x1)
  have e18 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e9 x1 x0) : (i4 (op (op x0 x1) x1) x0) = x1)
  have e32 : ∀ (x0 x1 : M), (i4 (op x0 x1) (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 (op h x1) (i2 x0 x1))) (e13 x0 x1).symm) : (i4 (op x0 x1) (i2 x0 x1)) = (i4 (op (op (i2 x0 x1) x1) x1) (i2 x0 x1))).trans ((e18 (i2 x0 x1) x1) : (i4 (op (op (i2 x0 x1) x1) x1) (i2 x0 x1)) = x1))
  have e35 : ∀ (x0 x1 : M), (i4 x0 (i2 (i2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h (i2 (i2 x0 x1) x1))) (e13 x0 x1).symm) : (i4 x0 (i2 (i2 x0 x1) x1)) = (i4 (op (i2 x0 x1) x1) (i2 (i2 x0 x1) x1))).trans ((e32 (i2 x0 x1) x1) : (i4 (op (i2 x0 x1) x1) (i2 (i2 x0 x1) x1)) = x1))
  have e42 : ∀ (x0 x1 : M), (i3 x0 (op x1 (i4 x0 x1))) = (i4 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (op x1 (i4 x0 x1)))) (e17 x1 x0).symm) : (i3 x0 (op x1 (i4 x0 x1))) = (i3 (op (op x1 (i4 x0 x1)) (i4 x0 x1)) (op x1 (i4 x0 x1)))).trans ((e16 (op x1 (i4 x0 x1)) (i4 x0 x1)) : (i3 (op (op x1 (i4 x0 x1)) (i4 x0 x1)) (op x1 (i4 x0 x1))) = (i4 x0 x1)))
  have e63 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x0)) (op (op x2 x2) x0))) (e17 x0 x1).symm) : (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = (op (op x0 (op (op (op x0 (i4 x1 x0)) (i4 x1 x0)) x0)) (op (op x2 x2) x0))).trans ((e10 x0 x0 (i4 x1 x0) x2) : (op (op x0 (op (op (op x0 (i4 x1 x0)) (i4 x1 x0)) x0)) (op (op x2 x2) x0)) = x2))
  have e76 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op x2 x2) x0))) (e13 x1 x0).symm) : (op (op x0 x1) (op (op x2 x2) x0)) = (op (op x0 (op (i2 x1 x0) x0)) (op (op x2 x2) x0))).trans ((e63 x0 (i2 x1 x0) x2) : (op (op x0 (op (i2 x1 x0) x0)) (op (op x2 x2) x0)) = x2))
  have e81 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (i4 x0 x1) := fun x0 x1 => (((e18 x1 (op (op x0 x0) x1)).symm : (op (op x0 x0) x1) = (i4 (op (op x1 (op (op x0 x0) x1)) (op (op x0 x0) x1)) x1)).trans ((congrArg (fun (h : M) => (i4 h x1)) (e63 x1 (op x0 x0) x0)) : (i4 (op (op x1 (op (op x0 x0) x1)) (op (op x0 x0) x1)) x1) = (i4 x0 x1)))
  have e91 : ∀ (x0 x1 : M), (i4 (i1 x0) x1) = (op x0 x1) := fun x0 x1 => (((e81 (i1 x0) x1).symm : (i4 (i1 x0) x1) = (op (op (i1 x0) (i1 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e11 x0)) : (op (op (i1 x0) (i1 x0)) x1) = (op x0 x1)))
  have e92 : ∀ (x0 x1 : M), (op x0 x0) = (i2 (i4 x0 x1) x1) := fun x0 x1 => (((e14 (op x0 x0) x1).symm : (op x0 x0) = (i2 (op (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (i2 h x1)) (e81 x0 x1)) : (i2 (op (op x0 x0) x1) x1) = (i2 (i4 x0 x1) x1)))
  have e112 : ∀ (x0 x1 : M), (op x0 (i2 (i2 (i1 x0) x1) x1)) = x1 := fun x0 x1 => (((e91 x0 (i2 (i2 (i1 x0) x1) x1)).symm : (op x0 (i2 (i2 (i1 x0) x1) x1)) = (i4 (i1 x0) (i2 (i2 (i1 x0) x1) x1))).trans ((e35 (i1 x0) x1) : (i4 (i1 x0) (i2 (i2 (i1 x0) x1) x1)) = x1))
  have e124 : ∀ (x0 x1 : M), (i1 (i2 (i4 x0 x1) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e92 x0 x1).symm) : (i1 (i2 (i4 x0 x1) x1)) = (i1 (op x0 x0))).trans ((e12 x0) : (i1 (op x0 x0)) = x0))
  obtain ⟨d1, e141⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (i2 (i4 x0 x0) x0) := ⟨fun x0 => (i2 (i4 x0 x0) x0), fun x0 => rfl⟩
  have e142 : ∀ (x0 : M), (op x0 x0) = (d1 x0) := fun x0 => (((e92 x0 x0) : (op x0 x0) = (i2 (i4 x0 x0) x0)).trans ((e141 x0).symm : (i2 (i4 x0 x0) x0) = (d1 x0)))
  have e143 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e141 x0)) : (i1 (d1 x0)) = (i1 (i2 (i4 x0 x0) x0))).trans ((e124 x0 x0) : (i1 (i2 (i4 x0 x0) x0)) = x0))
  have e161 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (i4 x0 x1) := fun x0 x1 => (((e91 (d1 x0) x1).symm : (op (d1 x0) x1) = (i4 (i1 (d1 x0)) x1)).trans ((congrArg (fun (h : M) => (i4 h x1)) (e143 x0)) : (i4 (i1 (d1 x0)) x1) = (i4 x0 x1)))
  have e172 : ∀ (x0 x1 : M), (i4 x0 (i3 x1 (d1 x0))) = x1 := fun x0 x1 => (((e161 x0 (i3 x1 (d1 x0))).symm : (i4 x0 (i3 x1 (d1 x0))) = (op (d1 x0) (i3 x1 (d1 x0)))).trans ((e15 (d1 x0) x1) : (op (d1 x0) (i3 x1 (d1 x0))) = x1))
  have e199 : ∀ (x0 x1 : M), (i3 x0 (op (i3 x1 (d1 x0)) x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (i3 x0 (op (i3 x1 (d1 x0)) h))) (e172 x0 x1).symm) : (i3 x0 (op (i3 x1 (d1 x0)) x1)) = (i3 x0 (op (i3 x1 (d1 x0)) (i4 x0 (i3 x1 (d1 x0)))))).trans ((e42 x0 (i3 x1 (d1 x0))) : (i3 x0 (op (i3 x1 (d1 x0)) (i4 x0 (i3 x1 (d1 x0))))) = (i4 x0 (i3 x1 (d1 x0))))).trans ((e172 x0 x1) : (i4 x0 (i3 x1 (d1 x0))) = x1))
  obtain ⟨d2, e231⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (i2 (i1 x1) x0) x0) := ⟨fun x0 x1 => (i2 (i2 (i1 x1) x0) x0), fun x0 x1 => rfl⟩
  have e233 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e231 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (i2 (i2 (i1 x0) x1) x1))).trans ((e112 x0 x1) : (op x0 (i2 (i2 (i1 x0) x1) x1)) = x1))
  have e244 : ∀ (x0 x1 : M), (i3 x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1)) (e233 x1 x0).symm) : (i3 x0 x1) = (i3 (op x1 (d2 x0 x1)) x1)).trans ((e16 x1 (d2 x0 x1)) : (i3 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e359 : ∀ (x0 x1 : M), (d2 x0 (op (d2 x1 (d1 x0)) x1)) = x1 := fun x0 x1 => ((((e244 x0 (op (d2 x1 (d1 x0)) x1)).symm : (d2 x0 (op (d2 x1 (d1 x0)) x1)) = (i3 x0 (op (d2 x1 (d1 x0)) x1))).trans ((congrArg (fun (h : M) => (i3 x0 (op h x1))) (e244 x1 (d1 x0)).symm) : (i3 x0 (op (d2 x1 (d1 x0)) x1)) = (i3 x0 (op (i3 x1 (d1 x0)) x1)))).trans ((e199 x0 x1) : (i3 x0 (op (i3 x1 (d1 x0)) x1)) = x1))
  obtain ⟨d3, e361⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x0 (d1 x1)) x0) := ⟨fun x0 x1 => (op (d2 x0 (d1 x1)) x0), fun x0 x1 => rfl⟩
  have e363 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e361 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (op (d2 x1 (d1 x0)) x1))).trans ((e359 x0 x1) : (d2 x0 (op (d2 x1 (d1 x0)) x1)) = x1))
  have e370 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e363 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e233 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e599 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i4 x2 x0)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e161 x2 x0).symm) : (op (op x0 x1) (i4 x2 x0)) = (op (op x0 x1) (op (d1 x2) x0))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op h x0))) (e142 x2).symm) : (op (op x0 x1) (op (d1 x2) x0)) = (op (op x0 x1) (op (op x2 x2) x0)))).trans ((e76 x0 x1 x2) : (op (op x0 x1) (op (op x2 x2) x0)) = x2))
  have e609 : ∀ (x0 x1 x2 : M), (op x0 (i4 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i4 x1 x2))) (e233 x2 x0).symm) : (op x0 (i4 x1 x2)) = (op (op x2 (d2 x0 x2)) (i4 x1 x2))).trans ((e599 x2 (d2 x0 x2) x1) : (op (op x2 (d2 x0 x2)) (i4 x1 x2)) = x1))
  have e723 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e370 (i4 x1 x0) x0).symm : x0 = (op (d3 (i4 x1 x0) x0) (i4 x1 x0))).trans ((e609 (d3 (i4 x1 x0) x0) x1 x0) : (op (d3 (i4 x1 x0) x0) (i4 x1 x0)) = x1))
  intro ua ub
  exact (e723 ua ua).symm.trans (e723 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x2 x3) x3) x1)) (op (op x0 x0) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
