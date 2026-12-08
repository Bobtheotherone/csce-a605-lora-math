import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op x2 x2)) x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op x2 x2)) x0)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c910 c910)) c900) = (op (op c901 (op c910 c910)) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1)
    have s2_4 : (op (op c900 (op c910 c910)) c900) = (op (op c901 (op c910 c910)) c901) := (hyp : (op (op c900 (op c910 c910)) c900) = (op (op c901 (op c910 c910)) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op (op c900 c900) (op (op c900 (op c910 c910)) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) h) c910)) s2_4) : (op (op (op c900 c900) (op (op c900 (op c910 c910)) c900)) c910) = (op (op (op c900 c900) (op (op c901 (op c910 c910)) c901)) c910))).trans ((s2_3 c900 c901 c910) : (op (op (op c900 c900) (op (op c901 (op c910 c910)) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op x1 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x1 x1)) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x1 x1)) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x1)) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x1 x1)) x0) x1) x0 (e2 x1 (op (op x0 (op x1 x1)) x0))
  have j4 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1)) = x0)
    have s4_8 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (s4_6 x1 x2).symm) : (op (op (op x0 x0) x1) x2) = (op (op (op x0 x0) (op (op (i1 x1 x2) (op x2 x2)) (i1 x1 x2))) x2)).trans ((s4_5 x0 (i1 x1 x2) x2) : (op (op (op x0 x0) (op (op (i1 x1 x2) (op x2 x2)) (i1 x1 x2))) x2) = (i1 x1 x2)))
    have s4_15 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s4_10 c900 c900 x0).symm : (i1 c900 x0) = (op (op (op c900 c900) c900) x0)).trans ((congrArg (fun (h : M) => (op h x0)) s4_8) : (op (op (op c900 c900) c900) x0) = (op (op (op c901 c901) c901) x0))).trans ((s4_10 c901 c901 x0) : (op (op (op c901 c901) c901) x0) = (i1 c901 x0)))
    have s4_19 : c900 = c901 := (((((s4_6 c900 c900).symm : c900 = (op (op (i1 c900 c900) (op c900 c900)) (i1 c900 c900))).trans ((congrArg (fun (h : M) => (op (op h (op c900 c900)) (i1 c900 c900))) (s4_15 c900)) : (op (op (i1 c900 c900) (op c900 c900)) (i1 c900 c900)) = (op (op (i1 c901 c900) (op c900 c900)) (i1 c900 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c900) (op c900 c900)) h)) (s4_15 c900)) : (op (op (i1 c901 c900) (op c900 c900)) (i1 c900 c900)) = (op (op (i1 c901 c900) (op c900 c900)) (i1 c901 c900)))).trans ((s4_6 c901 c900) : (op (op (i1 c901 c900) (op c900 c900)) (i1 c901 c900)) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => j4 (i2 (op (op x0 x0) x0)) x0 (e4 (op (op x0 x0) x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (op x1 x1)) (i1 x0 x1)) = x0)
    have s6_9 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x1)) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x1 x1)) x0) x1) = x0)
    have s6_10 : ∀ (x0 : M), (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0 := fun x0 => ((e4 x0) : (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0)
    have s6_11 : ∀ (x0 : M), (i2 (op (op x0 x0) x0)) = x0 := fun x0 => ((e5 x0) : (i2 (op (op x0 x0) x0)) = x0)
    have s6_14 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (s6_8 x1 x2).symm) : (op (op (op x0 x0) x1) x2) = (op (op (op x0 x0) (op (op (i1 x1 x2) (op x2 x2)) (i1 x1 x2))) x2)).trans ((s6_7 x0 (i1 x1 x2) x2) : (op (op (op x0 x0) (op (op (i1 x1 x2) (op x2 x2)) (i1 x1 x2))) x2) = (i1 x1 x2)))
    have s6_18 : ∀ (x0 x1 : M), (i1 (i2 x0) x1) = (op x0 x1) := fun x0 x1 => (((s6_14 (i2 x0) (i2 x0) x1).symm : (i1 (i2 x0) x1) = (op (op (op (i2 x0) (i2 x0)) (i2 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (s6_10 x0)) : (op (op (op (i2 x0) (i2 x0)) (i2 x0)) x1) = (op x0 x1)))
    have s6_25 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x1 x1)) (op x0 x1)) = (i2 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) (op x1 x1)) h)) (s6_18 x0 x1).symm) : (op (op (op x0 x1) (op x1 x1)) (op x0 x1)) = (op (op (op x0 x1) (op x1 x1)) (i1 (i2 x0) x1))).trans ((congrArg (fun (h : M) => (op (op h (op x1 x1)) (i1 (i2 x0) x1))) (s6_18 x0 x1).symm) : (op (op (op x0 x1) (op x1 x1)) (i1 (i2 x0) x1)) = (op (op (i1 (i2 x0) x1) (op x1 x1)) (i1 (i2 x0) x1)))).trans ((s6_8 (i2 x0) x1) : (op (op (i1 (i2 x0) x1) (op x1 x1)) (i1 (i2 x0) x1)) = (i2 x0)))
    have s6_40 : ∀ (x0 : M), (op x0 x0) = (i2 (i2 x0)) := fun x0 => (((s6_11 (op x0 x0)).symm : (op x0 x0) = (i2 (op (op (op x0 x0) (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i2 h)) (s6_25 x0 x0)) : (i2 (op (op (op x0 x0) (op x0 x0)) (op x0 x0))) = (i2 (i2 x0))))
    have s6_47 : ∀ (x0 x1 : M), (i2 (op (op x0 x0) x1)) = x1 := fun x0 x1 => (((((s6_25 (op (op x0 x0) x1) x0).symm : (i2 (op (op x0 x0) x1)) = (op (op (op (op (op x0 x0) x1) x0) (op x0 x0)) (op (op (op x0 x0) x1) x0))).trans ((congrArg (fun (h : M) => (op (op h (op x0 x0)) (op (op (op x0 x0) x1) x0))) (s6_14 x0 x1 x0)) : (op (op (op (op (op x0 x0) x1) x0) (op x0 x0)) (op (op (op x0 x0) x1) x0)) = (op (op (i1 x1 x0) (op x0 x0)) (op (op (op x0 x0) x1) x0)))).trans ((congrArg (fun (h : M) => (op (op (i1 x1 x0) (op x0 x0)) h)) (s6_14 x0 x1 x0)) : (op (op (i1 x1 x0) (op x0 x0)) (op (op (op x0 x0) x1) x0)) = (op (op (i1 x1 x0) (op x0 x0)) (i1 x1 x0)))).trans ((s6_8 x1 x0) : (op (op (i1 x1 x0) (op x0 x0)) (i1 x1 x0)) = x1))
    have s6_56 : ∀ (x0 x1 : M), (i2 (op (i2 (i2 x0)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1))) (s6_40 x0).symm) : (i2 (op (i2 (i2 x0)) x1)) = (i2 (op (op x0 x0) x1))).trans ((s6_47 x0 x1) : (i2 (op (op x0 x0) x1)) = x1))
    have s6_59 : ∀ (x0 x1 : M), (i2 (op (i2 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op (i2 h) x1))) (s6_56 x0 x0).symm) : (i2 (op (i2 x0) x1)) = (i2 (op (i2 (i2 (op (i2 (i2 x0)) x0))) x1))).trans ((s6_56 (op (i2 (i2 x0)) x0) x1) : (i2 (op (i2 (i2 (op (i2 (i2 x0)) x0))) x1)) = x1))
    have s6_62 : ∀ (x0 x1 : M), (i2 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1))) (s6_59 x0 x0).symm) : (i2 (op x0 x1)) = (i2 (op (i2 (op (i2 x0) x0)) x1))).trans ((s6_59 (op (i2 x0) x0) x1) : (i2 (op (i2 (op (i2 x0) x0)) x1)) = x1))
    have s6_63 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((s6_18 (op x0 x1) x2).symm : (op (op x0 x1) x2) = (i1 (i2 (op x0 x1)) x2)).trans ((congrArg (fun (h : M) => (i1 h x2)) (s6_62 x0 x1)) : (i1 (i2 (op x0 x1)) x2) = (i1 x1 x2)))
    have s6_64 : ∀ (x0 : M), (i2 (i2 (i2 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (s6_40 x0).symm) : (i2 (i2 (i2 x0))) = (i2 (op x0 x0))).trans ((s6_62 x0 x0) : (i2 (op x0 x0)) = x0))
    have s6_66 : ∀ (x0 x1 : M), (op x0 x1) = (i2 (i2 x1)) := fun x0 x1 => (((s6_64 (op x0 x1)).symm : (op x0 x1) = (i2 (i2 (i2 (op x0 x1))))).trans ((congrArg (fun (h : M) => (i2 (i2 h))) (s6_62 x0 x1)) : (i2 (i2 (i2 (op x0 x1)))) = (i2 (i2 x1))))
    have s6_67 : ∀ (x0 x1 : M), (i1 x0 x1) = (i2 (i2 x1)) := fun x0 x1 => ((((s6_63 x0 x0 x1).symm : (i1 x0 x1) = (op (op x0 x0) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (s6_66 x0 x0)) : (op (op x0 x0) x1) = (op (i2 (i2 x0)) x1))).trans ((s6_66 (i2 (i2 x0)) x1) : (op (i2 (i2 x0)) x1) = (i2 (i2 x1))))
    have s6_68 : ∀ (x0 x1 : M), (i2 (i2 x0)) = x1 := fun x0 x1 => (((((((s6_67 (i2 (i2 x1)) x0).symm : (i2 (i2 x0)) = (i1 (i2 (i2 x1)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (s6_66 (i2 x0) x1).symm) : (i1 (i2 (i2 x1)) x0) = (i1 (op (i2 x0) x1) x0))).trans ((congrArg (fun (h : M) => (i1 (op (i2 h) x1) x0)) (s6_64 x0).symm) : (i1 (op (i2 x0) x1) x0) = (i1 (op (i2 (i2 (i2 (i2 x0)))) x1) x0))).trans ((congrArg (fun (h : M) => (i1 (op h x1) x0)) (s6_66 x1 (i2 (i2 x0))).symm) : (i1 (op (i2 (i2 (i2 (i2 x0)))) x1) x0) = (i1 (op (op x1 (i2 (i2 x0))) x1) x0))).trans ((congrArg (fun (h : M) => (i1 (op (op x1 h) x1) x0)) (s6_66 x0 x0).symm) : (i1 (op (op x1 (i2 (i2 x0))) x1) x0) = (i1 (op (op x1 (op x0 x0)) x1) x0))).trans ((s6_9 x1 x0) : (i1 (op (op x1 (op x0 x0)) x1) x0) = x1))
    exact (((s6_68 c900 c900).symm : c900 = (i2 (i2 c900))).trans ((s6_68 c900 c901) : (i2 (i2 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x0 x0) x1) x1) x0 (e6 x1 (op (op x0 x0) x1))
  have j8 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1)
    have s8_14 : ∀ (x0 x1 : M), (op (op (i3 x0 x1) (i3 x0 x1)) x1) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (op (i3 x0 x1) (i3 x0 x1)) x1) = x0)
    have s8_20 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s8_14 x0 (op (op x2 (op x1 x1)) x2)).symm) : (op x0 x1) = (op (op (op (i3 x0 (op (op x2 (op x1 x1)) x2)) (i3 x0 (op (op x2 (op x1 x1)) x2))) (op (op x2 (op x1 x1)) x2)) x1)).trans ((s8_9 (i3 x0 (op (op x2 (op x1 x1)) x2)) x2 x1) : (op (op (op (i3 x0 (op (op x2 (op x1 x1)) x2)) (i3 x0 (op (op x2 (op x1 x1)) x2))) (op (op x2 (op x1 x1)) x2)) x1) = x2))
    exact (((s8_20 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s8_20 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op (i4 x2 x1) x1) (i4 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op (op x0 x1) x0) x1) x0 (e8 x1 (op (op x0 x1) x0))
  have e12 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1)
  have e18 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op (op x0 x0) x1) x1) = x0)
  have e19 : ∀ (x0 x1 : M), (op (op (i4 x0 x1) x1) (i4 x0 x1)) = x0 := fun x0 x1 => ((e8 x1 x0) : (op (op (i4 x0 x1) x1) (i4 x0 x1)) = x0)
  have e20 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e9 x0 x1) : (i4 (op (op x0 x1) x0) x1) = x0)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e25 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e24 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e31 : ∀ (x1 x2 : M), (op (i3 (op x2 x1) x1) (i3 (op x2 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i3 (op h x1) x1)) (fun (h : M) => ⟨(op h h), (e18 h x1)⟩) (op (i3 (op x2 x1) x1) (i3 (op x2 x1) x1)) x2 (e18 (i3 (op x2 x1) x1) x1)
  have e32 : ∀ (x0 x1 : M), (op (i3 (op x0 x1) x1) (i3 (op x0 x1) x1)) = x0 := fun x0 x1 => ((e31 x1 x0) : (op (i3 (op x0 x1) x1) (i3 (op x0 x1) x1)) = x0)
  have e33 : ∀ (x0 : M), (i3 (d1 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i3 h x0)) (e25 x0).symm) : (i3 (d1 x0) x0) = (i3 (op (op x0 x0) x0) x0)).trans ((e18 x0 x0) : (i3 (op (op x0 x0) x0) x0) = x0))
  have e36 : ∀ (x0 : M), (i4 (d1 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i4 h x0)) (e25 x0).symm) : (i4 (d1 x0) x0) = (i4 (op (op x0 x0) x0) x0)).trans ((e20 x0 x0) : (i4 (op (op x0 x0) x0) x0) = x0))
  obtain ⟨d2, e60⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e61 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x0) = (d2 x0 x1) := fun x0 x1 => ((e60 x0 x1).symm : (op (op x0 (op x1 x1)) x0) = (d2 x0 x1))
  have e74 : ∀ (x0 x1 : M), (i4 (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h (op x1 x1))) (e61 x0 x1).symm) : (i4 (d2 x0 x1) (op x1 x1)) = (i4 (op (op x0 (op x1 x1)) x0) (op x1 x1))).trans ((e20 x0 (op x1 x1)) : (i4 (op (op x0 (op x1 x1)) x0) (op x1 x1)) = x0))
  have e86 : ∀ (x0 x1 x2 : M), (i4 (d2 x0 (i3 (op x1 x2) x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (d2 x0 (i3 (op x1 x2) x2)) h)) (e32 x1 x2).symm) : (i4 (d2 x0 (i3 (op x1 x2) x2)) x1) = (i4 (d2 x0 (i3 (op x1 x2) x2)) (op (i3 (op x1 x2) x2) (i3 (op x1 x2) x2)))).trans ((e74 x0 (i3 (op x1 x2) x2)) : (i4 (d2 x0 (i3 (op x1 x2) x2)) (op (i3 (op x1 x2) x2) (i3 (op x1 x2) x2))) = x0))
  have e122 : ∀ (x1 x2 x3 : M), (d2 (i4 x3 x1) (i3 (op x1 x2) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i4 h x1)) (fun (h : M) => ⟨(d2 h (i3 (op x1 x2) x2)), (e86 h x1 x2)⟩) (d2 (i4 x3 x1) (i3 (op x1 x2) x2)) x3 (e86 (i4 x3 x1) x1 x2)
  obtain ⟨d3, e123⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 x0 (i3 (op x1 x0) x0)) := ⟨fun x0 x1 => (d2 x0 (i3 (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e125 : ∀ (x0 x1 : M), (i4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h x1)) (e123 x0 x1)) : (i4 (d3 x0 x1) x1) = (i4 (d2 x0 (i3 (op x1 x0) x0)) x1)).trans ((e86 x0 x1 x0) : (i4 (d2 x0 (i3 (op x1 x0) x0)) x1) = x0))
  have e126 : ∀ (x0 x1 : M), (d3 (i4 x0 x1) x1) = x0 := fun x0 x1 => (((e123 (i4 x0 x1) x1) : (d3 (i4 x0 x1) x1) = (d2 (i4 x0 x1) (i3 (op x1 (i4 x0 x1)) (i4 x0 x1)))).trans ((e122 x1 (i4 x0 x1) x0) : (d2 (i4 x0 x1) (i3 (op x1 (i4 x0 x1)) (i4 x0 x1))) = x0))
  have e133 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d3 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e125 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (i4 (d3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (i4 (d3 x0 x1) x1))) (e125 x0 x1).symm) : (op (op x0 x1) (i4 (d3 x0 x1) x1)) = (op (op (i4 (d3 x0 x1) x1) x1) (i4 (d3 x0 x1) x1)))).trans ((e19 (d3 x0 x1) x1) : (op (op (i4 (d3 x0 x1) x1) x1) (i4 (d3 x0 x1) x1)) = (d3 x0 x1)))
  have e135 : ∀ (x0 : M), (d3 x0 x0) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e36 x0).symm) : (d3 x0 x0) = (d3 (i4 (d1 x0) x0) x0)).trans ((e126 (d1 x0) x0) : (d3 (i4 (d1 x0) x0) x0) = (d1 x0)))
  have e156 : ∀ (x0 x1 x2 : M), (i4 (d2 x0 (i3 (d3 x1 x2) x1)) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (d2 x0 (i3 h x1)) (op x1 x2))) (e133 x1 x2).symm) : (i4 (d2 x0 (i3 (d3 x1 x2) x1)) (op x1 x2)) = (i4 (d2 x0 (i3 (op (op x1 x2) x1) x1)) (op x1 x2))).trans ((e86 x0 (op x1 x2) x1) : (i4 (d2 x0 (i3 (op (op x1 x2) x1) x1)) (op x1 x2)) = x0))
  obtain ⟨d4, e223⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (d2 x0 (i3 (d3 x1 x2) x1)) := ⟨fun x0 x1 x2 => (d2 x0 (i3 (d3 x1 x2) x1)), fun x0 x1 x2 => rfl⟩
  have e224 : ∀ (x0 x1 x2 : M), (d2 x0 (i3 (d3 x1 x2) x1)) = (d4 x0 x1 x2) := fun x0 x1 x2 => ((e223 x0 x1 x2).symm : (d2 x0 (i3 (d3 x1 x2) x1)) = (d4 x0 x1 x2))
  have e225 : ∀ (x0 x1 x2 : M), (i4 (d4 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (op x1 x2))) (e223 x0 x1 x2)) : (i4 (d4 x0 x1 x2) (op x1 x2)) = (i4 (d2 x0 (i3 (d3 x1 x2) x1)) (op x1 x2))).trans ((e156 x0 x1 x2) : (i4 (d2 x0 (i3 (d3 x1 x2) x1)) (op x1 x2)) = x0))
  have e236 : ∀ (x0 x1 x2 : M), (d3 x0 (op x1 x2)) = (d4 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (op x1 x2))) (e225 x0 x1 x2).symm) : (d3 x0 (op x1 x2)) = (d3 (i4 (d4 x0 x1 x2) (op x1 x2)) (op x1 x2))).trans ((e126 (d4 x0 x1 x2) (op x1 x2)) : (d3 (i4 (d4 x0 x1 x2) (op x1 x2)) (op x1 x2)) = (d4 x0 x1 x2)))
  have e254 : ∀ (x0 x1 : M), (d4 x0 x1 x1) = (d2 x0 x1) := fun x0 x1 => ((((e224 x0 x1 x1).symm : (d4 x0 x1 x1) = (d2 x0 (i3 (d3 x1 x1) x1))).trans ((congrArg (fun (h : M) => (d2 x0 (i3 h x1))) (e135 x1)) : (d2 x0 (i3 (d3 x1 x1) x1)) = (d2 x0 (i3 (d1 x1) x1)))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e33 x1)) : (d2 x0 (i3 (d1 x1) x1)) = (d2 x0 x1)))
  have e988 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (d2 x1 x2)) x2) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (e254 x1 x2).symm) : (op (op (op x0 x0) (d2 x1 x2)) x2) = (op (op (op x0 x0) (d4 x1 x2 x2)) x2)).trans ((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (e236 x1 x2 x2).symm) : (op (op (op x0 x0) (d4 x1 x2 x2)) x2) = (op (op (op x0 x0) (d3 x1 (op x2 x2))) x2))).trans ((congrArg (fun (h : M) => (op (op (op x0 x0) h) x2)) (e133 x1 (op x2 x2)).symm) : (op (op (op x0 x0) (d3 x1 (op x2 x2))) x2) = (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2))).trans ((e12 x0 x1 x2) : (op (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) x2) = x1))
  have e989 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (d2 (op x3 x2) x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op x0 x0) (d2 h x2)), (e988 x0 h x2)⟩) (op (op x0 x0) (d2 (op x3 x2) x2)) x3 (e988 x0 (op x3 x2) x2)
  have e990 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (d2 (op x1 x2) x2)) = x1 := fun x0 x1 x2 => ((e989 x0 x2 x1) : (op (op x0 x0) (d2 (op x1 x2) x2)) = x1)
  have e1033 : ∀ (x0 x1 x2 : M), (i3 x0 (d2 (op x0 x1) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (d2 (op x0 x1) x1))) (e990 x2 x0 x1).symm) : (i3 x0 (d2 (op x0 x1) x1)) = (i3 (op (op x2 x2) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1))).trans ((e18 x2 (d2 (op x0 x1) x1)) : (i3 (op (op x2 x2) (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) = x2))
  intro ua ub
  exact (e1033 ua ua ua).symm.trans (e1033 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op (op x0 (op x2 x2)) x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
