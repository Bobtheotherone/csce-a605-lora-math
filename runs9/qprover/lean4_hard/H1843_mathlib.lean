import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x0)) x1) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op c910 c900)) c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) h) c910) (op c910 c910))) s2_4) : (op (op (op (op c910 c900) (op c910 c900)) c910) (op c910 c910)) = (op (op (op (op c910 c900) (op c910 c901)) c910) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c900) (op c910 c901)) c910) (op c910 c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) (op c900 c910)) = (op (op c901 c911) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s4_5 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s4_14 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s4_9 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s4_9 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s4_20 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_14 (op x0 (op x0 x1)) x0).symm : x0 = (op (op (op x0 (op x0 x1)) x0) (op x0 x0))).trans ((s4_9 x0 x0 x1) : (op (op (op x0 (op x0 x1)) x0) (op x0 x0)) = x1))
    exact (((s4_20 c900 c900).symm : c900 = c900).trans ((s4_20 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x2) (op (i2 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) (op x0 x1))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x2) (op x0 x1)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x2) (op x0 x1)) x1 x2) x0 (e4 x1 x2 (op (op x0 x2) (op x0 x1)))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) (op c910 c900)) = (op (op c910 c911) (op c910 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_9 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
    have s6_11 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x0 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e5 x0 x2 x1) : (i2 (op (op x0 x1) (op x0 x2)) x2 x1) = x0)
    have s6_14 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) (i1 x2 x0) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 x1) h) (i1 x2 x0) x1)) (s6_8 x0 x2).symm) : (i2 (op (op x0 x1) x2) (i1 x2 x0) x1) = (i2 (op (op x0 x1) (op x0 (i1 x2 x0))) (i1 x2 x0) x1)).trans ((s6_11 x0 x1 (i1 x2 x0)) : (i2 (op (op x0 x1) (op x0 (i1 x2 x0))) (i1 x2 x0) x1) = x0))
    have s6_18 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s6_8 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s6_7 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s6_39 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s6_18 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s6_18 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s6_42 : ∀ (x0 x1 : M), (i1 x0 (op x1 x0)) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x1 x0))) (s6_39 x1 x0).symm) : (i1 x0 (op x1 x0)) = (i1 (op (op x1 x0) (op x0 x0)) (op x1 x0))).trans ((s6_9 (op x1 x0) (op x0 x0)) : (i1 (op (op x1 x0) (op x0 x0)) (op x1 x0)) = (op x0 x0)))
    have s6_43 : ∀ (x0 : M), (i2 x0 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h x0 x0)) (s6_39 x0 x0).symm) : (i2 x0 x0 x0) = (i2 (op (op x0 x0) (op x0 x0)) x0 x0)).trans ((s6_11 x0 x0 x0) : (i2 (op (op x0 x0) (op x0 x0)) x0 x0) = x0))
    have s6_48 : ∀ (x0 x1 : M), (i2 x0 (i1 (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 (op x0 x0) x1) x0)) (s6_39 x1 x0).symm) : (i2 x0 (i1 (op x0 x0) x1) x0) = (i2 (op (op x1 x0) (op x0 x0)) (i1 (op x0 x0) x1) x0)).trans ((s6_14 x1 x0 (op x0 x0)) : (i2 (op (op x1 x0) (op x0 x0)) (i1 (op x0 x0) x1) x0) = x1))
    have s6_57 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = x1 := fun x0 x1 => (((((s6_48 x1 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (i2 x1 (i1 (op x1 x1) (op x0 (op x1 x1))) x1)).trans ((congrArg (fun (h : M) => (i2 x1 h x1)) (s6_42 (op x1 x1) x0)) : (i2 x1 (i1 (op x1 x1) (op x0 (op x1 x1))) x1) = (i2 x1 (op (op x1 x1) (op x1 x1)) x1))).trans ((congrArg (fun (h : M) => (i2 x1 h x1)) (s6_39 x1 x1)) : (i2 x1 (op (op x1 x1) (op x1 x1)) x1) = (i2 x1 x1 x1))).trans ((s6_43 x1) : (i2 x1 x1 x1) = x1))
    have s6_58 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x0 x1) := fun x0 x1 => (((s6_9 x1 (op x0 x0)).symm : (op x0 x0) = (i1 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (s6_57 x1 x0)) : (i1 (op x1 (op x0 x0)) x1) = (i1 x0 x1)))
    have s6_59 : ∀ (x0 x1 : M), (i2 x0 x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x0 x1)) (s6_57 (op x0 x1) x0).symm) : (i2 x0 x0 x1) = (i2 (op (op x0 x1) (op x0 x0)) x0 x1)).trans ((s6_11 x0 x1 x0) : (i2 (op (op x0 x1) (op x0 x0)) x0 x1) = x0))
    have s6_79 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((s6_59 x0 x0).symm : x0 = (i2 x0 x0 x0)).trans ((congrArg (fun (h : M) => (i2 x0 h x0)) (s6_57 (op x0 x0) x0).symm) : (i2 x0 x0 x0) = (i2 x0 (op (op x0 x0) (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (i2 x0 h x0)) (s6_58 (op x0 x0) x1)) : (i2 x0 (op (op x0 x0) (op x0 x0)) x0) = (i2 x0 (i1 (op x0 x0) x1) x0))).trans ((s6_48 x0 x1) : (i2 x0 (i1 (op x0 x0) x1) x0) = x1))
    exact (((s6_79 c900 c900).symm : c900 = c900).trans ((s6_79 c900 c901) : c900 = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (op x1 (i3 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) (op x1 x0))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) (op x1 x0))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c900) (op c911 c910)) = (op (op c911 c901) (op c911 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s8_11 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
    have s8_13 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x0 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e5 x0 x2 x1) : (i2 (op (op x0 x1) (op x0 x2)) x2 x1) = x0)
    have s8_18 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) (i1 x2 x0) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op x0 x1) h) (i1 x2 x0) x1)) (s8_10 x0 x2).symm) : (i2 (op (op x0 x1) x2) (i1 x2 x0) x1) = (i2 (op (op x0 x1) (op x0 (i1 x2 x0))) (i1 x2 x0) x1)).trans ((s8_13 x0 x1 (i1 x2 x0)) : (i2 (op (op x0 x1) (op x0 (i1 x2 x0))) (i1 x2 x0) x1) = x0))
    have s8_60 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) (op x1 x1))) (s8_10 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) (op x1 x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1))).trans ((s8_9 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) (op x1 x1)) = x2))
    have s8_88 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (s8_60 x0 x1 x0).symm) : (op (op x0 x1) (op x1 x1)) = (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1))).trans ((s8_60 (op (op x0 (op x1 x0)) x1) x1 x1) : (op (op (op (op (op x0 (op x1 x0)) x1) (op x1 x1)) x1) (op x1 x1)) = x1))
    have s8_91 : ∀ (x0 x1 : M), (i1 x0 (op x1 x0)) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x1 x0))) (s8_88 x1 x0).symm) : (i1 x0 (op x1 x0)) = (i1 (op (op x1 x0) (op x0 x0)) (op x1 x0))).trans ((s8_11 (op x1 x0) (op x0 x0)) : (i1 (op (op x1 x0) (op x0 x0)) (op x1 x0)) = (op x0 x0)))
    have s8_92 : ∀ (x0 : M), (i2 x0 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h x0 x0)) (s8_88 x0 x0).symm) : (i2 x0 x0 x0) = (i2 (op (op x0 x0) (op x0 x0)) x0 x0)).trans ((s8_13 x0 x0 x0) : (i2 (op (op x0 x0) (op x0 x0)) x0 x0) = x0))
    have s8_97 : ∀ (x0 x1 : M), (i2 x0 (i1 (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i1 (op x0 x0) x1) x0)) (s8_88 x1 x0).symm) : (i2 x0 (i1 (op x0 x0) x1) x0) = (i2 (op (op x1 x0) (op x0 x0)) (i1 (op x0 x0) x1) x0)).trans ((s8_18 x1 x0 (op x0 x0)) : (i2 (op (op x1 x0) (op x0 x0)) (i1 (op x0 x0) x1) x0) = x1))
    have s8_112 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = x1 := fun x0 x1 => (((((s8_97 x1 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (i2 x1 (i1 (op x1 x1) (op x0 (op x1 x1))) x1)).trans ((congrArg (fun (h : M) => (i2 x1 h x1)) (s8_91 (op x1 x1) x0)) : (i2 x1 (i1 (op x1 x1) (op x0 (op x1 x1))) x1) = (i2 x1 (op (op x1 x1) (op x1 x1)) x1))).trans ((congrArg (fun (h : M) => (i2 x1 h x1)) (s8_88 x1 x1)) : (i2 x1 (op (op x1 x1) (op x1 x1)) x1) = (i2 x1 x1 x1))).trans ((s8_92 x1) : (i2 x1 x1 x1) = x1))
    have s8_113 : ∀ (x0 x1 : M), (op x0 x0) = (i1 x0 x1) := fun x0 x1 => (((s8_11 x1 (op x0 x0)).symm : (op x0 x0) = (i1 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (s8_112 x1 x0)) : (i1 (op x1 (op x0 x0)) x1) = (i1 x0 x1)))
    have s8_114 : ∀ (x0 x1 : M), (i2 x0 x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x0 x1)) (s8_112 (op x0 x1) x0).symm) : (i2 x0 x0 x1) = (i2 (op (op x0 x1) (op x0 x0)) x0 x1)).trans ((s8_13 x0 x1 x0) : (i2 (op (op x0 x1) (op x0 x0)) x0 x1) = x0))
    have s8_139 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((s8_114 x0 x0).symm : x0 = (i2 x0 x0 x0)).trans ((congrArg (fun (h : M) => (i2 x0 h x0)) (s8_112 (op x0 x0) x0).symm) : (i2 x0 x0 x0) = (i2 x0 (op (op x0 x0) (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (i2 x0 h x0)) (s8_113 (op x0 x0) x1)) : (i2 x0 (op (op x0 x0) (op x0 x0)) x0) = (i2 x0 (i1 (op x0 x0) x1) x0))).trans ((s8_97 x0 x1) : (i2 x0 (i1 (op x0 x0) x1) x0) = x1))
    exact (((s8_139 c900 c900).symm : c900 = c900).trans ((s8_139 c900 c901) : c900 = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (i4 x3 x1 x2)) (op x2 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x0) (op x2 x1))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x0) (op x2 x1))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2)
  have e15 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e18 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x0 x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e5 x0 x2 x1) : (i2 (op (op x0 x1) (op x0 x2)) x2 x1) = x0)
  have e19 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 (i3 x2 x0 x1))) = x2 := fun x0 x1 x2 => ((e6 x0 x1 x2) : (op (op x0 x1) (op x0 (i3 x2 x0 x1))) = x2)
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 (i4 x1 x2 x0)) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e8 x2 x0 x1) : (op (op x0 (i4 x1 x2 x0)) (op x0 x2)) = x1)
  have e29 : ∀ (x1 x2 x3 : M), (op (op (i2 x3 x2 x1) x1) (op (i2 x3 x2 x1) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x2 x1)) (fun (h : M) => ⟨(op (op h x1) (op h x2)), (e18 h x1 x2)⟩) (op (op (i2 x3 x2 x1) x1) (op (i2 x3 x2 x1) x2)) x3 (e18 (i2 x3 x2 x1) x1 x2)
  obtain ⟨d1, e30⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e31 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e30 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e33 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e30 (i2 x0 x1 x2) x2 x1) : (d1 (i2 x0 x1 x2) x2 x1) = (op (op (i2 x0 x1 x2) x2) (op (i2 x0 x1 x2) x1))).trans ((e29 x2 x1 x0) : (op (op (i2 x0 x1 x2) x2) (op (i2 x0 x1 x2) x1)) = x0))
  have e34 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x2 (i1 x0 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op h (op x1 x2)) x2 (i1 x0 x1))) (e15 x1 x0).symm) : (i2 (op x0 (op x1 x2)) x2 (i1 x0 x1)) = (i2 (op (op x1 (i1 x0 x1)) (op x1 x2)) x2 (i1 x0 x1))).trans ((e18 x1 (i1 x0 x1) x2) : (i2 (op (op x1 (i1 x0 x1)) (op x1 x2)) x2 (i1 x0 x1)) = x1))
  have e39 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i1 x2 x0)) = (op (op x0 x1) x2) := fun x0 x1 x2 => (((e31 x0 x1 (i1 x2 x0)).symm : (d1 x0 x1 (i1 x2 x0)) = (op (op x0 x1) (op x0 (i1 x2 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x1) h)) (e15 x0 x2)) : (op (op x0 x1) (op x0 (i1 x2 x0))) = (op (op x0 x1) x2)))
  have e43 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i3 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((e31 x0 x1 (i3 x2 x0 x1)).symm : (d1 x0 x1 (i3 x2 x0 x1)) = (op (op x0 x1) (op x0 (i3 x2 x0 x1)))).trans ((e19 x0 x1 x2) : (op (op x0 x1) (op x0 (i3 x2 x0 x1))) = x2))
  have e44 : ∀ (x0 x1 x3 : M), (i3 (d1 x0 x1 x3) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 x1 h)) (fun (h : M) => ⟨(i3 h x0 x1), (e43 x0 x1 h)⟩) (i3 (d1 x0 x1 x3) x0 x1) x3 (e43 x0 x1 (d1 x0 x1 x3))
  have e45 : ∀ (x0 x1 x2 : M), (i3 (d1 x0 x1 x2) x0 x1) = x2 := fun x0 x1 x2 => ((e44 x0 x1 x2) : (i3 (d1 x0 x1 x2) x0 x1) = x2)
  have e48 : ∀ (x0 x1 x2 : M), (i3 x0 (i2 x0 x1 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i2 x0 x1 x2) x2)) (e33 x0 x1 x2).symm) : (i3 x0 (i2 x0 x1 x2) x2) = (i3 (d1 (i2 x0 x1 x2) x2 x1) (i2 x0 x1 x2) x2)).trans ((e45 (i2 x0 x1 x2) x2 x1) : (i3 (d1 (i2 x0 x1 x2) x2 x1) (i2 x0 x1 x2) x2) = x1))
  have e51 : ∀ (x0 x1 x2 : M), (d1 x0 (i4 x1 x2 x0) x2) = x1 := fun x0 x1 x2 => (((e31 x0 (i4 x1 x2 x0) x2).symm : (d1 x0 (i4 x1 x2 x0) x2) = (op (op x0 (i4 x1 x2 x0)) (op x0 x2))).trans ((e21 x0 x1 x2) : (op (op x0 (i4 x1 x2 x0)) (op x0 x2)) = x1))
  have e65 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x1 (i1 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op x0 (op x1 x2)) h (i1 x0 x1))) (e34 x0 x1 x2).symm) : (i3 (op x0 (op x1 x2)) x1 (i1 x0 x1)) = (i3 (op x0 (op x1 x2)) (i2 (op x0 (op x1 x2)) x2 (i1 x0 x1)) (i1 x0 x1))).trans ((e48 (op x0 (op x1 x2)) x2 (i1 x0 x1)) : (i3 (op x0 (op x1 x2)) (i2 (op x0 (op x1 x2)) x2 (i1 x0 x1)) (i1 x0 x1)) = x2))
  have e72 : ∀ (x0 x1 x2 : M), (op (op x0 (i4 x1 (i1 x2 x0) x0)) x2) = x1 := fun x0 x1 x2 => (((e39 x0 (i4 x1 (i1 x2 x0) x0) x2).symm : (op (op x0 (i4 x1 (i1 x2 x0) x0)) x2) = (d1 x0 (i4 x1 (i1 x2 x0) x0) (i1 x2 x0))).trans ((e51 x0 x1 (i1 x2 x0)) : (d1 x0 (i4 x1 (i1 x2 x0) x0) (i1 x2 x0)) = x1))
  have e84 : ∀ (x0 x1 x3 : M), (op x1 (i3 (op x0 x3) x1 (i1 x0 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 (op x0 h) x1 (i1 x0 x1))) (fun (h : M) => ⟨(op x1 h), (e65 x0 x1 h)⟩) (op x1 (i3 (op x0 x3) x1 (i1 x0 x1))) x3 (e65 x0 x1 (i3 (op x0 x3) x1 (i1 x0 x1)))
  have e85 : ∀ (x0 x1 x2 : M), (op x0 (i3 (op x1 x2) x0 (i1 x1 x0))) = x2 := fun x0 x1 x2 => ((e84 x1 x0 x2) : (op x0 (i3 (op x1 x2) x0 (i1 x1 x0))) = x2)
  have e88 : ∀ (x0 x1 x3 : M), (i3 (op x1 (op x0 x3)) x0 (i1 x1 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i3 (op x1 h) x0 (i1 x1 x0)), (e85 x0 x1 h)⟩) (i3 (op x1 (op x0 x3)) x0 (i1 x1 x0)) x3 (e85 x0 x1 (op x0 x3))
  obtain ⟨d2, e89⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i3 (op x0 x0) x1 (i1 x0 x1)) := ⟨fun x0 x1 => (i3 (op x0 x0) x1 (i1 x0 x1)), fun x0 x1 => rfl⟩
  have e91 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e89 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (i3 (op x1 x1) x0 (i1 x1 x0)))).trans ((e85 x0 x1 x1) : (op x0 (i3 (op x1 x1) x0 (i1 x1 x0))) = x1))
  have e92 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e89 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (i3 (op (op x0 x1) (op x0 x1)) x0 (i1 (op x0 x1) x0))).trans ((e88 x0 (op x0 x1) x1) : (i3 (op (op x0 x1) (op x0 x1)) x0 (i1 (op x0 x1) x0)) = x1))
  have e107 : ∀ (x0 x1 : M), (i1 x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e91 x1 x0).symm) : (i1 x0 x1) = (i1 (op x1 (d2 x0 x1)) x1)).trans ((e16 x1 (d2 x0 x1)) : (i1 (op x1 (d2 x0 x1)) x1) = (d2 x0 x1)))
  have e123 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x2 (d2 x0 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 (op x1 x2)) x2 h)) (e107 x0 x1).symm) : (i2 (op x0 (op x1 x2)) x2 (d2 x0 x1)) = (i2 (op x0 (op x1 x2)) x2 (i1 x0 x1))).trans ((e34 x0 x1 x2) : (i2 (op x0 (op x1 x2)) x2 (i1 x0 x1)) = x1))
  have e153 : ∀ (x0 x1 x2 : M), (op (op x0 (i4 x1 (d2 x2 x0) x0)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (i4 x1 h x0)) x2)) (e107 x2 x0).symm) : (op (op x0 (i4 x1 (d2 x2 x0) x0)) x2) = (op (op x0 (i4 x1 (i1 x2 x0) x0)) x2)).trans ((e72 x0 x1 x2) : (op (op x0 (i4 x1 (i1 x2 x0) x0)) x2) = x1))
  have e159 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 (i4 x0 (d2 x2 x1) x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 (i4 x0 (d2 x2 x1) x1)))) (e153 x1 x0 x2).symm) : (d2 x0 (op x1 (i4 x0 (d2 x2 x1) x1))) = (d2 (op (op x1 (i4 x0 (d2 x2 x1) x1)) x2) (op x1 (i4 x0 (d2 x2 x1) x1)))).trans ((e92 (op x1 (i4 x0 (d2 x2 x1) x1)) x2) : (d2 (op (op x1 (i4 x0 (d2 x2 x1) x1)) x2) (op x1 (i4 x0 (d2 x2 x1) x1))) = x2))
  obtain ⟨d3, e259⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (i4 x1 (d2 x0 x0) x0)) := ⟨fun x0 x1 => (op x0 (i4 x1 (d2 x0 x0) x0)), fun x0 x1 => rfl⟩
  have e261 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e259 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (op x1 (i4 x0 (d2 x1 x1) x1)))).trans ((e159 x0 x1 x1) : (d2 x0 (op x1 (i4 x0 (d2 x1 x1) x1))) = x1))
  have e275 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e261 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e91 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e276 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op (d3 x1 x0) x2)) x2 x1) = (d3 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 (op (d3 x1 x0) x2)) x2 h)) (e261 x0 x1).symm) : (i2 (op x0 (op (d3 x1 x0) x2)) x2 x1) = (i2 (op x0 (op (d3 x1 x0) x2)) x2 (d2 x0 (d3 x1 x0)))).trans ((e123 x0 (d3 x1 x0) x2) : (i2 (op x0 (op (d3 x1 x0) x2)) x2 (d2 x0 (d3 x1 x0))) = (d3 x1 x0)))
  have e606 : ∀ (x0 x1 : M), (i2 (op x0 x0) x1 x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) x1 x1)) (e275 x1 x0).symm) : (i2 (op x0 x0) x1 x1) = (i2 (op x0 (op (d3 x1 x0) x1)) x1 x1)).trans ((e276 x0 x1 x1) : (i2 (op x0 (op (d3 x1 x0) x1)) x1 x1) = (d3 x1 x0)))
  have e608 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (d3 x1 x0) x1 x1) := fun x0 x1 => (((e33 (op x0 x0) x1 x1).symm : (op x0 x0) = (d1 (i2 (op x0 x0) x1 x1) x1 x1)).trans ((congrArg (fun (h : M) => (d1 h x1 x1)) (e606 x0 x1)) : (d1 (i2 (op x0 x0) x1 x1) x1 x1) = (d1 (d3 x1 x0) x1 x1)))
  obtain ⟨d6, e761⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (d1 (d3 x0 x0) x0 x0) := ⟨fun x0 => (d1 (d3 x0 x0) x0 x0), fun x0 => rfl⟩
  have e762 : ∀ (x0 : M), (op x0 x0) = (d6 x0) := fun x0 => (((e608 x0 x0) : (op x0 x0) = (d1 (d3 x0 x0) x0 x0)).trans ((e761 x0).symm : (d1 (d3 x0 x0) x0 x0) = (d6 x0)))
  have e5612 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x0) (d6 x0)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d1 x0 x1 x2) x0) h)) (e762 x0).symm) : (op (op (d1 x0 x1 x2) x0) (d6 x0)) = (op (op (d1 x0 x1 x2) x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op (op h x0) (op x0 x0))) (e31 x0 x1 x2).symm) : (op (op (d1 x0 x1 x2) x0) (op x0 x0)) = (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)))).trans ((e14 x0 x1 x2) : (op (op (op (op x0 x1) (op x0 x2)) x0) (op x0 x0)) = x2))
  have e5621 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d6 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (d6 x1))) (e51 x1 x0 x2).symm) : (op (op x0 x1) (d6 x1)) = (op (op (d1 x1 (i4 x0 x2 x1) x2) x1) (d6 x1))).trans ((e5612 x1 (i4 x0 x2 x1) x2) : (op (op (d1 x1 (i4 x0 x2 x1) x2) x1) (d6 x1)) = x2))
  intro ua ub
  exact (e5621 ua ua ua).symm.trans (e5621 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
