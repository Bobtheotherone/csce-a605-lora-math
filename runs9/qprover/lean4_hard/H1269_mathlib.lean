import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x0 x1) (op x2 x0)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x0 x1) (op x2 x0)) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_7 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op (op x1 x0) h) x1)) x0)) (s2_3 x1 x2 x0).symm) : (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = (op (op x0 (op (op (op x1 x0) (op (op x1 (op (op (op x2 x1) (op x0 x2)) x2)) x1)) x1)) x0)).trans ((s2_3 x0 x1 (op x1 (op (op (op x2 x1) (op x0 x2)) x2))) : (op (op x0 (op (op (op x1 x0) (op (op x1 (op (op (op x2 x1) (op x0 x2)) x2)) x1)) x1)) x0) = x1))
    have s2_9 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) (op (op (op x0 x1) x2) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) x2) x0) (op h x1)) (op (op (op x0 x1) x2) x0))) (s2_7 x1 x0 x2).symm) : (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) (op (op (op x0 x1) x2) x0)) = (op (op (op (op (op x0 x1) x2) x0) (op (op (op x1 (op (op (op x0 x1) x2) x0)) x1) x1)) (op (op (op x0 x1) x2) x0))).trans ((s2_7 (op (op (op x0 x1) x2) x0) x1 x1) : (op (op (op (op (op x0 x1) x2) x0) (op (op (op x1 (op (op (op x0 x1) x2) x0)) x1) x1)) (op (op (op x0 x1) x2) x0)) = x1))
    have s2_13 : c900 = c901 := ((((((s2_9 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) c900) c910) (op c910 c900)) (op (op (op c910 c900) c900) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op h c900) c910) (op c910 c900)) (op (op (op c910 c900) c900) c910))) s2_4) : (op (op (op (op (op c910 c900) c900) c910) (op c910 c900)) (op (op (op c910 c900) c900) c910)) = (op (op (op (op (op c910 c901) c900) c910) (op c910 c900)) (op (op (op c910 c900) c900) c910)))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) c900) c910) h) (op (op (op c910 c900) c900) c910))) s2_4) : (op (op (op (op (op c910 c901) c900) c910) (op c910 c900)) (op (op (op c910 c900) c900) c910)) = (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op c910 c900) c900) c910)))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op h c900) c910))) s2_4) : (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op c910 c900) c900) c910)) = (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op c910 c901) c900) c910)))).trans ((s2_9 c910 c901 c900) : (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op c910 c901) c900) c910)) = c901))
    exact (s2_13 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op c911 c900)) = (op (op c901 c910) (op c911 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op (op x1 x0) h) x1)) x0)) (s4_5 x1 x2 x0).symm) : (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = (op (op x0 (op (op (op x1 x0) (op (op x1 (op (op (op x2 x1) (op x0 x2)) x2)) x1)) x1)) x0)).trans ((s4_5 x0 x1 (op x1 (op (op (op x2 x1) (op x0 x2)) x2))) : (op (op x0 (op (op (op x1 x0) (op (op x1 (op (op (op x2 x1) (op x0 x2)) x2)) x1)) x1)) x0) = x1))
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (s4_6 (op x2 x0) x1).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (op (op x2 x0) (i1 x1 (op x2 x0))) x2)) x0)).trans ((s4_12 x0 x2 (i1 x1 (op x2 x0))) : (op (op x0 (op (op (op x2 x0) (i1 x1 (op x2 x0))) x2)) x0) = x2))
    have s4_21 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (s4_13 x2 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x2 (op x0 x1)) x2)) x0)).trans ((s4_13 x0 (op x2 (op x0 x1)) x2) : (op (op x0 (op (op x2 (op x0 x1)) x2)) x0) = x2))
    exact (((s4_21 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s4_21 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) (op x2 (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x2 x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x2 x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x2 x0)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x1) (op x2 x0)) x1 x2) x0 (e4 x1 x2 (op (op x0 x1) (op x2 x0)))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c900) (op c911 c910)) = (op (op c910 c901) (op c911 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_25 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op (op x1 x0) h) x1)) x0)) (s6_7 x1 x2 x0).symm) : (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = (op (op x0 (op (op (op x1 x0) (op (op x1 (op (op (op x2 x1) (op x0 x2)) x2)) x1)) x1)) x0)).trans ((s6_7 x0 x1 (op x1 (op (op (op x2 x1) (op x0 x2)) x2))) : (op (op x0 (op (op (op x1 x0) (op (op x1 (op (op (op x2 x1) (op x0 x2)) x2)) x1)) x1)) x0) = x1))
    have s6_26 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (s6_8 (op x2 x0) x1).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (op (op x2 x0) (i1 x1 (op x2 x0))) x2)) x0)).trans ((s6_25 x0 x2 (i1 x1 (op x2 x0))) : (op (op x0 (op (op (op x2 x0) (i1 x1 (op x2 x0))) x2)) x0) = x2))
    have s6_44 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (s6_26 x2 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x2 (op x0 x1)) x2)) x0)).trans ((s6_26 x0 (op x2 (op x0 x1)) x2) : (op (op x0 (op (op x2 (op x0 x1)) x2)) x0) = x2))
    exact (((s6_44 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s6_44 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (i3 x3 x1 x2)) (op x2 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op x2 x1))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op x2 x1))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) (op c900 c910)) = (op (op c910 c911) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s8_14 : ∀ (x0 x1 x2 : M), (op (op x0 (i3 x1 x0 x2)) (op x2 x0)) = x1 := fun x0 x1 x2 => ((e6 x0 x2 x1) : (op (op x0 (i3 x1 x0 x2)) (op x2 x0)) = x1)
    have s8_19 : ∀ (x0 x1 x2 : M), (op (op (i1 x0 x1) (i3 x2 (i1 x0 x1) x1)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (i1 x0 x1) (i3 x2 (i1 x0 x1) x1)) h)) (s8_10 x1 x0).symm) : (op (op (i1 x0 x1) (i3 x2 (i1 x0 x1) x1)) x0) = (op (op (i1 x0 x1) (i3 x2 (i1 x0 x1) x1)) (op x1 (i1 x0 x1)))).trans ((s8_14 (i1 x0 x1) x2 x1) : (op (op (i1 x0 x1) (i3 x2 (i1 x0 x1) x1)) (op x1 (i1 x0 x1))) = x2))
    have s8_60 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op (op x1 x0) h) x1)) x0)) (s8_19 x1 x0 x2).symm) : (op (op x0 (op (op (op x1 x0) x2) x1)) x0) = (op (op x0 (op (op (op x1 x0) (op (op (i1 x1 x0) (i3 x2 (i1 x1 x0) x0)) x1)) x1)) x0)).trans ((s8_9 x0 x1 (op (i1 x1 x0) (i3 x2 (i1 x1 x0) x0))) : (op (op x0 (op (op (op x1 x0) (op (op (i1 x1 x0) (i3 x2 (i1 x1 x0) x0)) x1)) x1)) x0) = x1))
    have s8_63 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (s8_10 (op x2 x0) x1).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (op (op x2 x0) (i1 x1 (op x2 x0))) x2)) x0)).trans ((s8_60 x0 x2 (i1 x1 (op x2 x0))) : (op (op x0 (op (op (op x2 x0) (i1 x1 (op x2 x0))) x2)) x0) = x2))
    have s8_92 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (s8_19 x2 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op (i1 x2 x0) (i3 x1 (i1 x2 x0) x0)) x2)) x0)).trans ((s8_63 x0 (op (i1 x2 x0) (i3 x1 (i1 x2 x0) x0)) x2) : (op (op x0 (op (op (i1 x2 x0) (i3 x1 (i1 x2 x0) x0)) x2)) x0) = x2))
    exact (((s8_92 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s8_92 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (op (i4 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) (op x0 x1))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) (op x0 x1))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1)
  have e15 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e18 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) (op x2 x0)) x1 x2) = x0 := fun x0 x1 x2 => ((e5 x0 x1 x2) : (i2 (op (op x0 x1) (op x2 x0)) x1 x2) = x0)
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (i4 x2 x0 x1) x0)) = x2 := fun x0 x1 x2 => ((e8 x0 x1 x2) : (op (op x0 x1) (op (i4 x2 x0 x1) x0)) = x2)
  have e29 : ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x1) (op x2 (i2 x3 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op x2 h)), (e18 h x1 x2)⟩) (op (op (i2 x3 x1 x2) x1) (op x2 (i2 x3 x1 x2))) x3 (e18 (i2 x3 x1 x2) x1 x2)
  obtain ⟨d1, e30⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e31 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e30 x0 x1 x2).symm : (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2))
  have e33 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e30 (i2 x0 x1 x2) x1 x2) : (d1 (i2 x0 x1 x2) x1 x2) = (op (op (i2 x0 x1 x2) x1) (op x2 (i2 x0 x1 x2)))).trans ((e29 x1 x2 x0) : (op (op (i2 x0 x1 x2) x1) (op x2 (i2 x0 x1 x2))) = x0))
  have e34 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) (i1 x0 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op h (op x1 x2)) (i1 x0 x2) x1)) (e15 x2 x0).symm) : (i2 (op x0 (op x1 x2)) (i1 x0 x2) x1) = (i2 (op (op x2 (i1 x0 x2)) (op x1 x2)) (i1 x0 x2) x1)).trans ((e18 x2 (i1 x0 x2) x1) : (i2 (op (op x2 (i1 x0 x2)) (op x1 x2)) (i1 x0 x2) x1) = x2))
  have e51 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i4 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((e31 x0 x1 (i4 x2 x0 x1)).symm : (d1 x0 x1 (i4 x2 x0 x1)) = (op (op x0 x1) (op (i4 x2 x0 x1) x0))).trans ((e21 x0 x1 x2) : (op (op x0 x1) (op (i4 x2 x0 x1) x0)) = x2))
  have e52 : ∀ (x0 x1 x3 : M), (i4 (d1 x0 x1 x3) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 x1 h)) (fun (h : M) => ⟨(i4 h x0 x1), (e51 x0 x1 h)⟩) (i4 (d1 x0 x1 x3) x0 x1) x3 (e51 x0 x1 (d1 x0 x1 x3))
  have e53 : ∀ (x0 x1 x2 : M), (i4 (d1 x0 x1 x2) x0 x1) = x2 := fun x0 x1 x2 => ((e52 x0 x1 x2) : (i4 (d1 x0 x1 x2) x0 x1) = x2)
  have e57 : ∀ (x0 x1 x2 : M), (i4 x0 (i2 x0 x1 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i2 x0 x1 x2) x1)) (e33 x0 x1 x2).symm) : (i4 x0 (i2 x0 x1 x2) x1) = (i4 (d1 (i2 x0 x1 x2) x1 x2) (i2 x0 x1 x2) x1)).trans ((e53 (i2 x0 x1 x2) x1 x2) : (i4 (d1 (i2 x0 x1 x2) x1 x2) (i2 x0 x1 x2) x1) = x2))
  have e66 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x2 (i1 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op x0 (op x1 x2)) h (i1 x0 x2))) (e34 x0 x1 x2).symm) : (i4 (op x0 (op x1 x2)) x2 (i1 x0 x2)) = (i4 (op x0 (op x1 x2)) (i2 (op x0 (op x1 x2)) (i1 x0 x2) x1) (i1 x0 x2))).trans ((e57 (op x0 (op x1 x2)) (i1 x0 x2) x1) : (i4 (op x0 (op x1 x2)) (i2 (op x0 (op x1 x2)) (i1 x0 x2) x1) (i1 x0 x2)) = x1))
  have e76 : ∀ (x0 x2 x3 : M), (op (i4 (op x0 x3) x2 (i1 x0 x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i4 (op x0 h) x2 (i1 x0 x2))) (fun (h : M) => ⟨(op h x2), (e66 x0 h x2)⟩) (op (i4 (op x0 x3) x2 (i1 x0 x2)) x2) x3 (e66 x0 (i4 (op x0 x3) x2 (i1 x0 x2)) x2)
  have e77 : ∀ (x0 x1 x2 : M), (op (i4 (op x0 x1) x2 (i1 x0 x2)) x2) = x1 := fun x0 x1 x2 => ((e76 x0 x2 x1) : (op (i4 (op x0 x1) x2 (i1 x0 x2)) x2) = x1)
  have e88 : ∀ (x0 x1 x2 : M), (i1 x0 (i4 (op x1 x0) x2 (i1 x1 x2))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (i4 (op x1 x0) x2 (i1 x1 x2)))) (e77 x1 x0 x2).symm) : (i1 x0 (i4 (op x1 x0) x2 (i1 x1 x2))) = (i1 (op (i4 (op x1 x0) x2 (i1 x1 x2)) x2) (i4 (op x1 x0) x2 (i1 x1 x2)))).trans ((e16 (i4 (op x1 x0) x2 (i1 x1 x2)) x2) : (i1 (op (i4 (op x1 x0) x2 (i1 x1 x2)) x2) (i4 (op x1 x0) x2 (i1 x1 x2))) = x2))
  obtain ⟨d3, e156⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i4 (op x0 x1) x0 (i1 x0 x0)) := ⟨fun x0 x1 => (i4 (op x0 x1) x0 (i1 x0 x0)), fun x0 x1 => rfl⟩
  have e158 : ∀ (x0 x1 : M), (i1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e156 x1 x0)) : (i1 x0 (d3 x1 x0)) = (i1 x0 (i4 (op x1 x0) x1 (i1 x1 x1)))).trans ((e88 x0 x1 x1) : (i1 x0 (i4 (op x1 x0) x1 (i1 x1 x1))) = x1))
  have e173 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e158 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (i1 x1 (d3 x0 x1)))).trans ((e15 (d3 x0 x1) x1) : (op (d3 x0 x1) (i1 x1 (d3 x0 x1))) = x1))
  have e5071 : ∀ (x0 x1 x2 : M), (op (op x0 (op (d1 x1 x0 x2) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x1)) x0)) (e31 x1 x0 x2).symm) : (op (op x0 (op (d1 x1 x0 x2) x1)) x0) = (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0)).trans ((e14 x0 x1 x2) : (op (op x0 (op (op (op x1 x0) (op x2 x1)) x1)) x0) = x1))
  have e5081 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) x0)) (e51 x2 x0 x1).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op (d1 x2 x0 (i4 x1 x2 x0)) x2)) x0)).trans ((e5071 x0 x2 (i4 x1 x2 x0)) : (op (op x0 (op (d1 x2 x0 (i4 x1 x2 x0)) x2)) x0) = x2))
  have e5160 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e173 x2 x1).symm) : (op (op x0 x1) x0) = (op (op x0 (op (d3 x2 x1) x2)) x0)).trans ((e5081 x0 (d3 x2 x1) x2) : (op (op x0 (op (d3 x2 x1) x2)) x0) = x2))
  intro ua ub
  exact (e5160 ua ua ua).symm.trans (e5160 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x0 x1) (op x2 x0)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
