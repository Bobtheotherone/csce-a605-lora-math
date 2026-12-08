import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op (op x2 x3) x1)) (op x0 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op (op x2 x3) x1)) (op x0 x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op (op c910 (op (op c900 c900) c910)) (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 (op (op c900 c900) c910)) h))) s2_4) : (op c910 (op (op c910 (op (op c900 c900) c910)) (op c900 c910))) = (op c910 (op (op c910 (op (op c900 c900) c910)) (op c901 c910))))).trans ((s2_3 c910 c900 c900 c901) : (op c910 (op (op c910 (op (op c900 c900) c910)) (op c901 c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op h x0)) (op x2 x0)))) (s4_6 x1 x0).symm) : (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = (op x0 (op (op x0 (op (op (i1 x1 x0) x0) x0)) (op x2 x0)))).trans ((s4_5 x0 (i1 x1 x0) x0 x2) : (op x0 (op (op x0 (op (op (i1 x1 x0) x0) x0)) (op x2 x0))) = x2))
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 h) (op x2 x0)))) (s4_6 x1 x0).symm) : (op x0 (op (op x0 x1) (op x2 x0))) = (op x0 (op (op x0 (op (i1 x1 x0) x0)) (op x2 x0)))).trans ((s4_10 x0 (i1 x1 x0) x2) : (op x0 (op (op x0 (op (i1 x1 x0) x0)) (op x2 x0))) = x2))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s4_14 x0 x0 x1).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op x0 (op (op x0 x0) (op x1 x0))) (op x2 x0)))).trans ((s4_14 x0 (op (op x0 x0) (op x1 x0)) x2) : (op x0 (op (op x0 (op (op x0 x0) (op x1 x0))) (op x2 x0))) = x2))
    have s4_27 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_6 x1 (op x2 x0)).symm) : (op x0 x1) = (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))).trans ((s4_25 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))) = x2))
    exact (((s4_27 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_27 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op c910 c911) c900)) = (op c901 (op (op c910 c911) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_15 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op h x0)) (op x2 x0)))) (s6_8 x1 x0).symm) : (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = (op x0 (op (op x0 (op (op (i1 x1 x0) x0) x0)) (op x2 x0)))).trans ((s6_7 x0 (i1 x1 x0) x0 x2) : (op x0 (op (op x0 (op (op (i1 x1 x0) x0) x0)) (op x2 x0))) = x2))
    have s6_21 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 h) (op x2 x0)))) (s6_8 x1 x0).symm) : (op x0 (op (op x0 x1) (op x2 x0))) = (op x0 (op (op x0 (op (i1 x1 x0) x0)) (op x2 x0)))).trans ((s6_15 x0 (i1 x1 x0) x2) : (op x0 (op (op x0 (op (i1 x1 x0) x0)) (op x2 x0))) = x2))
    have s6_32 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s6_10 x0 x1).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op x0 (i2 x1 x0)) (op x2 x0)))).trans ((s6_21 x0 (i2 x1 x0) x2) : (op x0 (op (op x0 (i2 x1 x0)) (op x2 x0))) = x2))
    have s6_36 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_8 x1 (op x2 x0)).symm) : (op x0 x1) = (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))).trans ((s6_32 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))) = x2))
    exact (((s6_36 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_36 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i3 x3 x1 x2) (op (op x1 x2) (i3 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 x2) x0))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 x2) x0))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op (op x1 x2) x0)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op x0 (op (op x1 x2) x0)) x1 x2) x0 (e6 x1 x2 (op x0 (op (op x1 x2) x0)))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op c910 (op (op c900 c911) c910)) = (op c910 (op (op c901 c911) c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_30 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op h x0)) (op x2 x0)))) (s8_10 x1 x0).symm) : (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = (op x0 (op (op x0 (op (op (i1 x1 x0) x0) x0)) (op x2 x0)))).trans ((s8_9 x0 (i1 x1 x0) x0 x2) : (op x0 (op (op x0 (op (op (i1 x1 x0) x0) x0)) (op x2 x0))) = x2))
    have s8_42 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 h) (op x2 x0)))) (s8_10 x1 x0).symm) : (op x0 (op (op x0 x1) (op x2 x0))) = (op x0 (op (op x0 (op (i1 x1 x0) x0)) (op x2 x0)))).trans ((s8_30 x0 (i1 x1 x0) x2) : (op x0 (op (op x0 (op (i1 x1 x0) x0)) (op x2 x0))) = x2))
    have s8_59 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s8_12 x0 x1).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op x0 (i2 x1 x0)) (op x2 x0)))).trans ((s8_42 x0 (i2 x1 x0) x2) : (op x0 (op (op x0 (i2 x1 x0)) (op x2 x0))) = x2))
    have s8_69 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s8_10 x1 (op x2 x0)).symm) : (op x0 x1) = (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))).trans ((s8_59 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))) = x2))
    exact (((s8_69 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s8_69 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op x1 (op (op (i4 x3 x1 x2) x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op (op x0 x2) x1))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op (op x0 x2) x1))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e10 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op (op x1 x2) x0)) x1 x2) = x0 := fun x0 x1 x2 => ((e7 x0 x1 x2) : (i3 (op x0 (op (op x1 x2) x0)) x1 x2) = x0)
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op (op (i4 x1 x0 x2) x2) x0)) = x1 := fun x0 x1 x2 => ((e8 x0 x2 x1) : (op x0 (op (op (i4 x1 x0 x2) x2) x0)) = x1)
  have e27 : ∀ (x1 x2 x3 : M), (op (i3 x3 x1 x2) (op (op x1 x2) (i3 x3 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i3 h x1 x2)) (fun (h : M) => ⟨(op h (op (op x1 x2) h)), (e16 h x1 x2)⟩) (op (i3 x3 x1 x2) (op (op x1 x2) (i3 x3 x1 x2))) x3 (e16 (i3 x3 x1 x2) x1 x2)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e29 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e28 x0 x1 x2).symm : (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2))
  have e31 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e28 (i3 x0 x1 x2) x1 x2) : (d1 (i3 x0 x1 x2) x1 x2) = (op (i3 x0 x1 x2) (op (op x1 x2) (i3 x0 x1 x2)))).trans ((e27 x1 x2 x0) : (op (i3 x0 x1 x2) (op (op x1 x2) (i3 x0 x1 x2))) = x0))
  have e32 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x0)) (i1 x1 x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op x0 (op h x0)) (i1 x1 x2) x2)) (e11 x1 x2).symm) : (i3 (op x0 (op x1 x0)) (i1 x1 x2) x2) = (i3 (op x0 (op (op (i1 x1 x2) x2) x0)) (i1 x1 x2) x2)).trans ((e16 x0 (i1 x1 x2) x2) : (i3 (op x0 (op (op (i1 x1 x2) x2) x0)) (i1 x1 x2) x2) = x0))
  have e37 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = (d1 x0 (i1 x1 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e11 x1 x2).symm) : (op x0 (op x1 x0)) = (op x0 (op (op (i1 x1 x2) x2) x0))).trans ((e29 x0 (i1 x1 x2) x2) : (op x0 (op (op (i1 x1 x2) x2) x0)) = (d1 x0 (i1 x1 x2) x2)))
  have e38 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op (op x1 x2) x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (op x1 x2) x0))) (e29 x0 x1 x2).symm) : (i1 (d1 x0 x1 x2) (op (op x1 x2) x0)) = (i1 (op x0 (op (op x1 x2) x0)) (op (op x1 x2) x0))).trans ((e12 x0 (op (op x1 x2) x0)) : (i1 (op x0 (op (op x1 x2) x0)) (op (op x1 x2) x0)) = x0))
  have e44 : ∀ (x0 x1 x2 : M), (d1 x0 (i4 x1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((e29 x0 (i4 x1 x0 x2) x2).symm : (d1 x0 (i4 x1 x0 x2) x2) = (op x0 (op (op (i4 x1 x0 x2) x2) x0))).trans ((e17 x0 x1 x2) : (op x0 (op (op (i4 x1 x0 x2) x2) x0)) = x1))
  have e54 : ∀ (x0 x1 x2 : M), (i3 (op x0 x1) (i1 (i1 x1 x0) x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op x0 h) (i1 (i1 x1 x0) x2) x2)) (e11 x1 x0).symm) : (i3 (op x0 x1) (i1 (i1 x1 x0) x2) x2) = (i3 (op x0 (op (i1 x1 x0) x0)) (i1 (i1 x1 x0) x2) x2)).trans ((e32 x0 (i1 x1 x0) x2) : (i3 (op x0 (op (i1 x1 x0) x0)) (i1 (i1 x1 x0) x2) x2) = x0))
  have e56 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h (i1 (op x1 x2) x3) x3)) (e29 x0 x1 x2).symm) : (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x3) x3) = (i3 (op x0 (op (op x1 x2) x0)) (i1 (op x1 x2) x3) x3)).trans ((e32 x0 (op x1 x2) x3) : (i3 (op x0 (op (op x1 x2) x0)) (i1 (op x1 x2) x3) x3) = x0))
  have e74 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x3) x3)) (e37 x0 x1 x2).symm) : (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = (i3 (op x0 (op x1 x0)) (i1 x1 x3) x3)).trans ((e32 x0 x1 x3) : (i3 (op x0 (op x1 x0)) (i1 x1 x3) x3) = x0))
  have e84 : ∀ (x0 x1 x2 : M), (i1 x0 (op (op (i4 x0 x1 x2) x2) x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (op (i4 x0 x1 x2) x2) x1))) (e44 x1 x0 x2).symm) : (i1 x0 (op (op (i4 x0 x1 x2) x2) x1)) = (i1 (d1 x1 (i4 x0 x1 x2) x2) (op (op (i4 x0 x1 x2) x2) x1))).trans ((e38 x1 (i4 x0 x1 x2) x2) : (i1 (d1 x1 (i4 x0 x1 x2) x2) (op (op (i4 x0 x1 x2) x2) x1)) = x1))
  have e133 : ∀ (x0 x2 x3 : M), (op (op (i4 x0 (i1 x0 x3) x2) x2) (i1 x0 x3)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (op (i4 x0 h x2) x2) h), (e84 x0 h x2)⟩) (op (op (i4 x0 (i1 x0 x3) x2) x2) (i1 x0 x3)) x3 (e84 x0 (i1 x0 x3) x2)
  obtain ⟨d2, e134⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (i4 x1 x0 x0) x0) x0) := ⟨fun x0 x1 => (op (op (i4 x1 x0 x0) x0) x0), fun x0 x1 => rfl⟩
  have e136 : ∀ (x0 x1 : M), (i1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e134 x1 x0)) : (i1 x0 (d2 x1 x0)) = (i1 x0 (op (op (i4 x0 x1 x1) x1) x1))).trans ((e84 x0 x1 x1) : (i1 x0 (op (op (i4 x0 x1 x1) x1) x1)) = x1))
  have e137 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e134 (i1 x0 x1) x0) : (d2 (i1 x0 x1) x0) = (op (op (i4 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) (i1 x0 x1))).trans ((e133 x0 (i1 x0 x1) x1) : (op (op (i4 x0 (i1 x0 x1) (i1 x0 x1)) (i1 x0 x1)) (i1 x0 x1)) = x1))
  have e148 : ∀ (x0 x1 : M), (op x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x0 x1))) (e136 x1 x0).symm) : (op x0 (d2 x0 x1)) = (op (i1 x1 (d2 x0 x1)) (d2 x0 x1))).trans ((e11 x1 (d2 x0 x1)) : (op (i1 x1 (d2 x0 x1)) (d2 x0 x1)) = x1))
  have e163 : ∀ (x0 x1 x2 : M), (op (op (i4 x0 x1 x2) x2) x1) = (d2 x1 x0) := fun x0 x1 x2 => (((e137 x0 (op (op (i4 x0 x1 x2) x2) x1)).symm : (op (op (i4 x0 x1 x2) x2) x1) = (d2 (i1 x0 (op (op (i4 x0 x1 x2) x2) x1)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e84 x0 x1 x2)) : (d2 (i1 x0 (op (op (i4 x0 x1 x2) x2) x1)) x0) = (d2 x1 x0)))
  have e284 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) x0) = (op (i4 x1 x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x0)) (e163 x1 x0 x2).symm) : (i1 (d2 x0 x1) x0) = (i1 (op (op (i4 x1 x0 x2) x2) x0) x0)).trans ((e12 (op (i4 x1 x0 x2) x2) x0) : (i1 (op (op (i4 x1 x0 x2) x2) x0) x0) = (op (i4 x1 x0 x2) x2)))
  have e502 : ∀ (x1 x2 x3 x4 : M), (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i3 h (i1 x1 x3) x3)) (fun (h : M) => ⟨(d1 h (i1 x1 x2) x2), (e74 h x1 x2 x3)⟩) (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) x4 (e74 (i3 x4 (i1 x1 x3) x3) x1 x2 x3)
  obtain ⟨d4, e503⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e504 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d4 x0 x1) := fun x0 x1 => (((e37 x0 x1 x0) : (op x0 (op x1 x0)) = (d1 x0 (i1 x1 x0) x0)).trans ((e503 x0 x1).symm : (d1 x0 (i1 x1 x0) x0) = (d4 x0 x1)))
  have e505 : ∀ (x0 x1 x2 : M), (i3 (d4 x0 x1) (i1 x1 x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x2) x2)) (e503 x0 x1)) : (i3 (d4 x0 x1) (i1 x1 x2) x2) = (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2)).trans ((e74 x0 x1 x0 x2) : (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2) = x0))
  have e506 : ∀ (x0 x1 x2 : M), (d4 (i3 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e503 (i3 x0 (i1 x1 x2) x2) x1) : (d4 (i3 x0 (i1 x1 x2) x2) x1) = (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2))).trans ((e502 x1 (i3 x0 (i1 x1 x2) x2) x2 x0) : (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2)) = x0))
  have e514 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 x2) x2) = (d4 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i1 x1 x2) x2)) (e505 x0 x1 x2).symm) : (d1 x0 (i1 x1 x2) x2) = (d1 (i3 (d4 x0 x1) (i1 x1 x2) x2) (i1 x1 x2) x2)).trans ((e31 (d4 x0 x1) (i1 x1 x2) x2) : (d1 (i3 (d4 x0 x1) (i1 x1 x2) x2) (i1 x1 x2) x2) = (d4 x0 x1)))
  obtain ⟨d5, e525⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (i3 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i3 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e526 : ∀ (x0 x1 : M), (i3 x0 (i1 x1 x0) x0) = (d5 x0 x1) := fun x0 x1 => ((e525 x0 x1).symm : (i3 x0 (i1 x1 x0) x0) = (d5 x0 x1))
  have e527 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e525 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (i3 x0 (i1 x1 x0) x0) x1)).trans ((e506 x0 x1 x0) : (d4 (i3 x0 (i1 x1 x0) x0) x1) = x0))
  have e538 : ∀ (x0 x1 x2 : M), (d4 x0 (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (op x1 x2))) (e56 x0 x1 x2 x0).symm) : (d4 x0 (op x1 x2)) = (d4 (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x0) x0) (op x1 x2))).trans ((e506 (d1 x0 x1 x2) (op x1 x2) x0) : (d4 (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x0) x0) (op x1 x2)) = (d1 x0 x1 x2)))
  have e562 : ∀ (x0 x1 : M), (d5 (op x0 x1) (i1 x1 x0)) = x0 := fun x0 x1 => (((e526 (op x0 x1) (i1 x1 x0)).symm : (d5 (op x0 x1) (i1 x1 x0)) = (i3 (op x0 x1) (i1 (i1 x1 x0) (op x0 x1)) (op x0 x1))).trans ((e54 x0 x1 (op x0 x1)) : (i3 (op x0 x1) (i1 (i1 x1 x0) (op x0 x1)) (op x0 x1)) = x0))
  have e605 : ∀ (x0 x1 x2 : M), (d5 x0 (op (i4 x0 x1 x2) x2)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d5 h (op (i4 x0 x1 x2) x2))) (e148 x1 x0).symm) : (d5 x0 (op (i4 x0 x1 x2) x2)) = (d5 (op x1 (d2 x1 x0)) (op (i4 x0 x1 x2) x2))).trans ((congrArg (fun (h : M) => (d5 (op x1 (d2 x1 x0)) h)) (e284 x1 x0 x2).symm) : (d5 (op x1 (d2 x1 x0)) (op (i4 x0 x1 x2) x2)) = (d5 (op x1 (d2 x1 x0)) (i1 (d2 x1 x0) x1)))).trans ((e562 x1 (d2 x1 x0)) : (d5 (op x1 (d2 x1 x0)) (i1 (d2 x1 x0) x1)) = x1))
  obtain ⟨d6, e698⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (i4 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i4 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e700 : ∀ (x0 x1 : M), (d5 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 x0 h)) (e698 x1 x0)) : (d5 x0 (d6 x1 x0)) = (d5 x0 (op (i4 x0 x1 x1) x1))).trans ((e605 x0 x1 x1) : (d5 x0 (op (i4 x0 x1 x1) x1)) = x1))
  have e707 : ∀ (x0 x1 : M), (d4 x0 (d6 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d6 x0 x1))) (e700 x1 x0).symm) : (d4 x0 (d6 x0 x1)) = (d4 (d5 x1 (d6 x0 x1)) (d6 x0 x1))).trans ((e527 x1 (d6 x0 x1)) : (d4 (d5 x1 (d6 x0 x1)) (d6 x0 x1)) = x1))
  have e5248 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d1 x0 x1 x2) (op x3 x0))) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op x0 (op h (op x3 x0)))) (e538 x0 x1 x2).symm) : (op x0 (op (d1 x0 x1 x2) (op x3 x0))) = (op x0 (op (d4 x0 (op x1 x2)) (op x3 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x3 x0)))) (e504 x0 (op x1 x2)).symm) : (op x0 (op (d4 x0 (op x1 x2)) (op x3 x0))) = (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))))).trans ((e10 x0 x1 x2 x3) : (op x0 (op (op x0 (op (op x1 x2) x0)) (op x3 x0))) = x3))
  have e5251 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op (d1 x0 x1 x2) x4)) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op x0 (op (d1 x0 x1 x2) h))) (fun (h : M) => ⟨(op h x0), (e5248 x0 x1 x2 h)⟩) (op (op x0 (op (d1 x0 x1 x2) x4)) x0) x4 (e5248 x0 x1 x2 (op x0 (op (d1 x0 x1 x2) x4)))
  have e5252 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (d1 x0 x1 x2) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e5251 x0 x1 x2 x3) : (op (op x0 (op (d1 x0 x1 x2) x3)) x0) = x3)
  have e5431 : ∀ (x0 x1 x2 : M), (op (d4 x0 (d1 x0 x1 x2)) x0) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x0)) (e504 x0 (d1 x0 x1 x2)).symm) : (op (d4 x0 (d1 x0 x1 x2)) x0) = (op (op x0 (op (d1 x0 x1 x2) x0)) x0)).trans ((e5252 x0 x1 x2 x0) : (op (op x0 (op (d1 x0 x1 x2) x0)) x0) = x0))
  have e5504 : ∀ (x0 x1 : M), (op (d4 x0 (d4 x0 x1)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 h) x0)) (e514 x0 x1 x0).symm) : (op (d4 x0 (d4 x0 x1)) x0) = (op (d4 x0 (d1 x0 (i1 x1 x0) x0)) x0)).trans ((e5431 x0 (i1 x1 x0) x0) : (op (d4 x0 (d1 x0 (i1 x1 x0) x0)) x0) = x0))
  have e5561 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 h) x0)) (e707 x0 x1).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 (d4 x0 (d6 x0 x1))) x0)).trans ((e5504 x0 (d6 x0 x1)) : (op (d4 x0 (d4 x0 (d6 x0 x1))) x0) = x0))
  have e5618 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e707 x1 x0).symm) : (op x0 x1) = (op (d4 x1 (d6 x1 x0)) x1)).trans ((e5561 x1 (d6 x1 x0)) : (op (d4 x1 (d6 x1 x0)) x1) = x1))
  have e5666 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e5618 (i1 x1 x0) x0).symm : x0 = (op (i1 x1 x0) x0)).trans ((e11 x1 x0) : (op (i1 x1 x0) x0) = x1))
  intro ua ub
  exact (e5666 ua ua).symm.trans (e5666 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op (op x2 x3) x1)) (op x0 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
