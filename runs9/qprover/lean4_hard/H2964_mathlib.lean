import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x1 x2) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x1 x2) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 c900)) (op (op c910 c900) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c910 c900) c910)))) s2_4) : (op c910 (op (op c900 (op c910 c900)) (op (op c910 c900) c910))) = (op c910 (op (op c901 (op c910 c901)) (op (op c910 c900) c910))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 (op c910 c901)) (op (op c910 c900) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s4_8 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s4_18 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (s4_5 x0 x2 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op x0 (op (op x2 (op x0 x2)) (op (op x0 x0) x0))) x0)))).trans ((s4_5 x0 x1 (op (op x2 (op x0 x2)) (op (op x0 x0) x0))) : (op x0 (op (op x1 (op x0 x1)) (op (op x0 (op (op x2 (op x0 x2)) (op (op x0 x0) x0))) x0))) = x1))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s4_6 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s4_18 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s4_38 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_25 c910 c900 c900).symm : (i1 c900 c910) = (op c910 (op c900 (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_8) : (op c910 (op c900 (op c900 c910))) = (op c910 (op c901 (op c901 c910))))).trans ((s4_25 c910 c901 c901) : (op c910 (op c901 (op c901 c910))) = (i1 c901 c910)))
    have s4_42 : c900 = c901 := (((((s4_6 c900 c910).symm : c900 = (op (i1 c900 c910) (op c910 (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (op c910 (i1 c900 c910)))) s4_38) : (op (i1 c900 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op c910 h))) s4_38) : (op (i1 c901 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c901 c910))))).trans ((s4_6 c901 c910) : (op (i1 c901 c910) (op c910 (i1 c901 c910))) = c901))
    exact (s4_42 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op (i2 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x0 x1)) x1) x0 (e4 x1 (op x0 (op x0 x1)))
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s6_12 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s6_29 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (s6_7 x0 x2 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op x0 (op (op x2 (op x0 x2)) (op (op x0 x0) x0))) x0)))).trans ((s6_7 x0 x1 (op (op x2 (op x0 x2)) (op (op x0 x0) x0))) : (op x0 (op (op x1 (op x0 x1)) (op (op x0 (op (op x2 (op x0 x2)) (op (op x0 x0) x0))) x0))) = x1))
    have s6_59 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s6_8 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s6_29 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s6_79 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_59 c910 c900 c910).symm : (i1 c900 c910) = (op c910 (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op c910 h)) s6_12) : (op c910 (op c900 (op c910 c910))) = (op c910 (op c901 (op c910 c910))))).trans ((s6_59 c910 c901 c910) : (op c910 (op c901 (op c910 c910))) = (i1 c901 c910)))
    have s6_83 : c900 = c901 := (((((s6_8 c900 c910).symm : c900 = (op (i1 c900 c910) (op c910 (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (op c910 (i1 c900 c910)))) s6_79) : (op (i1 c900 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op c910 h))) s6_79) : (op (i1 c901 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c901 c910))))).trans ((s6_8 c901 c910) : (op (i1 c901 c910) (op c910 (i1 c901 c910))) = c901))
    exact (s6_83 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have j8 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 c911)) = (op c901 (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s8_16 : (op c900 (op c910 c911)) = (op c901 (op c910 c911)) := (hyp : (op c900 (op c910 c911)) = (op c901 (op c910 c911)))
    have s8_39 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (s8_9 x0 x2 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op x0 (op (op x2 (op x0 x2)) (op (op x0 x0) x0))) x0)))).trans ((s8_9 x0 x1 (op (op x2 (op x0 x2)) (op (op x0 x0) x0))) : (op x0 (op (op x1 (op x0 x1)) (op (op x0 (op (op x2 (op x0 x2)) (op (op x0 x0) x0))) x0))) = x1))
    have s8_79 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s8_10 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s8_39 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s8_103 : (i1 c900 c911) = (i1 c901 c911) := ((((s8_79 c911 c900 c910).symm : (i1 c900 c911) = (op c911 (op c900 (op c910 c911)))).trans ((congrArg (fun (h : M) => (op c911 h)) s8_16) : (op c911 (op c900 (op c910 c911))) = (op c911 (op c901 (op c910 c911))))).trans ((s8_79 c911 c901 c910) : (op c911 (op c901 (op c910 c911))) = (i1 c901 c911)))
    have s8_108 : c900 = c901 := (((((s8_10 c900 c911).symm : c900 = (op (i1 c900 c911) (op c911 (i1 c900 c911)))).trans ((congrArg (fun (h : M) => (op h (op c911 (i1 c900 c911)))) s8_103) : (op (i1 c900 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c900 c911))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c911) (op c911 h))) s8_103) : (op (i1 c901 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c901 c911))))).trans ((s8_10 c901 c911) : (op (i1 c901 c911) (op c911 (i1 c901 c911))) = c901))
    exact (s8_108 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i4 x3 x1 x2) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op x0 (op x1 x2)) x1 x2) x0 (e8 x1 x2 (op x0 (op x1 x2)))
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x0 x2) x0))) = x1)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e12 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op (i2 x0 x1) x1)) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x0 x1)) x1) = x0)
  have e15 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 x1)) = x0)
  have e17 : ∀ (x0 x1 x2 : M), (op (i4 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e8 x1 x2 x0) : (op (i4 x0 x1 x2) (op x1 x2)) = x0)
  have e18 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (i4 (op x0 (op x1 x2)) x1 x2) = x0)
  have e28 : ∀ (x0 x1 x2 : M), (op (i4 x0 (i3 x1 x2) (op x2 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i4 x0 (i3 x1 x2) (op x2 x2)) h)) (e15 x1 x2).symm) : (op (i4 x0 (i3 x1 x2) (op x2 x2)) x1) = (op (i4 x0 (i3 x1 x2) (op x2 x2)) (op (i3 x1 x2) (op x2 x2)))).trans ((e17 x0 (i3 x1 x2) (op x2 x2)) : (op (i4 x0 (i3 x1 x2) (op x2 x2)) (op (i3 x1 x2) (op x2 x2))) = x0))
  have e37 : ∀ (x0 x1 : M), (i4 x0 x1 (i1 x0 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h x1 (i1 x0 x1))) (e11 x0 x1).symm) : (i4 x0 x1 (i1 x0 x1)) = (i4 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1))).trans ((e18 (i1 x0 x1) x1 (i1 x0 x1)) : (i4 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1)) = (i1 x0 x1)))
  have e42 : ∀ (x0 x1 : M), (i4 x0 (i2 x0 x1) x1) = (i2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h (i2 x0 x1) x1)) (e13 x0 x1).symm) : (i4 x0 (i2 x0 x1) x1) = (i4 (op (i2 x0 x1) (op (i2 x0 x1) x1)) (i2 x0 x1) x1)).trans ((e18 (i2 x0 x1) (i2 x0 x1) x1) : (i4 (op (i2 x0 x1) (op (i2 x0 x1) x1)) (i2 x0 x1) x1) = (i2 x0 x1)))
  obtain ⟨d1, e45⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i4 x0 (i3 x1 x0) (op x0 x0)) := ⟨fun x0 x1 => (i4 x0 (i3 x1 x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e47 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e45 x0 x1)) : (op (d1 x0 x1) x1) = (op (i4 x0 (i3 x1 x0) (op x0 x0)) x1)).trans ((e28 x0 x1 x0) : (op (i4 x0 (i3 x1 x0) (op x0 x0)) x1) = x0))
  have e57 : ∀ (x0 x1 : M), (i2 (op (d1 x0 x1) x0) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op (d1 x0 x1) h) x1)) (e47 x0 x1).symm) : (i2 (op (d1 x0 x1) x0) x1) = (i2 (op (d1 x0 x1) (op (d1 x0 x1) x1)) x1)).trans ((e14 (d1 x0 x1) x1) : (i2 (op (d1 x0 x1) (op (d1 x0 x1) x1)) x1) = (d1 x0 x1)))
  have e92 : ∀ (x0 : M), (i2 x0 x0) = (d1 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h x0)) (e47 x0 x0).symm) : (i2 x0 x0) = (i2 (op (d1 x0 x0) x0) x0)).trans ((e57 x0 x0) : (i2 (op (d1 x0 x0) x0) x0) = (d1 x0 x0)))
  have e156 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x0 x2) x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x2) x0)))) (e11 x1 x0).symm) : (op x0 (op x1 (op (op x0 x2) x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op (op x0 x2) x0)))).trans ((e10 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op (op x0 x2) x0))) = (i1 x1 x0)))
  have e196 : ∀ (x0 x1 : M), (i2 (i1 x0 x0) (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (op (op x0 x1) x0))) (e156 x0 x0 x1).symm) : (i2 (i1 x0 x0) (op (op x0 x1) x0)) = (i2 (op x0 (op x0 (op (op x0 x1) x0))) (op (op x0 x1) x0))).trans ((e14 x0 (op (op x0 x1) x0)) : (i2 (op x0 (op x0 (op (op x0 x1) x0))) (op (op x0 x1) x0)) = x0))
  have e228 : ∀ (x0 x1 : M), (i2 (i1 x0 x0) (op (i1 x1 x0) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (i1 x0 x0) (op h x0))) (e156 x0 x1 x0).symm) : (i2 (i1 x0 x0) (op (i1 x1 x0) x0)) = (i2 (i1 x0 x0) (op (op x0 (op x1 (op (op x0 x0) x0))) x0))).trans ((e196 x0 (op x1 (op (op x0 x0) x0))) : (i2 (i1 x0 x0) (op (op x0 (op x1 (op (op x0 x0) x0))) x0)) = x0))
  have e229 : ∀ (x0 x1 : M), (i2 (i1 x0 x0) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (i1 x0 x0) (op h x0))) (e12 x1 x0).symm) : (i2 (i1 x0 x0) (op x1 x0)) = (i2 (i1 x0 x0) (op (i1 (op x1 (op x0 x1)) x0) x0))).trans ((e228 x0 (op x1 (op x0 x1))) : (i2 (i1 x0 x0) (op (i1 (op x1 (op x0 x1)) x0) x0)) = x0))
  have e244 : ∀ (x0 x1 : M), (i2 (i1 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (i1 x0 x0) h)) (e47 x1 x0).symm) : (i2 (i1 x0 x0) x1) = (i2 (i1 x0 x0) (op (d1 x1 x0) x0))).trans ((e229 x0 (d1 x1 x0)) : (i2 (i1 x0 x0) (op (d1 x1 x0) x0)) = x0))
  have e248 : ∀ (x1 x2 : M), (i1 (i2 x2 x1) (i2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i2 h x1)) (fun (h : M) => ⟨(i1 h h), (e244 h x1)⟩) (i1 (i2 x2 x1) (i2 x2 x1)) x2 (e244 (i2 x2 x1) x1)
  have e249 : ∀ (x0 x1 : M), (i1 (i2 x0 x1) (i2 x0 x1)) = x0 := fun x0 x1 => ((e248 x1 x0) : (i1 (i2 x0 x1) (i2 x0 x1)) = x0)
  have e250 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (i1 x0 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op h x1))) (e244 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op (i2 (i1 x0 x0) x1) x1))).trans ((congrArg (fun (h : M) => (op h (op (i2 (i1 x0 x0) x1) x1))) (e244 x0 x1).symm) : (op x0 (op (i2 (i1 x0 x0) x1) x1)) = (op (i2 (i1 x0 x0) x1) (op (i2 (i1 x0 x0) x1) x1)))).trans ((e13 (i1 x0 x0) x1) : (op (i2 (i1 x0 x0) x1) (op (i2 (i1 x0 x0) x1) x1)) = (i1 x0 x0)))
  have e251 : ∀ (x0 x1 : M), (i4 (i1 x0 x0) x0 x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i4 (i1 x0 x0) h x1)) (e244 x0 x1).symm) : (i4 (i1 x0 x0) x0 x1) = (i4 (i1 x0 x0) (i2 (i1 x0 x0) x1) x1)).trans ((e42 (i1 x0 x0) x1) : (i4 (i1 x0 x0) (i2 (i1 x0 x0) x1) x1) = (i2 (i1 x0 x0) x1))).trans ((e244 x0 x1) : (i2 (i1 x0 x0) x1) = x0))
  have e257 : ∀ (x0 : M), (i1 (d1 x0 x0) (d1 x0 x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (i1 (d1 x0 x0) h)) (e92 x0).symm) : (i1 (d1 x0 x0) (d1 x0 x0)) = (i1 (d1 x0 x0) (i2 x0 x0))).trans ((congrArg (fun (h : M) => (i1 h (i2 x0 x0))) (e92 x0).symm) : (i1 (d1 x0 x0) (i2 x0 x0)) = (i1 (i2 x0 x0) (i2 x0 x0)))).trans ((e249 x0 x0) : (i1 (i2 x0 x0) (i2 x0 x0)) = x0))
  have e298 : ∀ (x0 : M), (i1 (i1 x0 x0) x0) = x0 := fun x0 => (((e37 (i1 x0 x0) x0).symm : (i1 (i1 x0 x0) x0) = (i4 (i1 x0 x0) x0 (i1 (i1 x0 x0) x0))).trans ((e251 x0 (i1 (i1 x0 x0) x0)) : (i4 (i1 x0 x0) x0 (i1 (i1 x0 x0) x0)) = x0))
  have e320 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = (i1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e156 x0 x1 x0).symm) : (op x0 (i1 x1 x0)) = (op x0 (op x0 (op x1 (op (op x0 x0) x0))))).trans ((e250 x0 (op x1 (op (op x0 x0) x0))) : (op x0 (op x0 (op x1 (op (op x0 x0) x0)))) = (i1 x0 x0)))
  have e327 : ∀ (x0 : M), (op x0 x0) = (d1 x0 x0) := fun x0 => (((((congrArg (fun (h : M) => (op x0 h)) (e47 x0 x0).symm) : (op x0 x0) = (op x0 (op (d1 x0 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 (op (d1 x0 x0) h))) (e257 x0).symm) : (op x0 (op (d1 x0 x0) x0)) = (op x0 (op (d1 x0 x0) (i1 (d1 x0 x0) (d1 x0 x0)))))).trans ((congrArg (fun (h : M) => (op h (op (d1 x0 x0) (i1 (d1 x0 x0) (d1 x0 x0))))) (e257 x0).symm) : (op x0 (op (d1 x0 x0) (i1 (d1 x0 x0) (d1 x0 x0)))) = (op (i1 (d1 x0 x0) (d1 x0 x0)) (op (d1 x0 x0) (i1 (d1 x0 x0) (d1 x0 x0)))))).trans ((e11 (d1 x0 x0) (d1 x0 x0)) : (op (i1 (d1 x0 x0) (d1 x0 x0)) (op (d1 x0 x0) (i1 (d1 x0 x0) (d1 x0 x0)))) = (d1 x0 x0)))
  have e371 : ∀ (x0 x1 : M), (op x0 x1) = (i1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e12 x1 x0).symm) : (op x0 x1) = (op x0 (i1 (op x1 (op x0 x1)) x0))).trans ((e320 x0 (op x1 (op x0 x1))) : (op x0 (i1 (op x1 (op x0 x1)) x0)) = (i1 x0 x0)))
  have e384 : ∀ (x0 : M), (i1 x0 x0) = (d1 x0 x0) := fun x0 => ((((e320 x0 (i1 x0 x0)).symm : (i1 x0 x0) = (op x0 (i1 (i1 x0 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e298 x0)) : (op x0 (i1 (i1 x0 x0) x0)) = (op x0 x0))).trans ((e327 x0) : (op x0 x0) = (d1 x0 x0)))
  have e421 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x0 x0) := fun x0 x1 => (((e371 x0 x1) : (op x0 x1) = (i1 x0 x0)).trans ((e384 x0) : (i1 x0 x0) = (d1 x0 x0)))
  have e439 : ∀ (x0 x1 : M), (d1 x0 x0) = (i1 x1 x0) := fun x0 x1 => (((e421 x0 (op x1 (op (op x0 x0) x0))).symm : (d1 x0 x0) = (op x0 (op x1 (op (op x0 x0) x0)))).trans ((e156 x0 x1 x0) : (op x0 (op x1 (op (op x0 x0) x0))) = (i1 x1 x0)))
  have e526 : ∀ (x0 x1 : M), (d1 x0 x0) = x1 := fun x0 x1 => (((e439 x0 (op x1 (op x0 x1))) : (d1 x0 x0) = (i1 (op x1 (op x0 x1)) x0)).trans ((e12 x1 x0) : (i1 (op x1 (op x0 x1)) x0) = x1))
  intro ua ub
  exact (e526 ua ua).symm.trans (e526 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x1 x2) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
