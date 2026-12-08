import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x2 x3) x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x2 x3) x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op (op c900 c900) c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op (op c900 c900) c910) c910)))) s2_4) : (op c910 (op (op c900 c910) (op (op (op c900 c900) c910) c910))) = (op c910 (op (op c901 c910) (op (op (op c900 c900) c910) c910))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op (op c901 c910) (op (op (op c900 c900) c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 x0) (op (op (op (i1 x2 x0) x0) x0) x0)))).trans ((s4_5 x0 x1 (i1 x2 x0) x0) : (op x0 (op (op x1 x0) (op (op (op (i1 x2 x0) x0) x0) x0))) = x1))
    have s4_15 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))).trans ((s4_11 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))) = x1))
    have s4_22 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s4_15 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s4_31 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_22 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_22 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_31 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_31 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c900) c900) = (op (op (op c910 c911) c901) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 x0) (op (op (op (i1 x2 x0) x0) x0) x0)))).trans ((s6_7 x0 x1 (i1 x2 x0) x0) : (op x0 (op (op x1 x0) (op (op (op (i1 x2 x0) x0) x0) x0))) = x1))
    have s6_22 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))).trans ((s6_16 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))) = x1))
    have s6_30 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s6_22 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s6_39 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_30 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_39 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_39 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) (i3 x3 x1 x2)) (i3 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) x0)) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x0) x0)) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op (op x1 x2) x0) x0) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op (op x1 x2) x0) x0) x1 x2) x0 (e6 x1 x2 (op (op (op x1 x2) x0) x0))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op (op c911 c900) c910) c910) = (op (op (op c911 c901) c910) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_45 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h x0) x0)))) (s8_10 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 x0) (op (op (op (i1 x2 x0) x0) x0) x0)))).trans ((s8_9 x0 x1 (i1 x2 x0) x0) : (op x0 (op (op x1 x0) (op (op (op (i1 x2 x0) x0) x0) x0))) = x1))
    have s8_62 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s8_10 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))).trans ((s8_45 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))) = x1))
    have s8_80 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s8_10 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s8_62 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s8_99 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s8_12 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s8_80 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s8_99 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s8_99 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x2 (i4 x3 x1 x2)) x1) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x2 x0) x1) x1)) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x2 x0) x1) x1)) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e10 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op (op x2 x3) x0) x0))) = x1)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 x2 : M), (i3 (op (op (op x0 x1) x2) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e7 x2 x0 x1) : (i3 (op (op (op x0 x1) x2) x2) x0 x1) = x2)
  have e17 : ∀ (x0 x1 x2 : M), (op (op (op x0 (i4 x1 x2 x0)) x2) x2) = x1 := fun x0 x1 x2 => ((e8 x2 x0 x1) : (op (op (op x0 (i4 x1 x2 x0)) x2) x2) = x1)
  have e27 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (i3 x3 x0 x1)) (i3 x3 x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 h x0 x1)) (fun (h : M) => ⟨(op (op (op x0 x1) h) h), (e16 x0 x1 h)⟩) (op (op (op x0 x1) (i3 x3 x0 x1)) (i3 x3 x0 x1)) x3 (e16 x0 x1 (i3 x3 x0 x1))
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x0) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) x0), fun x0 x1 x2 => rfl⟩
  have e29 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e28 x2 x0 x1).symm : (op (op (op x0 x1) x2) x2) = (d1 x2 x0 x1))
  have e31 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e28 (i3 x0 x1 x2) x1 x2) : (d1 (i3 x0 x1 x2) x1 x2) = (op (op (op x1 x2) (i3 x0 x1 x2)) (i3 x0 x1 x2))).trans ((e27 x1 x2 x0) : (op (op (op x1 x2) (i3 x0 x1 x2)) (i3 x0 x1 x2)) = x0))
  have e32 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x1) (i1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op h x1) x1) (i1 x0 x2) x2)) (e11 x0 x2).symm) : (i3 (op (op x0 x1) x1) (i1 x0 x2) x2) = (i3 (op (op (op (i1 x0 x2) x2) x1) x1) (i1 x0 x2) x2)).trans ((e16 (i1 x0 x2) x2 x1) : (i3 (op (op (op (i1 x0 x2) x2) x1) x1) (i1 x0 x2) x2) = x1))
  have e37 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d1 x1 (i1 x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e11 x0 x2).symm) : (op (op x0 x1) x1) = (op (op (op (i1 x0 x2) x2) x1) x1)).trans ((e29 (i1 x0 x2) x2 x1) : (op (op (op (i1 x0 x2) x2) x1) x1) = (d1 x1 (i1 x0 x2) x2)))
  have e38 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x0) = (op (op x1 x2) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x0)) (e29 x1 x2 x0).symm) : (i1 (d1 x0 x1 x2) x0) = (i1 (op (op (op x1 x2) x0) x0) x0)).trans ((e12 (op (op x1 x2) x0) x0) : (i1 (op (op (op x1 x2) x0) x0) x0) = (op (op x1 x2) x0)))
  have e44 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i4 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((e29 x1 (i4 x2 x0 x1) x0).symm : (d1 x0 x1 (i4 x2 x0 x1)) = (op (op (op x1 (i4 x2 x0 x1)) x0) x0)).trans ((e17 x1 x2 x0) : (op (op (op x1 (i4 x2 x0 x1)) x0) x0) = x2))
  have e45 : ∀ (x0 x1 x3 : M), (i4 (d1 x0 x1 x3) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 x1 h)) (fun (h : M) => ⟨(i4 h x0 x1), (e44 x0 x1 h)⟩) (i4 (d1 x0 x1 x3) x0 x1) x3 (e44 x0 x1 (d1 x0 x1 x3))
  have e46 : ∀ (x0 x1 x2 : M), (i4 (d1 x0 x1 x2) x0 x1) = x2 := fun x0 x1 x2 => ((e45 x0 x1 x2) : (i4 (d1 x0 x1 x2) x0 x1) = x2)
  have e49 : ∀ (x0 x1 x2 : M), (i4 x0 (i3 x0 x1 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i3 x0 x1 x2) x1)) (e31 x0 x1 x2).symm) : (i4 x0 (i3 x0 x1 x2) x1) = (i4 (d1 (i3 x0 x1 x2) x1 x2) (i3 x0 x1 x2) x1)).trans ((e46 (i3 x0 x1 x2) x1 x2) : (i4 (d1 (i3 x0 x1 x2) x1 x2) (i3 x0 x1 x2) x1) = x2))
  have e54 : ∀ (x0 x1 x2 : M), (i3 (op x0 x1) (i1 (i1 x0 x1) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h x1) (i1 (i1 x0 x1) x2) x2)) (e11 x0 x1).symm) : (i3 (op x0 x1) (i1 (i1 x0 x1) x2) x2) = (i3 (op (op (i1 x0 x1) x1) x1) (i1 (i1 x0 x1) x2) x2)).trans ((e32 (i1 x0 x1) x1 x2) : (i3 (op (op (i1 x0 x1) x1) x1) (i1 (i1 x0 x1) x2) x2) = x1))
  have e58 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x1) x1) x1 (i1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op (op x0 x1) x1) h (i1 x0 x2))) (e32 x0 x1 x2).symm) : (i4 (op (op x0 x1) x1) x1 (i1 x0 x2)) = (i4 (op (op x0 x1) x1) (i3 (op (op x0 x1) x1) (i1 x0 x2) x2) (i1 x0 x2))).trans ((e49 (op (op x0 x1) x1) (i1 x0 x2) x2) : (i4 (op (op x0 x1) x1) (i3 (op (op x0 x1) x1) (i1 x0 x2) x2) (i1 x0 x2)) = x2))
  have e74 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x3) x3)) (e37 x1 x0 x2).symm) : (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = (i3 (op (op x1 x0) x0) (i1 x1 x3) x3)).trans ((e32 x1 x0 x3) : (i3 (op (op x1 x0) x0) (i1 x1 x3) x3) = x0))
  have e80 : ∀ (x0 x1 x2 : M), (op (op x0 (i4 x1 x2 x0)) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((e38 x2 x0 (i4 x1 x2 x0)).symm : (op (op x0 (i4 x1 x2 x0)) x2) = (i1 (d1 x2 x0 (i4 x1 x2 x0)) x2)).trans ((congrArg (fun (h : M) => (i1 h x2)) (e44 x2 x0 x1)) : (i1 (d1 x2 x0 (i4 x1 x2 x0)) x2) = (i1 x1 x2)))
  have e109 : ∀ (x0 x1 x3 : M), (i1 x0 (i4 (op (op x0 x1) x1) x1 x3)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i4 (op (op x0 x1) x1) x1 h)) (fun (h : M) => ⟨(i1 x0 h), (e58 x0 x1 h)⟩) (i1 x0 (i4 (op (op x0 x1) x1) x1 x3)) x3 (e58 x0 x1 (i4 (op (op x0 x1) x1) x1 x3))
  have e110 : ∀ (x0 x1 x2 : M), (i1 x0 (i4 (op (op x0 x1) x1) x1 x2)) = x2 := fun x0 x1 x2 => ((e109 x0 x1 x2) : (i1 x0 (i4 (op (op x0 x1) x1) x1 x2)) = x2)
  have e125 : ∀ (x0 x1 x2 : M), (op x0 (i4 (op (op x1 x2) x2) x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i4 (op (op x1 x2) x2) x2 x0))) (e110 x1 x2 x0).symm) : (op x0 (i4 (op (op x1 x2) x2) x2 x0)) = (op (i1 x1 (i4 (op (op x1 x2) x2) x2 x0)) (i4 (op (op x1 x2) x2) x2 x0))).trans ((e11 x1 (i4 (op (op x1 x2) x2) x2 x0)) : (op (i1 x1 (i4 (op (op x1 x2) x2) x2 x0)) (i4 (op (op x1 x2) x2) x2 x0)) = x1))
  have e175 : ∀ (x0 x1 x2 : M), (i1 (i1 x0 x1) x1) = (op x2 (i4 x0 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1)) (e80 x2 x0 x1).symm) : (i1 (i1 x0 x1) x1) = (i1 (op (op x2 (i4 x0 x1 x2)) x1) x1)).trans ((e12 (op x2 (i4 x0 x1 x2)) x1) : (i1 (op (op x2 (i4 x0 x1 x2)) x1) x1) = (op x2 (i4 x0 x1 x2))))
  have e229 : ∀ (x0 x2 x3 : M), (i4 (op (op (op x0 x3) x2) x2) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i4 (op (op h x2) x2) x2 x0), (e125 x0 h x2)⟩) (i4 (op (op (op x0 x3) x2) x2) x2 x0) x3 (e125 x0 (op x0 x3) x2)
  obtain ⟨d3, e230⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i4 (op (op x0 x0) x0) x0 x1) := ⟨fun x0 x1 => (i4 (op (op x0 x0) x0) x0 x1), fun x0 x1 => rfl⟩
  have e232 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e230 x1 x0)) : (op x0 (d3 x1 x0)) = (op x0 (i4 (op (op x1 x1) x1) x1 x0))).trans ((e125 x0 x1 x1) : (op x0 (i4 (op (op x1 x1) x1) x1 x0)) = x1))
  have e233 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e230 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (i4 (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) (op x0 x1) x0)).trans ((e229 x0 (op x0 x1) x1) : (i4 (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) (op x0 x1) x0) = x1))
  have e249 : ∀ (x0 x1 : M), (i1 x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d3 x0 x1))) (e232 x1 x0).symm) : (i1 x0 (d3 x0 x1)) = (i1 (op x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e12 x1 (d3 x0 x1)) : (i1 (op x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e265 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2) (op (op x1 x2) x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (op (op x1 x2) x0))) (e29 x1 x2 x0).symm) : (d3 (d1 x0 x1 x2) (op (op x1 x2) x0)) = (d3 (op (op (op x1 x2) x0) x0) (op (op x1 x2) x0))).trans ((e233 (op (op x1 x2) x0) x0) : (d3 (op (op (op x1 x2) x0) x0) (op (op x1 x2) x0)) = x0))
  have e650 : ∀ (x1 x2 x3 x4 : M), (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i3 h (i1 x1 x3) x3)) (fun (h : M) => ⟨(d1 h (i1 x1 x2) x2), (e74 h x1 x2 x3)⟩) (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) x4 (e74 (i3 x4 (i1 x1 x3) x3) x1 x2 x3)
  obtain ⟨d5, e651⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e652 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d5 x1 x0) := fun x0 x1 => (((e37 x0 x1 x1) : (op (op x0 x1) x1) = (d1 x1 (i1 x0 x1) x1)).trans ((e651 x1 x0).symm : (d1 x1 (i1 x0 x1) x1) = (d5 x1 x0)))
  have e653 : ∀ (x0 x1 x2 : M), (i3 (d5 x0 x1) (i1 x1 x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x2) x2)) (e651 x0 x1)) : (i3 (d5 x0 x1) (i1 x1 x2) x2) = (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2)).trans ((e74 x0 x1 x0 x2) : (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2) = x0))
  have e654 : ∀ (x0 x1 x2 : M), (d5 (i3 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e651 (i3 x0 (i1 x1 x2) x2) x1) : (d5 (i3 x0 (i1 x1 x2) x2) x1) = (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2))).trans ((e650 x1 (i3 x0 (i1 x1 x2) x2) x2 x0) : (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2)) = x0))
  have e660 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 x2) x2) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i1 x1 x2) x2)) (e653 x0 x1 x2).symm) : (d1 x0 (i1 x1 x2) x2) = (d1 (i3 (d5 x0 x1) (i1 x1 x2) x2) (i1 x1 x2) x2)).trans ((e31 (d5 x0 x1) (i1 x1 x2) x2) : (d1 (i3 (d5 x0 x1) (i1 x1 x2) x2) (i1 x1 x2) x2) = (d5 x0 x1)))
  obtain ⟨d6, e669⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (i3 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i3 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e670 : ∀ (x0 x1 : M), (i3 x0 (i1 x1 x0) x0) = (d6 x0 x1) := fun x0 x1 => ((e669 x0 x1).symm : (i3 x0 (i1 x1 x0) x0) = (d6 x0 x1))
  have e671 : ∀ (x0 x1 : M), (d5 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e669 x0 x1)) : (d5 (d6 x0 x1) x1) = (d5 (i3 x0 (i1 x1 x0) x0) x1)).trans ((e654 x0 x1 x0) : (d5 (i3 x0 (i1 x1 x0) x0) x1) = x0))
  have e675 : ∀ (x0 x1 : M), (d5 x0 (i1 x1 x0)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (i1 x1 x0))) (e54 x1 x0 x0).symm) : (d5 x0 (i1 x1 x0)) = (d5 (i3 (op x1 x0) (i1 (i1 x1 x0) x0) x0) (i1 x1 x0))).trans ((e654 (op x1 x0) (i1 x1 x0) x0) : (d5 (i3 (op x1 x0) (i1 (i1 x1 x0) x0) x0) (i1 x1 x0)) = (op x1 x0)))
  have e690 : ∀ (x0 x1 : M), (d3 (d1 x0 x1 x0) (d5 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d1 x0 x1 x0) h)) (e652 x1 x0).symm) : (d3 (d1 x0 x1 x0) (d5 x0 x1)) = (d3 (d1 x0 x1 x0) (op (op x1 x0) x0))).trans ((e265 x0 x1 x0) : (d3 (d1 x0 x1 x0) (op (op x1 x0) x0)) = x0))
  have e704 : ∀ (x0 x1 : M), (d6 (op x0 x1) (i1 x0 x1)) = x1 := fun x0 x1 => (((e670 (op x0 x1) (i1 x0 x1)).symm : (d6 (op x0 x1) (i1 x0 x1)) = (i3 (op x0 x1) (i1 (i1 x0 x1) (op x0 x1)) (op x0 x1))).trans ((e54 x0 x1 (op x0 x1)) : (i3 (op x0 x1) (i1 (i1 x0 x1) (op x0 x1)) (op x0 x1)) = x1))
  have e740 : ∀ (x0 x1 x2 : M), (d6 x0 (op x1 (i4 x0 x2 x1))) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d6 h (op x1 (i4 x0 x2 x1)))) (e11 x0 x2).symm) : (d6 x0 (op x1 (i4 x0 x2 x1))) = (d6 (op (i1 x0 x2) x2) (op x1 (i4 x0 x2 x1)))).trans ((congrArg (fun (h : M) => (d6 (op (i1 x0 x2) x2) h)) (e175 x0 x2 x1).symm) : (d6 (op (i1 x0 x2) x2) (op x1 (i4 x0 x2 x1))) = (d6 (op (i1 x0 x2) x2) (i1 (i1 x0 x2) x2)))).trans ((e704 (i1 x0 x2) x2) : (d6 (op (i1 x0 x2) x2) (i1 (i1 x0 x2) x2)) = x2))
  have e781 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d3 x2 x1)) = (d5 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h (d3 x2 x1))) (e249 x2 x1).symm) : (d1 x0 x1 (d3 x2 x1)) = (d1 x0 (i1 x2 (d3 x2 x1)) (d3 x2 x1))).trans ((e660 x0 x2 (d3 x2 x1)) : (d1 x0 (i1 x2 (d3 x2 x1)) (d3 x2 x1)) = (d5 x0 x2)))
  obtain ⟨d7, e887⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op x0 (i4 x1 x0 x0)) := ⟨fun x0 x1 => (op x0 (i4 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e889 : ∀ (x0 x1 : M), (d6 x0 (d7 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 x0 h)) (e887 x1 x0)) : (d6 x0 (d7 x1 x0)) = (d6 x0 (op x1 (i4 x0 x1 x1)))).trans ((e740 x0 x1 x1) : (d6 x0 (op x1 (i4 x0 x1 x1))) = x1))
  have e896 : ∀ (x0 x1 : M), (d5 x0 (d7 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (d7 x0 x1))) (e889 x1 x0).symm) : (d5 x0 (d7 x0 x1)) = (d5 (d6 x1 (d7 x0 x1)) (d7 x0 x1))).trans ((e671 x1 (d7 x0 x1)) : (d5 (d6 x1 (d7 x0 x1)) (d7 x0 x1)) = x1))
  have e928 : ∀ (x0 x1 : M), (d3 (d1 x0 (d7 x0 x1) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d1 x0 (d7 x0 x1) x0) h)) (e896 x0 x1).symm) : (d3 (d1 x0 (d7 x0 x1) x0) x1) = (d3 (d1 x0 (d7 x0 x1) x0) (d5 x0 (d7 x0 x1)))).trans ((e690 x0 (d7 x0 x1)) : (d3 (d1 x0 (d7 x0 x1) x0) (d5 x0 (d7 x0 x1))) = x0))
  have e1031 : ∀ (x1 x2 : M), (d1 (d3 x2 x1) (d7 (d3 x2 x1) x1) (d3 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(d1 h (d7 h x1) h), (e928 h x1)⟩) (d1 (d3 x2 x1) (d7 (d3 x2 x1) x1) (d3 x2 x1)) x2 (e928 (d3 x2 x1) x1)
  obtain ⟨d8, e1032⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (d1 x0 (d7 x0 x1) x0) := ⟨fun x0 x1 => (d1 x0 (d7 x0 x1) x0), fun x0 x1 => rfl⟩
  have e1034 : ∀ (x0 x1 : M), (d3 (d8 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e1032 x0 x1)) : (d3 (d8 x0 x1) x1) = (d3 (d1 x0 (d7 x0 x1) x0) x1)).trans ((e928 x0 x1) : (d3 (d1 x0 (d7 x0 x1) x0) x1) = x0))
  have e1035 : ∀ (x0 x1 : M), (d8 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e1032 (d3 x0 x1) x1) : (d8 (d3 x0 x1) x1) = (d1 (d3 x0 x1) (d7 (d3 x0 x1) x1) (d3 x0 x1))).trans ((e1031 x1 x0) : (d1 (d3 x0 x1) (d7 (d3 x0 x1) x1) (d3 x0 x1)) = x0))
  have e1041 : ∀ (x0 x1 : M), (op x0 x1) = (d8 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e1034 x1 x0).symm) : (op x0 x1) = (op x0 (d3 (d8 x1 x0) x0))).trans ((e232 x0 (d8 x1 x0)) : (op x0 (d3 (d8 x1 x0) x0)) = (d8 x1 x0)))
  have e1042 : ∀ (x0 x1 : M), (i1 (d8 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d8 x0 x1) h)) (e1034 x0 x1).symm) : (i1 (d8 x0 x1) x0) = (i1 (d8 x0 x1) (d3 (d8 x0 x1) x1))).trans ((e249 (d8 x0 x1) x1) : (i1 (d8 x0 x1) (d3 (d8 x0 x1) x1)) = x1))
  have e1044 : ∀ (x0 x1 x2 : M), (d5 x0 (d8 x1 x2)) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((e781 x0 x2 (d8 x1 x2)).symm : (d5 x0 (d8 x1 x2)) = (d1 x0 x2 (d3 (d8 x1 x2) x2))).trans ((congrArg (fun (h : M) => (d1 x0 x2 h)) (e1034 x1 x2)) : (d1 x0 x2 (d3 (d8 x1 x2) x2)) = (d1 x0 x2 x1)))
  have e1061 : ∀ (x0 x1 : M), (d8 x0 (d8 x0 x1)) = (d5 x0 x1) := fun x0 x1 => ((((e1041 (d8 x0 x1) x0).symm : (d8 x0 (d8 x0 x1)) = (op (d8 x0 x1) x0)).trans ((e675 x0 (d8 x0 x1)).symm : (op (d8 x0 x1) x0) = (d5 x0 (i1 (d8 x0 x1) x0)))).trans ((congrArg (fun (h : M) => (d5 x0 h)) (e1042 x0 x1)) : (d5 x0 (i1 (d8 x0 x1) x0)) = (d5 x0 x1)))
  have e2625 : ∀ (x0 x1 x2 x3 : M), (d8 (d8 (d1 x0 x1 x2) (d8 x0 x3)) x0) = x3 := fun x0 x1 x2 x3 => ((((((((((e1041 x0 (d8 (d1 x0 x1 x2) (d8 x0 x3))).symm : (d8 (d8 (d1 x0 x1 x2) (d8 x0 x3)) x0) = (op x0 (d8 (d1 x0 x1 x2) (d8 x0 x3)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e1041 (d8 x0 x3) (d1 x0 x1 x2)).symm) : (op x0 (d8 (d1 x0 x1 x2) (d8 x0 x3))) = (op x0 (op (d8 x0 x3) (d1 x0 x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op (d8 x0 x3) h))) (e1044 x0 x2 x1).symm) : (op x0 (op (d8 x0 x3) (d1 x0 x1 x2))) = (op x0 (op (d8 x0 x3) (d5 x0 (d8 x2 x1)))))).trans ((congrArg (fun (h : M) => (op x0 (op (d8 x0 x3) h))) (e1061 x0 (d8 x2 x1)).symm) : (op x0 (op (d8 x0 x3) (d5 x0 (d8 x2 x1)))) = (op x0 (op (d8 x0 x3) (d8 x0 (d8 x0 (d8 x2 x1))))))).trans ((congrArg (fun (h : M) => (op x0 (op (d8 x0 x3) h))) (e1041 (d8 x0 (d8 x2 x1)) x0).symm) : (op x0 (op (d8 x0 x3) (d8 x0 (d8 x0 (d8 x2 x1))))) = (op x0 (op (d8 x0 x3) (op (d8 x0 (d8 x2 x1)) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (d8 x0 x3) (op h x0)))) (e1041 (d8 x2 x1) x0).symm) : (op x0 (op (d8 x0 x3) (op (d8 x0 (d8 x2 x1)) x0))) = (op x0 (op (d8 x0 x3) (op (op (d8 x2 x1) x0) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (d8 x0 x3) (op (op h x0) x0)))) (e1041 x1 x2).symm) : (op x0 (op (d8 x0 x3) (op (op (d8 x2 x1) x0) x0))) = (op x0 (op (d8 x0 x3) (op (op (op x1 x2) x0) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op (op (op x1 x2) x0) x0)))) (e1041 x3 x0).symm) : (op x0 (op (d8 x0 x3) (op (op (op x1 x2) x0) x0))) = (op x0 (op (op x3 x0) (op (op (op x1 x2) x0) x0))))).trans ((e10 x0 x3 x1 x2) : (op x0 (op (op x3 x0) (op (op (op x1 x2) x0) x0))) = x3))
  have e2626 : ∀ (x0 x1 x2 x4 : M), (d8 (d1 x0 x1 x2) (d8 x0 (d8 x4 x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (d8 h x0)) (fun (h : M) => ⟨(d8 (d1 x0 x1 x2) (d8 x0 h)), (e2625 x0 x1 x2 h)⟩) (d8 (d1 x0 x1 x2) (d8 x0 (d8 x4 x0))) x4 (e2625 x0 x1 x2 (d8 x4 x0))
  have e2627 : ∀ (x0 x1 x2 x3 : M), (d8 (d1 x0 x1 x2) (d8 x0 (d8 x3 x0))) = x3 := fun x0 x1 x2 x3 => ((e2626 x0 x1 x2 x3) : (d8 (d1 x0 x1 x2) (d8 x0 (d8 x3 x0))) = x3)
  have e2689 : ∀ (x0 x1 x2 : M), (d8 (d1 x0 x1 x2) (d5 x0 x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d8 (d1 x0 x1 x2) h)) (e1061 x0 x0).symm) : (d8 (d1 x0 x1 x2) (d5 x0 x0)) = (d8 (d1 x0 x1 x2) (d8 x0 (d8 x0 x0)))).trans ((e2627 x0 x1 x2 x0) : (d8 (d1 x0 x1 x2) (d8 x0 (d8 x0 x0))) = x0))
  have e2772 : ∀ (x0 x1 : M), (d8 (d5 x0 x1) (d5 x0 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d8 h (d5 x0 x0))) (e660 x0 x1 x0).symm) : (d8 (d5 x0 x1) (d5 x0 x0)) = (d8 (d1 x0 (i1 x1 x0) x0) (d5 x0 x0))).trans ((e2689 x0 (i1 x1 x0) x0) : (d8 (d1 x0 (i1 x1 x0) x0) (d5 x0 x0)) = x0))
  have e2812 : ∀ (x0 x1 : M), (d8 x0 (d5 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d8 h (d5 x1 x1))) (e896 x1 x0).symm) : (d8 x0 (d5 x1 x1)) = (d8 (d5 x1 (d7 x1 x0)) (d5 x1 x1))).trans ((e2772 x1 (d7 x1 x0)) : (d8 (d5 x1 (d7 x1 x0)) (d5 x1 x1)) = x1))
  have e2846 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e1035 x0 (d5 x1 x1)).symm : x0 = (d8 (d3 x0 (d5 x1 x1)) (d5 x1 x1))).trans ((e2812 (d3 x0 (d5 x1 x1)) x1) : (d8 (d3 x0 (d5 x1 x1)) (d5 x1 x1)) = x1))
  intro ua ub
  exact (e2846 ua ua).symm.trans (e2846 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x2 x3) x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
