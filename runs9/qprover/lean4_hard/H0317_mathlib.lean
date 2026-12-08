import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op x2 x3) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op x2 x3) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op c900 c900) (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c900) (op c910 c910))))) s2_4) : (op c910 (op (op c900 c910) (op (op c900 c900) (op c910 c910)))) = (op c910 (op (op c901 c910) (op (op c900 c900) (op c910 c910)))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op (op c901 c910) (op (op c900 c900) (op c910 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0))))).trans ((s4_5 x0 x1 (i1 x2 x0) x0) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0)))) = x1))
    have s4_15 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s4_11 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s4_22 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_15 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_15 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_22 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_22 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) (op c900 c900)) = (op (op c910 c911) (op c901 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_16 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0))))).trans ((s6_7 x0 x1 (i1 x2 x0) x0) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0)))) = x1))
    have s6_21 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s6_16 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s6_28 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s6_21 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s6_28 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_28 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (op (i3 x3 x1 x2) (i3 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) (op x0 x0))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) (op x0 x0))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x1 x2) (op x0 x0)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x1 x2) (op x0 x0)) x1 x2) x0 (e6 x1 x2 (op (op x1 x2) (op x0 x0)))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c900) (op c910 c910)) = (op (op c911 c901) (op c910 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_24 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h (op x0 x0))))) (s8_10 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0))))).trans ((s8_9 x0 x1 (i1 x2 x0) x0) : (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) (op x0 x0)))) = x1))
    have s8_30 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s8_10 x2 (op x0 x0)).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0))))).trans ((s8_24 x0 x1 (i1 x2 (op x0 x0))) : (op x0 (op (op x1 x0) (op (i1 x2 (op x0 x0)) (op x0 x0)))) = x1))
    have s8_38 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s8_12 (op x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))).trans ((s8_30 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))) = x2))
    exact (((s8_38 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s8_38 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (i4 x3 x1 x2)) (op x1 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x0) (op x1 x1))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x0) (op x1 x1))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e10 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op x2 x3) (op x0 x0)))) = x1)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x2 x2)) x0 x1) = x2 := fun x0 x1 x2 => ((e7 x2 x0 x1) : (i3 (op (op x0 x1) (op x2 x2)) x0 x1) = x2)
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 (i4 x1 x2 x0)) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e8 x2 x0 x1) : (op (op x0 (i4 x1 x2 x0)) (op x2 x2)) = x1)
  have e27 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (op (i3 x3 x0 x1) (i3 x3 x0 x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 h x0 x1)) (fun (h : M) => ⟨(op (op x0 x1) (op h h)), (e16 x0 x1 h)⟩) (op (op x0 x1) (op (i3 x3 x0 x1) (i3 x3 x0 x1))) x3 (e16 x0 x1 (i3 x3 x0 x1))
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 x2) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op x1 x2) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e29 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e28 x2 x0 x1).symm : (op (op x0 x1) (op x2 x2)) = (d1 x2 x0 x1))
  have e31 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e28 (i3 x0 x1 x2) x1 x2) : (d1 (i3 x0 x1 x2) x1 x2) = (op (op x1 x2) (op (i3 x0 x1 x2) (i3 x0 x1 x2)))).trans ((e27 x1 x2 x0) : (op (op x1 x2) (op (i3 x0 x1 x2) (i3 x0 x1 x2))) = x0))
  have e34 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x1)) (i1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h (op x1 x1)) (i1 x0 x2) x2)) (e11 x0 x2).symm) : (i3 (op x0 (op x1 x1)) (i1 x0 x2) x2) = (i3 (op (op (i1 x0 x2) x2) (op x1 x1)) (i1 x0 x2) x2)).trans ((e16 (i1 x0 x2) x2 x1) : (i3 (op (op (i1 x0 x2) x2) (op x1 x1)) (i1 x0 x2) x2) = x1))
  have e38 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (d1 x1 (i1 x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e11 x0 x2).symm) : (op x0 (op x1 x1)) = (op (op (i1 x0 x2) x2) (op x1 x1))).trans ((e29 (i1 x0 x2) x2 x1) : (op (op (i1 x0 x2) x2) (op x1 x1)) = (d1 x1 (i1 x0 x2) x2)))
  have e39 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) (op x0 x0)) = (op x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x0 x0))) (e29 x1 x2 x0).symm) : (i1 (d1 x0 x1 x2) (op x0 x0)) = (i1 (op (op x1 x2) (op x0 x0)) (op x0 x0))).trans ((e12 (op x1 x2) (op x0 x0)) : (i1 (op (op x1 x2) (op x0 x0)) (op x0 x0)) = (op x1 x2)))
  have e44 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i4 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((e29 x1 (i4 x2 x0 x1) x0).symm : (d1 x0 x1 (i4 x2 x0 x1)) = (op (op x1 (i4 x2 x0 x1)) (op x0 x0))).trans ((e17 x1 x2 x0) : (op (op x1 (i4 x2 x0 x1)) (op x0 x0)) = x2))
  have e45 : ∀ (x0 x1 x3 : M), (i4 (d1 x0 x1 x3) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 x1 h)) (fun (h : M) => ⟨(i4 h x0 x1), (e44 x0 x1 h)⟩) (i4 (d1 x0 x1 x3) x0 x1) x3 (e44 x0 x1 (d1 x0 x1 x3))
  have e46 : ∀ (x0 x1 x2 : M), (i4 (d1 x0 x1 x2) x0 x1) = x2 := fun x0 x1 x2 => ((e45 x0 x1 x2) : (i4 (d1 x0 x1 x2) x0 x1) = x2)
  have e49 : ∀ (x0 x1 x2 : M), (i4 x0 (i3 x0 x1 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i3 x0 x1 x2) x1)) (e31 x0 x1 x2).symm) : (i4 x0 (i3 x0 x1 x2) x1) = (i4 (d1 (i3 x0 x1 x2) x1 x2) (i3 x0 x1 x2) x1)).trans ((e46 (i3 x0 x1 x2) x1 x2) : (i4 (d1 (i3 x0 x1 x2) x1 x2) (i3 x0 x1 x2) x1) = x2))
  have e57 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h (i1 (op x1 x2) x3) x3)) (e29 x1 x2 x0).symm) : (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x3) x3) = (i3 (op (op x1 x2) (op x0 x0)) (i1 (op x1 x2) x3) x3)).trans ((e34 (op x1 x2) x0 x3) : (i3 (op (op x1 x2) (op x0 x0)) (i1 (op x1 x2) x3) x3) = x0))
  have e59 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x1)) x1 (i1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op x0 (op x1 x1)) h (i1 x0 x2))) (e34 x0 x1 x2).symm) : (i4 (op x0 (op x1 x1)) x1 (i1 x0 x2)) = (i4 (op x0 (op x1 x1)) (i3 (op x0 (op x1 x1)) (i1 x0 x2) x2) (i1 x0 x2))).trans ((e49 (op x0 (op x1 x1)) (i1 x0 x2) x2) : (i4 (op x0 (op x1 x1)) (i3 (op x0 (op x1 x1)) (i1 x0 x2) x2) (i1 x0 x2)) = x2))
  have e75 : ∀ (x0 x1 x2 x3 : M), (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x3) x3)) (e38 x1 x0 x2).symm) : (i3 (d1 x0 (i1 x1 x2) x2) (i1 x1 x3) x3) = (i3 (op x1 (op x0 x0)) (i1 x1 x3) x3)).trans ((e34 x1 x0 x3) : (i3 (op x1 (op x0 x0)) (i1 x1 x3) x3) = x0))
  have e82 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 x1)) = (op x2 (i4 x0 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op x1 x1))) (e44 x1 x2 x0).symm) : (i1 x0 (op x1 x1)) = (i1 (d1 x1 x2 (i4 x0 x1 x2)) (op x1 x1))).trans ((e39 x1 x2 (i4 x0 x1 x2)) : (i1 (d1 x1 x2 (i4 x0 x1 x2)) (op x1 x1)) = (op x2 (i4 x0 x1 x2))))
  have e137 : ∀ (x0 x1 x3 : M), (i1 x0 (i4 (op x0 (op x1 x1)) x1 x3)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i4 (op x0 (op x1 x1)) x1 h)) (fun (h : M) => ⟨(i1 x0 h), (e59 x0 x1 h)⟩) (i1 x0 (i4 (op x0 (op x1 x1)) x1 x3)) x3 (e59 x0 x1 (i4 (op x0 (op x1 x1)) x1 x3))
  have e138 : ∀ (x0 x1 x2 : M), (i1 x0 (i4 (op x0 (op x1 x1)) x1 x2)) = x2 := fun x0 x1 x2 => ((e137 x0 x1 x2) : (i1 x0 (i4 (op x0 (op x1 x1)) x1 x2)) = x2)
  have e154 : ∀ (x0 x1 x2 : M), (op x0 (i4 (op x1 (op x2 x2)) x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i4 (op x1 (op x2 x2)) x2 x0))) (e138 x1 x2 x0).symm) : (op x0 (i4 (op x1 (op x2 x2)) x2 x0)) = (op (i1 x1 (i4 (op x1 (op x2 x2)) x2 x0)) (i4 (op x1 (op x2 x2)) x2 x0))).trans ((e11 x1 (i4 (op x1 (op x2 x2)) x2 x0)) : (op (i1 x1 (i4 (op x1 (op x2 x2)) x2 x0)) (i4 (op x1 (op x2 x2)) x2 x0)) = x1))
  have e274 : ∀ (x0 x2 x3 : M), (i4 (op (op x0 x3) (op x2 x2)) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i4 (op h (op x2 x2)) x2 x0), (e154 x0 h x2)⟩) (i4 (op (op x0 x3) (op x2 x2)) x2 x0) x3 (e154 x0 (op x0 x3) x2)
  obtain ⟨d4, e275⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i4 (op x0 (op x0 x0)) x0 x1) := ⟨fun x0 x1 => (i4 (op x0 (op x0 x0)) x0 x1), fun x0 x1 => rfl⟩
  have e278 : ∀ (x0 x1 : M), (d4 (op x0 x1) x0) = x1 := fun x0 x1 => (((e275 (op x0 x1) x0) : (d4 (op x0 x1) x0) = (i4 (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x1) x0)).trans ((e274 x0 (op x0 x1) x1) : (i4 (op (op x0 x1) (op (op x0 x1) (op x0 x1))) (op x0 x1) x0) = x1))
  have e778 : ∀ (x1 x2 x3 x4 : M), (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (i3 h (i1 x1 x3) x3)) (fun (h : M) => ⟨(d1 h (i1 x1 x2) x2), (e75 h x1 x2 x3)⟩) (d1 (i3 x4 (i1 x1 x3) x3) (i1 x1 x2) x2) x4 (e75 (i3 x4 (i1 x1 x3) x3) x1 x2 x3)
  obtain ⟨d5, e779⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e780 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d5 x1 x0) := fun x0 x1 => (((e38 x0 x1 x1) : (op x0 (op x1 x1)) = (d1 x1 (i1 x0 x1) x1)).trans ((e779 x1 x0).symm : (d1 x1 (i1 x0 x1) x1) = (d5 x1 x0)))
  have e781 : ∀ (x0 x1 x2 : M), (i3 (d5 x0 x1) (i1 x1 x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (i1 x1 x2) x2)) (e779 x0 x1)) : (i3 (d5 x0 x1) (i1 x1 x2) x2) = (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2)).trans ((e75 x0 x1 x0 x2) : (i3 (d1 x0 (i1 x1 x0) x0) (i1 x1 x2) x2) = x0))
  have e782 : ∀ (x0 x1 x2 : M), (d5 (i3 x0 (i1 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => (((e779 (i3 x0 (i1 x1 x2) x2) x1) : (d5 (i3 x0 (i1 x1 x2) x2) x1) = (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2))).trans ((e778 x1 (i3 x0 (i1 x1 x2) x2) x2 x0) : (d1 (i3 x0 (i1 x1 x2) x2) (i1 x1 (i3 x0 (i1 x1 x2) x2)) (i3 x0 (i1 x1 x2) x2)) = x0))
  have e795 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 x2) x2) = (d5 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i1 x1 x2) x2)) (e781 x0 x1 x2).symm) : (d1 x0 (i1 x1 x2) x2) = (d1 (i3 (d5 x0 x1) (i1 x1 x2) x2) (i1 x1 x2) x2)).trans ((e31 (d5 x0 x1) (i1 x1 x2) x2) : (d1 (i3 (d5 x0 x1) (i1 x1 x2) x2) (i1 x1 x2) x2) = (d5 x0 x1)))
  have e808 : ∀ (x1 x2 x3 : M), (i3 (d5 x3 x1) (i1 x1 x2) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d5 h x1)) (fun (h : M) => ⟨(i3 h (i1 x1 x2) x2), (e782 h x1 x2)⟩) (i3 (d5 x3 x1) (i1 x1 x2) x2) x3 (e782 (d5 x3 x1) x1 x2)
  obtain ⟨d6, e809⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (i3 x0 (i1 x1 x0) x0) := ⟨fun x0 x1 => (i3 x0 (i1 x1 x0) x0), fun x0 x1 => rfl⟩
  have e811 : ∀ (x0 x1 : M), (d5 (d6 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1)) (e809 x0 x1)) : (d5 (d6 x0 x1) x1) = (d5 (i3 x0 (i1 x1 x0) x0) x1)).trans ((e782 x0 x1 x0) : (d5 (i3 x0 (i1 x1 x0) x0) x1) = x0))
  have e812 : ∀ (x0 x1 : M), (d6 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((e809 (d5 x0 x1) x1) : (d6 (d5 x0 x1) x1) = (i3 (d5 x0 x1) (i1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e808 x1 (d5 x0 x1) x0) : (i3 (d5 x0 x1) (i1 x1 (d5 x0 x1)) (d5 x0 x1)) = x0))
  have e824 : ∀ (x0 x1 x2 : M), (d5 x0 (op x1 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h (op x1 x2))) (e57 x0 x1 x2 x0).symm) : (d5 x0 (op x1 x2)) = (d5 (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x0) x0) (op x1 x2))).trans ((e782 (d1 x0 x1 x2) (op x1 x2) x0) : (d5 (i3 (d1 x0 x1 x2) (i1 (op x1 x2) x0) x0) (op x1 x2)) = (d1 x0 x1 x2)))
  have e828 : ∀ (x0 x1 : M), (d5 x0 (i1 x1 (op x0 x0))) = x1 := fun x0 x1 => (((e780 (i1 x1 (op x0 x0)) x0).symm : (d5 x0 (i1 x1 (op x0 x0))) = (op (i1 x1 (op x0 x0)) (op x0 x0))).trans ((e11 x1 (op x0 x0)) : (op (i1 x1 (op x0 x0)) (op x0 x0)) = x1))
  have e833 : ∀ (x0 x1 : M), (op x0 x0) = (d4 (d5 x0 x1) x1) := fun x0 x1 => (((e278 x1 (op x0 x0)).symm : (op x0 x0) = (d4 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e780 x1 x0)) : (d4 (op x1 (op x0 x0)) x1) = (d4 (d5 x0 x1) x1)))
  have e880 : ∀ (x0 x1 : M), (d6 x0 (i1 x0 (op x1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (i1 x0 (op x1 x1)))) (e828 x1 x0).symm) : (d6 x0 (i1 x0 (op x1 x1))) = (d6 (d5 x1 (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1)))).trans ((e812 x1 (i1 x0 (op x1 x1))) : (d6 (d5 x1 (i1 x0 (op x1 x1))) (i1 x0 (op x1 x1))) = x1))
  have e917 : ∀ (x0 x1 x2 : M), (op x0 (d4 (d5 x1 x2) x2)) = (d5 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e833 x1 x2).symm) : (op x0 (d4 (d5 x1 x2) x2)) = (op x0 (op x1 x1))).trans ((e780 x0 x1) : (op x0 (op x1 x1)) = (d5 x1 x0)))
  have e924 : ∀ (x0 x1 x2 : M), (d6 x0 (op x1 (i4 x0 x2 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 x0 h)) (e82 x0 x2 x1).symm) : (d6 x0 (op x1 (i4 x0 x2 x1))) = (d6 x0 (i1 x0 (op x2 x2)))).trans ((e880 x0 x2) : (d6 x0 (i1 x0 (op x2 x2))) = x2))
  have e937 : ∀ (x0 x1 x2 : M), (d6 x0 (i1 x0 (d4 (d5 x1 x2) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 x0 (i1 x0 h))) (e833 x1 x2).symm) : (d6 x0 (i1 x0 (d4 (d5 x1 x2) x2))) = (d6 x0 (i1 x0 (op x1 x1)))).trans ((e880 x0 x1) : (d6 x0 (i1 x0 (op x1 x1))) = x1))
  obtain ⟨d7, e1097⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (op x0 (i4 x1 x0 x0)) := ⟨fun x0 x1 => (op x0 (i4 x1 x0 x0)), fun x0 x1 => rfl⟩
  have e1099 : ∀ (x0 x1 : M), (d6 x0 (d7 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 x0 h)) (e1097 x1 x0)) : (d6 x0 (d7 x1 x0)) = (d6 x0 (op x1 (i4 x0 x1 x1)))).trans ((e924 x0 x1 x1) : (d6 x0 (op x1 (i4 x0 x1 x1))) = x1))
  have e1106 : ∀ (x0 x1 : M), (d5 x0 (d7 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (d7 x0 x1))) (e1099 x1 x0).symm) : (d5 x0 (d7 x0 x1)) = (d5 (d6 x1 (d7 x0 x1)) (d7 x0 x1))).trans ((e811 x1 (d7 x0 x1)) : (d5 (d6 x1 (d7 x0 x1)) (d7 x0 x1)) = x1))
  have e1281 : ∀ (x0 x2 x3 : M), (d4 (d5 (d6 x0 (i1 x0 x3)) x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d6 x0 (i1 x0 h))) (fun (h : M) => ⟨(d4 (d5 h x2) x2), (e937 x0 h x2)⟩) (d4 (d5 (d6 x0 (i1 x0 x3)) x2) x2) x3 (e937 x0 (d6 x0 (i1 x0 x3)) x2)
  obtain ⟨d8, e1282⟩ : ∃ d8 : M → M, ∀ (x0 : M), (d8 x0) = (d4 (d5 x0 x0) x0) := ⟨fun x0 => (d4 (d5 x0 x0) x0), fun x0 => rfl⟩
  have e1283 : ∀ (x0 : M), (op x0 x0) = (d8 x0) := fun x0 => (((e833 x0 x0) : (op x0 x0) = (d4 (d5 x0 x0) x0)).trans ((e1282 x0).symm : (d4 (d5 x0 x0) x0) = (d8 x0)))
  have e1284 : ∀ (x0 x1 : M), (d6 x0 (i1 x0 (d8 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 x0 (i1 x0 h))) (e1282 x1)) : (d6 x0 (i1 x0 (d8 x1))) = (d6 x0 (i1 x0 (d4 (d5 x1 x1) x1)))).trans ((e937 x0 x1 x1) : (d6 x0 (i1 x0 (d4 (d5 x1 x1) x1))) = x1))
  have e1285 : ∀ (x0 x1 : M), (d8 (d6 x0 (i1 x0 x1))) = x1 := fun x0 x1 => (((e1282 (d6 x0 (i1 x0 x1))) : (d8 (d6 x0 (i1 x0 x1))) = (d4 (d5 (d6 x0 (i1 x0 x1)) (d6 x0 (i1 x0 x1))) (d6 x0 (i1 x0 x1)))).trans ((e1281 x0 (d6 x0 (i1 x0 x1)) x1) : (d4 (d5 (d6 x0 (i1 x0 x1)) (d6 x0 (i1 x0 x1))) (d6 x0 (i1 x0 x1))) = x1))
  have e1294 : ∀ (x0 : M), (i1 (d8 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e1283 x0).symm) : (i1 (d8 x0) x0) = (i1 (op x0 x0) x0)).trans ((e12 x0 x0) : (i1 (op x0 x0) x0) = x0))
  have e1295 : ∀ (x0 : M), (d4 (d8 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h x0)) (e1283 x0).symm) : (d4 (d8 x0) x0) = (d4 (op x0 x0) x0)).trans ((e278 x0 x0) : (d4 (op x0 x0) x0) = x0))
  have e1304 : ∀ (x0 x1 : M), (d6 (op x0 (d8 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 (op x0 (d8 x1)) h)) (e12 x0 (d8 x1)).symm) : (d6 (op x0 (d8 x1)) x0) = (d6 (op x0 (d8 x1)) (i1 (op x0 (d8 x1)) (d8 x1)))).trans ((e1284 (op x0 (d8 x1)) x1) : (d6 (op x0 (d8 x1)) (i1 (op x0 (d8 x1)) (d8 x1))) = x1))
  have e1313 : ∀ (x0 x2 : M), (d6 x0 (i1 x0 (d8 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d8 h)) (fun (h : M) => ⟨(d6 x0 (i1 x0 h)), (e1285 x0 h)⟩) (d6 x0 (i1 x0 (d8 x2))) x2 (e1285 x0 (d8 x2))
  obtain ⟨d9, e1314⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (d6 x0 (i1 x0 x0)) := ⟨fun x0 => (d6 x0 (i1 x0 x0)), fun x0 => rfl⟩
  have e1317 : ∀ (x0 : M), (d9 (d8 x0)) = x0 := fun x0 => (((e1314 (d8 x0)) : (d9 (d8 x0)) = (d6 (d8 x0) (i1 (d8 x0) (d8 x0)))).trans ((e1313 (d8 x0) x0) : (d6 (d8 x0) (i1 (d8 x0) (d8 x0))) = x0))
  have e1343 : ∀ (x0 : M), (d8 (d6 (d8 x0) x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d8 (d6 (d8 x0) h))) (e1294 x0).symm) : (d8 (d6 (d8 x0) x0)) = (d8 (d6 (d8 x0) (i1 (d8 x0) x0)))).trans ((e1285 (d8 x0) x0) : (d8 (d6 (d8 x0) (i1 (d8 x0) x0))) = x0))
  have e1375 : ∀ (x0 : M), (d6 (d8 x0) x0) = (d9 x0) := fun x0 => (((e1317 (d6 (d8 x0) x0)).symm : (d6 (d8 x0) x0) = (d9 (d8 (d6 (d8 x0) x0)))).trans ((congrArg (fun (h : M) => (d9 h)) (e1343 x0)) : (d9 (d8 (d6 (d8 x0) x0))) = (d9 x0)))
  have e1384 : ∀ (x0 : M), (d5 (d9 x0) x0) = (d8 x0) := fun x0 => (((congrArg (fun (h : M) => (d5 h x0)) (e1375 x0).symm) : (d5 (d9 x0) x0) = (d5 (d6 (d8 x0) x0) x0)).trans ((e811 (d8 x0) x0) : (d5 (d6 (d8 x0) x0) x0) = (d8 x0)))
  have e1391 : ∀ (x0 x1 : M), (d1 (d9 (op x0 x1)) x0 x1) = (d8 (op x0 x1)) := fun x0 x1 => (((e824 (d9 (op x0 x1)) x0 x1).symm : (d1 (d9 (op x0 x1)) x0 x1) = (d5 (d9 (op x0 x1)) (op x0 x1))).trans ((e1384 (op x0 x1)) : (d5 (d9 (op x0 x1)) (op x0 x1)) = (d8 (op x0 x1))))
  have e1392 : ∀ (x0 x1 : M), (d5 (d9 x0) x1) = (op x1 x0) := fun x0 x1 => ((((e917 x1 (d9 x0) x0).symm : (d5 (d9 x0) x1) = (op x1 (d4 (d5 (d9 x0) x0) x0))).trans ((congrArg (fun (h : M) => (op x1 (d4 h x0))) (e1384 x0)) : (op x1 (d4 (d5 (d9 x0) x0) x0)) = (op x1 (d4 (d8 x0) x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e1295 x0)) : (op x1 (d4 (d8 x0) x0)) = (op x1 x0)))
  have e1402 : ∀ (x0 x1 : M), (op x0 (d8 x1)) = (d5 x1 x0) := fun x0 x1 => (((e811 (op x0 (d8 x1)) x0).symm : (op x0 (d8 x1)) = (d5 (d6 (op x0 (d8 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d5 h x0)) (e1304 x0 x1)) : (d5 (d6 (op x0 (d8 x1)) x0) x0) = (d5 x1 x0)))
  have e1456 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d1 (d9 x2) x0 x1) := fun x0 x1 x2 => (((e1392 x2 (op x0 x1)).symm : (op (op x0 x1) x2) = (d5 (d9 x2) (op x0 x1))).trans ((e824 (d9 x2) x0 x1) : (d5 (d9 x2) (op x0 x1)) = (d1 (d9 x2) x0 x1)))
  have e3258 : ∀ (x0 x1 x2 x3 : M), (op x0 (d1 (d9 (d1 x0 x1 x2)) x3 x0)) = x3 := fun x0 x1 x2 x3 => ((((((congrArg (fun (h : M) => (op x0 h)) (e1456 x3 x0 (d1 x0 x1 x2)).symm) : (op x0 (d1 (d9 (d1 x0 x1 x2)) x3 x0)) = (op x0 (op (op x3 x0) (d1 x0 x1 x2)))).trans ((congrArg (fun (h : M) => (op x0 (op (op x3 x0) (d1 h x1 x2)))) (e1317 x0).symm) : (op x0 (op (op x3 x0) (d1 x0 x1 x2))) = (op x0 (op (op x3 x0) (d1 (d9 (d8 x0)) x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x3 x0) h))) (e1456 x1 x2 (d8 x0)).symm) : (op x0 (op (op x3 x0) (d1 (d9 (d8 x0)) x1 x2))) = (op x0 (op (op x3 x0) (op (op x1 x2) (d8 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x3 x0) (op (op x1 x2) h)))) (e1283 x0).symm) : (op x0 (op (op x3 x0) (op (op x1 x2) (d8 x0)))) = (op x0 (op (op x3 x0) (op (op x1 x2) (op x0 x0)))))).trans ((e10 x0 x3 x1 x2) : (op x0 (op (op x3 x0) (op (op x1 x2) (op x0 x0)))) = x3))
  have e3264 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d9 (d5 x0 x1)) x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d1 (d9 h) x2 x0))) (e795 x0 x1 x0).symm) : (op x0 (d1 (d9 (d5 x0 x1)) x2 x0)) = (op x0 (d1 (d9 (d1 x0 (i1 x1 x0) x0)) x2 x0))).trans ((e3258 x0 (i1 x1 x0) x0 x2) : (op x0 (d1 (d9 (d1 x0 (i1 x1 x0) x0)) x2 x0)) = x2))
  have e3336 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d9 x1) x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d1 (d9 h) x2 x0))) (e1106 x0 x1).symm) : (op x0 (d1 (d9 x1) x2 x0)) = (op x0 (d1 (d9 (d5 x0 (d7 x0 x1))) x2 x0))).trans ((e3264 x0 (d7 x0 x1) x2) : (op x0 (d1 (d9 (d5 x0 (d7 x0 x1))) x2 x0)) = x2))
  have e3385 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d1 h x2 x0))) (e1317 x1).symm) : (op x0 (d1 x1 x2 x0)) = (op x0 (d1 (d9 (d8 x1)) x2 x0))).trans ((e3336 x0 (d8 x1) x2) : (op x0 (d1 (d9 (d8 x1)) x2 x0)) = x2))
  have e3394 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = x0 := fun x0 x1 => ((((e1402 x1 (op x0 x1)).symm : (d5 (op x0 x1) x1) = (op x1 (d8 (op x0 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e1391 x0 x1).symm) : (op x1 (d8 (op x0 x1))) = (op x1 (d1 (d9 (op x0 x1)) x0 x1)))).trans ((e3336 x1 (op x0 x1) x0) : (op x1 (d1 (d9 (op x0 x1)) x0 x1)) = x0))
  have e3454 : ∀ (x0 x1 : M), (op x0 x1) = (d6 x0 x1) := fun x0 x1 => (((e812 (op x0 x1) x1).symm : (op x0 x1) = (d6 (d5 (op x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d6 h x1)) (e3394 x0 x1)) : (d6 (d5 (op x0 x1) x1) x1) = (d6 x0 x1)))
  have e3817 : ∀ (x0 x1 x2 : M), (d6 x0 (d1 x1 x2 x0)) = x2 := fun x0 x1 x2 => (((e3454 x0 (d1 x1 x2 x0)).symm : (d6 x0 (d1 x1 x2 x0)) = (op x0 (d1 x1 x2 x0))).trans ((e3385 x0 x1 x2) : (op x0 (d1 x1 x2 x0)) = x2))
  have e3820 : ∀ (x0 x1 x2 : M), (d6 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d6 x0 h)) (e31 x1 x2 x0).symm) : (d6 x0 x1) = (d6 x0 (d1 (i3 x1 x2 x0) x2 x0))).trans ((e3817 x0 (i3 x1 x2 x0) x2) : (d6 x0 (d1 (i3 x1 x2 x0) x2 x0)) = x2))
  intro ua ub
  exact (e3820 ua ua ua).symm.trans (e3820 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op x2 x3) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
