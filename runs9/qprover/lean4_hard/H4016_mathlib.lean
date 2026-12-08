import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x3) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x3) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c900 c900) c910))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op h (op (op c900 c900) c910))))) s2_4) : (op (op c910 c910) (op c910 (op (op c900 c910) (op (op c900 c900) c910)))) = (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c900) c910)))))).trans ((s2_3 c910 c901 c900 c900) : (op (op c910 c910) (op c910 (op (op c901 c910) (op (op c900 c900) c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) (op h x0))))) (s4_6 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))))).trans ((s4_5 x0 x1 (i1 x2 x0) x0) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))) = x1))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) h)))) (s4_6 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s4_11 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s4_22 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (s4_15 x0 x1 x0).symm) : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 (op (op x0 x0) (op x0 (op (op x1 x0) x0)))))).trans ((s4_15 x0 x0 (op x0 (op (op x1 x0) x0))) : (op (op x0 x0) (op x0 (op (op x0 x0) (op x0 (op (op x1 x0) x0))))) = x0))
    have s4_28 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((s4_22 x0 (op (op x1 x0) x0)).symm : x0 = (op (op x0 x0) (op x0 (op (op x1 x0) x0)))).trans ((s4_15 x0 x1 x0) : (op (op x0 x0) (op x0 (op (op x1 x0) x0))) = x1))
    exact (((s4_28 c900 c900).symm : c900 = c900).trans ((s4_28 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c912 c900 c901 : M), (op (op c910 c900) (op (op c911 c912) c900)) = (op (op c910 c901) (op (op c911 c912) c901)) → c900 = c901 := by
    intro c910 c911 c912 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_16 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) (op h x0))))) (s6_8 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))))).trans ((s6_7 x0 x1 (i1 x2 x0) x0) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))) = x1))
    have s6_22 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) h)))) (s6_8 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s6_16 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s6_29 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (s6_10 (op x2 x0) x1).symm) : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))))).trans ((s6_22 x0 x2 (i2 x1 (op x2 x0))) : (op (op x0 x0) (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))) = x2))
    exact (((s6_29 c900 c900 c900).symm : c900 = (op (op c900 c900) (op c900 c900))).trans ((s6_29 c900 c900 c901) : (op (op c900 c900) (op c900 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M → M, ∀ (x1 x2 x3 x4 : M), (op (op x1 (i3 x4 x1 x2 x3)) (op (op x2 x3) (i3 x4 x1 x2 x3))) = x4 :=
    ⟨fun x4 x1 x2 x3 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x2 x3) x0))) (fun a b h => j6 x1 x2 x3 a b h) x4), fun x1 x2 x3 x4 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x2 x3) x0))) (fun a b h => j6 x1 x2 x3 a b h) x4)⟩
  have e7 : ∀ (x0 x1 x2 x3 : M), (i3 (op (op x1 x0) (op (op x2 x3) x0)) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => j6 x1 x2 x3 (i3 (op (op x1 x0) (op (op x2 x3) x0)) x1 x2 x3) x0 (e6 x1 x2 x3 (op (op x1 x0) (op (op x2 x3) x0)))
  have j8 : ∀ (c910 c911 c912 c900 c901 : M), (op (op c910 c911) (op (op c900 c912) c911)) = (op (op c910 c911) (op (op c901 c912) c911)) → c900 = c901 := by
    intro c910 c911 c912 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_58 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) (op h x0))))) (s8_10 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0))))).trans ((s8_9 x0 x1 (i1 x2 x0) x0) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op (i1 x2 x0) x0) x0)))) = x1))
    have s8_90 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 x0) h)))) (s8_10 x2 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 x0) x2))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s8_58 x0 x1 (i1 x2 x0)) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s8_123 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (s8_12 (op x2 x0) x1).symm) : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))))).trans ((s8_90 x0 x2 (i2 x1 (op x2 x0))) : (op (op x0 x0) (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))) = x2))
    exact (((s8_123 c900 c900 c900).symm : c900 = (op (op c900 c900) (op c900 c900))).trans ((s8_123 c900 c900 c901) : (op (op c900 c900) (op c900 c900)) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M → M, ∀ (x1 x2 x3 x4 : M), (op (op x1 x2) (op (op (i4 x4 x1 x2 x3) x3) x2)) = x4 :=
    ⟨fun x4 x1 x2 x3 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) (op (op x0 x3) x2))) (fun a b h => j8 x1 x2 x3 a b h) x4), fun x1 x2 x3 x4 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) (op (op x0 x3) x2))) (fun a b h => j8 x1 x2 x3 a b h) x4)⟩
  have e10 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 x2 x3 : M), (i3 (op (op x0 x1) (op (op x2 x3) x1)) x0 x2 x3) = x1 := fun x0 x1 x2 x3 => ((e7 x1 x0 x2 x3) : (i3 (op (op x0 x1) (op (op x2 x3) x1)) x0 x2 x3) = x1)
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op (i4 x2 x0 x1 x3) x3) x1)) = x2 := fun x0 x1 x2 x3 => ((e8 x0 x1 x3 x2) : (op (op x0 x1) (op (op (i4 x2 x0 x1 x3) x3) x1)) = x2)
  have e27 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (i3 x4 x0 x2 x3)) (op (op x2 x3) (i3 x4 x0 x2 x3))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (i3 h x0 x2 x3)) (fun (h : M) => ⟨(op (op x0 h) (op (op x2 x3) h)), (e16 x0 h x2 x3)⟩) (op (op x0 (i3 x4 x0 x2 x3)) (op (op x2 x3) (i3 x4 x0 x2 x3))) x4 (e16 x0 (i3 x4 x0 x2 x3) x2 x3)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op (op x1 x0) (op (op x2 x3) x0)) := ⟨fun x0 x1 x2 x3 => (op (op x1 x0) (op (op x2 x3) x0)), fun x0 x1 x2 x3 => rfl⟩
  have e29 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x2 x3) x1)) = (d1 x1 x0 x2 x3) := fun x0 x1 x2 x3 => ((e28 x1 x0 x2 x3).symm : (op (op x0 x1) (op (op x2 x3) x1)) = (d1 x1 x0 x2 x3))
  have e31 : ∀ (x0 x1 x2 x3 : M), (d1 (i3 x0 x1 x2 x3) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => (((e28 (i3 x0 x1 x2 x3) x1 x2 x3) : (d1 (i3 x0 x1 x2 x3) x1 x2 x3) = (op (op x1 (i3 x0 x1 x2 x3)) (op (op x2 x3) (i3 x0 x1 x2 x3)))).trans ((e27 x1 x2 x3 x0) : (op (op x1 (i3 x0 x1 x2 x3)) (op (op x2 x3) (i3 x0 x1 x2 x3))) = x0))
  have e32 : ∀ (x0 x1 x2 x3 : M), (i3 (op x0 (op (op x1 x2) x3)) (i1 x0 x3) x1 x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 (op h (op (op x1 x2) x3)) (i1 x0 x3) x1 x2)) (e11 x0 x3).symm) : (i3 (op x0 (op (op x1 x2) x3)) (i1 x0 x3) x1 x2) = (i3 (op (op (i1 x0 x3) x3) (op (op x1 x2) x3)) (i1 x0 x3) x1 x2)).trans ((e16 (i1 x0 x3) x3 x1 x2) : (i3 (op (op (i1 x0 x3) x3) (op (op x1 x2) x3)) (i1 x0 x3) x1 x2) = x3))
  have e33 : ∀ (x0 x1 x2 x3 : M), (i3 (op (op x0 x1) (op x2 x1)) x0 (i1 x2 x3) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) (op h x1)) x0 (i1 x2 x3) x3)) (e11 x2 x3).symm) : (i3 (op (op x0 x1) (op x2 x1)) x0 (i1 x2 x3) x3) = (i3 (op (op x0 x1) (op (op (i1 x2 x3) x3) x1)) x0 (i1 x2 x3) x3)).trans ((e16 x0 x1 (i1 x2 x3) x3) : (i3 (op (op x0 x1) (op (op (i1 x2 x3) x3) x1)) x0 (i1 x2 x3) x3) = x1))
  have e49 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 (i4 x2 x1 x0 x3) x3) = x2 := fun x0 x1 x2 x3 => (((e29 x1 x0 (i4 x2 x1 x0 x3) x3).symm : (d1 x0 x1 (i4 x2 x1 x0 x3) x3) = (op (op x1 x0) (op (op (i4 x2 x1 x0 x3) x3) x0))).trans ((e17 x1 x0 x2 x3) : (op (op x1 x0) (op (op (i4 x2 x1 x0 x3) x3) x0)) = x2))
  have e64 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (i3 x4 x0 (i1 x2 x3) x3)) (op x2 (i3 x4 x0 (i1 x2 x3) x3))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (i3 h x0 (i1 x2 x3) x3)) (fun (h : M) => ⟨(op (op x0 h) (op x2 h)), (e33 x0 h x2 x3)⟩) (op (op x0 (i3 x4 x0 (i1 x2 x3) x3)) (op x2 (i3 x4 x0 (i1 x2 x3) x3))) x4 (e33 x0 (i3 x4 x0 (i1 x2 x3) x3) x2 x3)
  obtain ⟨d2, e65⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 x0) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e66 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d2 x1 x0 x2) := fun x0 x1 x2 => ((e65 x1 x0 x2).symm : (op (op x0 x1) (op x2 x1)) = (d2 x1 x0 x2))
  have e67 : ∀ (x0 x1 x2 x3 : M), (i3 (d2 x0 x1 x2) x1 (i1 x2 x3) x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 h x1 (i1 x2 x3) x3)) (e65 x0 x1 x2)) : (i3 (d2 x0 x1 x2) x1 (i1 x2 x3) x3) = (i3 (op (op x1 x0) (op x2 x0)) x1 (i1 x2 x3) x3)).trans ((e33 x1 x0 x2 x3) : (i3 (op (op x1 x0) (op x2 x0)) x1 (i1 x2 x3) x3) = x0))
  have e68 : ∀ (x0 x1 x2 x3 : M), (d2 (i3 x0 x1 (i1 x2 x3) x3) x1 x2) = x0 := fun x0 x1 x2 x3 => (((e65 (i3 x0 x1 (i1 x2 x3) x3) x1 x2) : (d2 (i3 x0 x1 (i1 x2 x3) x3) x1 x2) = (op (op x1 (i3 x0 x1 (i1 x2 x3) x3)) (op x2 (i3 x0 x1 (i1 x2 x3) x3)))).trans ((e64 x1 x2 x3 x0) : (op (op x1 (i3 x0 x1 (i1 x2 x3) x3)) (op x2 (i3 x0 x1 (i1 x2 x3) x3))) = x0))
  have e78 : ∀ (x0 x1 x2 x3 : M), (i3 (d2 x0 x1 (op x2 x3)) x1 x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i3 (d2 x0 x1 (op x2 x3)) x1 h x3)) (e12 x2 x3).symm) : (i3 (d2 x0 x1 (op x2 x3)) x1 x2 x3) = (i3 (d2 x0 x1 (op x2 x3)) x1 (i1 (op x2 x3) x3) x3)).trans ((e67 x0 x1 (op x2 x3) x3) : (i3 (d2 x0 x1 (op x2 x3)) x1 (i1 (op x2 x3) x3) x3) = x0))
  have e82 : ∀ (x1 x2 x3 x4 : M), (i3 (d2 x4 x1 x2) x1 (i1 x2 x3) x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d2 h x1 x2)) (fun (h : M) => ⟨(i3 h x1 (i1 x2 x3) x3), (e68 h x1 x2 x3)⟩) (i3 (d2 x4 x1 x2) x1 (i1 x2 x3) x3) x4 (e68 (d2 x4 x1 x2) x1 x2 x3)
  obtain ⟨d3, e83⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (i3 x0 x1 (i1 x2 x0) x0) := ⟨fun x0 x1 x2 => (i3 x0 x1 (i1 x2 x0) x0), fun x0 x1 x2 => rfl⟩
  have e85 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e83 x0 x1 x2)) : (d2 (d3 x0 x1 x2) x1 x2) = (d2 (i3 x0 x1 (i1 x2 x0) x0) x1 x2)).trans ((e68 x0 x1 x2 x0) : (d2 (i3 x0 x1 (i1 x2 x0) x0) x1 x2) = x0))
  have e86 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e83 (d2 x0 x1 x2) x1 x2) : (d3 (d2 x0 x1 x2) x1 x2) = (i3 (d2 x0 x1 x2) x1 (i1 x2 (d2 x0 x1 x2)) (d2 x0 x1 x2))).trans ((e82 x1 x2 (d2 x0 x1 x2) x0) : (i3 (d2 x0 x1 x2) x1 (i1 x2 (d2 x0 x1 x2)) (d2 x0 x1 x2)) = x0))
  have e89 : ∀ (x0 x1 x2 : M), (d2 x0 (i1 x1 x0) x2) = (op x1 (op x2 x0)) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d2 h (i1 x1 x0) x2)) (e32 x1 (i1 x2 x0) x0 x0).symm) : (d2 x0 (i1 x1 x0) x2) = (d2 (i3 (op x1 (op (op (i1 x2 x0) x0) x0)) (i1 x1 x0) (i1 x2 x0) x0) (i1 x1 x0) x2)).trans ((e68 (op x1 (op (op (i1 x2 x0) x0) x0)) (i1 x1 x0) x2 x0) : (d2 (i3 (op x1 (op (op (i1 x2 x0) x0) x0)) (i1 x1 x0) (i1 x2 x0) x0) (i1 x1 x0) x2) = (op x1 (op (op (i1 x2 x0) x0) x0)))).trans ((congrArg (fun (h : M) => (op x1 (op h x0))) (e11 x2 x0)) : (op x1 (op (op (i1 x2 x0) x0) x0)) = (op x1 (op x2 x0))))
  have e94 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (i1 x2 x0)) = (op (op x1 x0) x2) := fun x0 x1 x2 => (((e66 x1 x0 (i1 x2 x0)).symm : (d2 x0 x1 (i1 x2 x0)) = (op (op x1 x0) (op (i1 x2 x0) x0))).trans ((congrArg (fun (h : M) => (op (op x1 x0) h)) (e11 x2 x0)) : (op (op x1 x0) (op (i1 x2 x0) x0)) = (op (op x1 x0) x2)))
  have e108 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 (op x2 x3)) = (d1 x0 x1 x2 x3) := fun x0 x1 x2 x3 => (((e31 (d2 x0 x1 (op x2 x3)) x1 x2 x3).symm : (d2 x0 x1 (op x2 x3)) = (d1 (i3 (d2 x0 x1 (op x2 x3)) x1 x2 x3) x1 x2 x3)).trans ((congrArg (fun (h : M) => (d1 h x1 x2 x3)) (e78 x0 x1 x2 x3)) : (d1 (i3 (d2 x0 x1 (op x2 x3)) x1 x2 x3) x1 x2 x3) = (d1 x0 x1 x2 x3)))
  have e129 : ∀ (x0 x1 x2 : M), (d3 (op x0 (op x1 x2)) (i1 x0 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (i1 x0 x2) x1)) (e89 x2 x0 x1).symm) : (d3 (op x0 (op x1 x2)) (i1 x0 x2) x1) = (d3 (d2 x2 (i1 x0 x2) x1) (i1 x0 x2) x1)).trans ((e86 x2 (i1 x0 x2) x1) : (d3 (d2 x2 (i1 x0 x2) x1) (i1 x0 x2) x1) = x2))
  have e131 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) x2) x0 (i1 x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x0 (i1 x2 x1))) (e94 x1 x0 x2).symm) : (d3 (op (op x0 x1) x2) x0 (i1 x2 x1)) = (d3 (d2 x1 x0 (i1 x2 x1)) x0 (i1 x2 x1))).trans ((e86 x1 x0 (i1 x2 x1)) : (d3 (d2 x1 x0 (i1 x2 x1)) x0 (i1 x2 x1)) = x1))
  have e155 : ∀ (x0 x1 x2 : M), (d3 x0 (i1 (i1 x0 (op x1 x2)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (i1 (i1 x0 (op x1 x2)) x2) x1)) (e11 x0 (op x1 x2)).symm) : (d3 x0 (i1 (i1 x0 (op x1 x2)) x2) x1) = (d3 (op (i1 x0 (op x1 x2)) (op x1 x2)) (i1 (i1 x0 (op x1 x2)) x2) x1)).trans ((e129 (i1 x0 (op x1 x2)) x1 x2) : (d3 (op (i1 x0 (op x1 x2)) (op x1 x2)) (i1 (i1 x0 (op x1 x2)) x2) x1) = x2))
  have e165 : ∀ (x0 x1 x3 : M), (i1 (i1 x0 (op x1 (d3 x0 x3 x1))) (d3 x0 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d3 x0 h x1)) (fun (h : M) => ⟨(i1 (i1 x0 (op x1 h)) h), (e155 x0 x1 h)⟩) (i1 (i1 x0 (op x1 (d3 x0 x3 x1))) (d3 x0 x3 x1)) x3 (e155 x0 x1 (d3 x0 x3 x1))
  obtain ⟨d4, e166⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (i1 (i1 x1 (op x2 x0)) x0) := ⟨fun x0 x1 x2 => (i1 (i1 x1 (op x2 x0)) x0), fun x0 x1 x2 => rfl⟩
  have e168 : ∀ (x0 x1 x2 : M), (d3 x0 (d4 x1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 x0 h x2)) (e166 x1 x0 x2)) : (d3 x0 (d4 x1 x0 x2) x2) = (d3 x0 (i1 (i1 x0 (op x2 x1)) x1) x2)).trans ((e155 x0 x2 x1) : (d3 x0 (i1 (i1 x0 (op x2 x1)) x1) x2) = x1))
  have e169 : ∀ (x0 x1 x2 : M), (d4 (d3 x0 x1 x2) x0 x2) = x1 := fun x0 x1 x2 => (((e166 (d3 x0 x1 x2) x0 x2) : (d4 (d3 x0 x1 x2) x0 x2) = (i1 (i1 x0 (op x2 (d3 x0 x1 x2))) (d3 x0 x1 x2))).trans ((e165 x0 x2 x1) : (i1 (i1 x0 (op x2 (d3 x0 x1 x2))) (d3 x0 x1 x2)) = x1))
  have e176 : ∀ (x0 x1 x2 : M), (d2 x0 (d4 x0 x1 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d4 x0 x1 x2) x2)) (e168 x1 x0 x2).symm) : (d2 x0 (d4 x0 x1 x2) x2) = (d2 (d3 x1 (d4 x0 x1 x2) x2) (d4 x0 x1 x2) x2)).trans ((e85 x1 (d4 x0 x1 x2) x2) : (d2 (d3 x1 (d4 x0 x1 x2) x2) (d4 x0 x1 x2) x2) = x1))
  have e183 : ∀ (x0 x1 x2 : M), (d4 x0 (op (op x1 x0) x2) (i1 x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (op (op x1 x0) x2) (i1 x2 x0))) (e131 x1 x0 x2).symm) : (d4 x0 (op (op x1 x0) x2) (i1 x2 x0)) = (d4 (d3 (op (op x1 x0) x2) x1 (i1 x2 x0)) (op (op x1 x0) x2) (i1 x2 x0))).trans ((e169 (op (op x1 x0) x2) x1 (i1 x2 x0)) : (d4 (d3 (op (op x1 x0) x2) x1 (i1 x2 x0)) (op (op x1 x0) x2) (i1 x2 x0)) = x1))
  have e243 : ∀ (x0 x2 x3 : M), (op (d4 x0 (op x3 x2) (i1 x2 x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 x0 (op h x2) (i1 x2 x0))) (fun (h : M) => ⟨(op h x0), (e183 x0 h x2)⟩) (op (d4 x0 (op x3 x2) (i1 x2 x0)) x0) x3 (e183 x0 (d4 x0 (op x3 x2) (i1 x2 x0)) x2)
  have e244 : ∀ (x0 x1 x2 : M), (op (d4 x0 (op x1 x2) (i1 x2 x0)) x0) = x1 := fun x0 x1 x2 => ((e243 x0 x2 x1) : (op (d4 x0 (op x1 x2) (i1 x2 x0)) x0) = x1)
  have e251 : ∀ (x0 x2 x3 : M), (d4 x0 (op (op x3 x0) x2) (i1 x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(d4 x0 (op h x2) (i1 x2 x0)), (e244 x0 h x2)⟩) (d4 x0 (op (op x3 x0) x2) (i1 x2 x0)) x3 (e244 x0 (op x3 x0) x2)
  obtain ⟨d5, e252⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d4 x1 (op x0 x0) (i1 x0 x1)) := ⟨fun x0 x1 => (d4 x1 (op x0 x0) (i1 x0 x1)), fun x0 x1 => rfl⟩
  have e253 : ∀ (x0 x1 : M), (d4 x0 (op x1 x1) (i1 x1 x0)) = (d5 x1 x0) := fun x0 x1 => ((e252 x1 x0).symm : (d4 x0 (op x1 x1) (i1 x1 x0)) = (d5 x1 x0))
  have e254 : ∀ (x0 x1 : M), (op (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e252 x0 x1)) : (op (d5 x0 x1) x1) = (op (d4 x1 (op x0 x0) (i1 x0 x1)) x1)).trans ((e244 x1 x0 x0) : (op (d4 x1 (op x0 x0) (i1 x0 x1)) x1) = x0))
  have e255 : ∀ (x0 x1 : M), (d5 (op x0 x1) x1) = x0 := fun x0 x1 => (((e252 (op x0 x1) x1) : (d5 (op x0 x1) x1) = (d4 x1 (op (op x0 x1) (op x0 x1)) (i1 (op x0 x1) x1))).trans ((e251 x1 (op x0 x1) x0) : (d4 x1 (op (op x0 x1) (op x0 x1)) (i1 (op x0 x1) x1)) = x0))
  have e285 : ∀ (x0 x1 : M), (i1 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e254 x0 x1).symm) : (i1 x0 x1) = (i1 (op (d5 x0 x1) x1) x1)).trans ((e12 (d5 x0 x1) x1) : (i1 (op (d5 x0 x1) x1) x1) = (d5 x0 x1)))
  have e308 : ∀ (x0 x1 : M), (d5 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (i2 x0 x1))) (e13 x1 x0).symm) : (d5 x0 (i2 x0 x1)) = (d5 (op x1 (i2 x0 x1)) (i2 x0 x1))).trans ((e255 x1 (i2 x0 x1)) : (d5 (op x1 (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e455 : ∀ (x0 x1 : M), (d4 x0 (op x1 x1) (d5 x1 x0)) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 (op x1 x1) h)) (e285 x1 x0).symm) : (d4 x0 (op x1 x1) (d5 x1 x0)) = (d4 x0 (op x1 x1) (i1 x1 x0))).trans ((e253 x0 x1) : (d4 x0 (op x1 x1) (i1 x1 x0)) = (d5 x1 x0)))
  have e460 : ∀ (x0 x1 : M), (d4 (i2 x0 x1) (op x0 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 (i2 x0 x1) (op x0 x0) h)) (e308 x0 x1).symm) : (d4 (i2 x0 x1) (op x0 x0) x1) = (d4 (i2 x0 x1) (op x0 x0) (d5 x0 (i2 x0 x1)))).trans ((e455 (i2 x0 x1) x0) : (d4 (i2 x0 x1) (op x0 x0) (d5 x0 (i2 x0 x1))) = (d5 x0 (i2 x0 x1)))).trans ((e308 x0 x1) : (d5 x0 (i2 x0 x1)) = x1))
  have e467 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (i2 x0 x1) x1 x1) := fun x0 x1 => (((e176 (i2 x0 x1) (op x0 x0) x1).symm : (op x0 x0) = (d2 (i2 x0 x1) (d4 (i2 x0 x1) (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d2 (i2 x0 x1) h x1)) (e460 x0 x1)) : (d2 (i2 x0 x1) (d4 (i2 x0 x1) (op x0 x0) x1) x1) = (d2 (i2 x0 x1) x1 x1)))
  obtain ⟨d9, e811⟩ : ∃ d9 : M → M, ∀ (x0 : M), (d9 x0) = (d2 (i2 x0 x0) x0 x0) := ⟨fun x0 => (d2 (i2 x0 x0) x0 x0), fun x0 => rfl⟩
  have e812 : ∀ (x0 : M), (op x0 x0) = (d9 x0) := fun x0 => (((e467 x0 x0) : (op x0 x0) = (d2 (i2 x0 x0) x0 x0)).trans ((e811 x0).symm : (d2 (i2 x0 x0) x0 x0) = (d9 x0)))
  have e9204 : ∀ (x0 x1 x2 x3 : M), (op (d9 x0) (op x0 (d1 x0 x1 x2 x3))) = x1 := fun x0 x1 x2 x3 => (((((congrArg (fun (h : M) => (op (d9 x0) (op x0 h))) (e108 x0 x1 x2 x3).symm) : (op (d9 x0) (op x0 (d1 x0 x1 x2 x3))) = (op (d9 x0) (op x0 (d2 x0 x1 (op x2 x3))))).trans ((congrArg (fun (h : M) => (op (d9 x0) (op x0 h))) (e66 x1 x0 (op x2 x3)).symm) : (op (d9 x0) (op x0 (d2 x0 x1 (op x2 x3)))) = (op (d9 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))))).trans ((congrArg (fun (h : M) => (op h (op x0 (op (op x1 x0) (op (op x2 x3) x0))))) (e812 x0).symm) : (op (d9 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))))).trans ((e10 x0 x1 x2 x3) : (op (op x0 x0) (op x0 (op (op x1 x0) (op (op x2 x3) x0)))) = x1))
  have e9211 : ∀ (x0 x1 x2 : M), (op (d9 x0) (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d9 x0) (op x0 h))) (e49 x0 x2 x1 x0).symm) : (op (d9 x0) (op x0 x1)) = (op (d9 x0) (op x0 (d1 x0 x2 (i4 x1 x2 x0 x0) x0)))).trans ((e9204 x0 x2 (i4 x1 x2 x0 x0) x0) : (op (d9 x0) (op x0 (d1 x0 x2 (i4 x1 x2 x0 x0) x0))) = x2))
  intro ua ub
  exact (e9211 ua ua ua).symm.trans (e9211 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 x1) (op (op x2 x3) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
