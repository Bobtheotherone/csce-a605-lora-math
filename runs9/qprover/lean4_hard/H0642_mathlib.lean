import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x2) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x2) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op h x0))))) (s2_3 x1 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) x1)))) x0))))).trans ((s2_3 x0 x1 (op x1 (op (op x2 x1) (op (op x2 x0) x1)))) : (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) x1)))) x0)))) = x1))
    have s2_8 : c900 = c901 := ((((s2_7 c910 c900 c900).symm : c900 = (op c910 (op c910 (op (op c900 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h (op c900 c910))))) s2_4) : (op c910 (op c910 (op (op c900 c910) (op c900 c910)))) = (op c910 (op c910 (op (op c901 c910) (op c900 c910)))))).trans ((s2_7 c910 c901 c900) : (op c910 (op c910 (op (op c901 c910) (op c900 c910)))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op h x0))))) (s4_5 x1 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) x1)))) x0))))).trans ((s4_5 x0 x1 (op x1 (op (op x2 x1) (op (op x2 x0) x1)))) : (op x0 (op x0 (op (op x1 x0) (op (op x1 (op x1 (op (op x2 x1) (op (op x2 x0) x1)))) x0)))) = x1))
    have s4_16 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (s4_6 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) x2))) = (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s4_14 x0 x1 (i1 x2 x0)) : (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s4_16 (op x2 x0) x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))))).trans ((s4_16 x0 x2 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) : (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) x0))))) = x2))
    exact (((s4_25 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s4_25 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) (op (op c900 c911) c910)) = (op (op c901 c910) (op (op c901 c911) c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_20 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op h x0))))) (s6_10 x1 x2).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) x0))))).trans ((s6_7 x0 x1 (i2 x2 x1)) : (op x0 (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) x0)))) = x1))
    have s6_23 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (s6_8 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) x2))) = (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s6_20 x0 x1 (i1 x2 x0)) : (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s6_32 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s6_10 (op x2 x0) x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))))).trans ((s6_23 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))) = x2))
    exact (((s6_32 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s6_32 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x1) (op (op (i3 x3 x1 x2) x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op (op x0 x2) x1))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op (op x0 x2) x1))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2) x0 (e6 x1 x2 (op (op x0 x1) (op (op x0 x2) x1)))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c900) (op (op c910 c911) c900)) = (op (op c910 c901) (op (op c910 c911) c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_39 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) (op h x0))))) (s8_12 x1 x2).symm) : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) x0))))).trans ((s8_9 x0 x1 (i2 x2 x1)) : (op x0 (op x0 (op (op x1 x0) (op (op x1 (i2 x2 x1)) x0)))) = x1))
    have s8_49 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 x0) h)))) (s8_10 x2 x0).symm) : (op x0 (op x0 (op (op x1 x0) x2))) = (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))))).trans ((s8_39 x0 x1 (i1 x2 x0)) : (op x0 (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))) = x1))
    have s8_66 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s8_12 (op x2 x0) x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0)))))).trans ((s8_49 x0 x2 (i2 x1 (op x2 x0))) : (op x0 (op x0 (op (op x2 x0) (i2 x1 (op x2 x0))))) = x2))
    exact (((s8_66 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s8_66 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (i4 x3 x1 x2)) (op (op x1 x2) (i4 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x1 x2) x0))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x1 x2) x0))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op (op x1 x0) (op (op x1 x2) x0)) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op (op x1 x0) (op (op x1 x2) x0)) x1 x2) x0 (e8 x1 x2 (op (op x1 x0) (op (op x1 x2) x0)))
  have e12 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1)
  have e13 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e15 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e18 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2) = x0 := fun x0 x1 x2 => ((e7 x0 x1 x2) : (i3 (op (op x0 x1) (op (op x0 x2) x1)) x1 x2) = x0)
  have e20 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x1) (op (op x0 x2) x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e9 x1 x0 x2) : (i4 (op (op x0 x1) (op (op x0 x2) x1)) x0 x2) = x1)
  have e31 : ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x1) (op (op (i3 x3 x1 x2) x2) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i3 h x1 x2)) (fun (h : M) => ⟨(op (op h x1) (op (op h x2) x1)), (e18 h x1 x2)⟩) (op (op (i3 x3 x1 x2) x1) (op (op (i3 x3 x1 x2) x2) x1)) x3 (e18 (i3 x3 x1 x2) x1 x2)
  obtain ⟨d1, e32⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op (op x0 x2) x1)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op (op x0 x2) x1)), fun x0 x1 x2 => rfl⟩
  have e33 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x2) x1)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e32 x0 x1 x2).symm : (op (op x0 x1) (op (op x0 x2) x1)) = (d1 x0 x1 x2))
  have e35 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e32 (i3 x0 x1 x2) x1 x2) : (d1 (i3 x0 x1 x2) x1 x2) = (op (op (i3 x0 x1 x2) x1) (op (op (i3 x0 x1 x2) x2) x1))).trans ((e31 x1 x2 x0) : (op (op (i3 x0 x1 x2) x1) (op (op (i3 x0 x1 x2) x2) x1)) = x0))
  have e40 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x2 x1)) x1 (i2 x2 x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) (op h x1)) x1 (i2 x2 x0))) (e15 x0 x2).symm) : (i3 (op (op x0 x1) (op x2 x1)) x1 (i2 x2 x0)) = (i3 (op (op x0 x1) (op (op x0 (i2 x2 x0)) x1)) x1 (i2 x2 x0))).trans ((e18 x0 x1 (i2 x2 x0)) : (i3 (op (op x0 x1) (op (op x0 (i2 x2 x0)) x1)) x1 (i2 x2 x0)) = x0))
  have e53 : ∀ (x0 x1 x2 : M), (i4 (d1 x0 x1 x2) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x0 x2)) (e33 x0 x1 x2).symm) : (i4 (d1 x0 x1 x2) x0 x2) = (i4 (op (op x0 x1) (op (op x0 x2) x1)) x0 x2)).trans ((e20 x0 x1 x2) : (i4 (op (op x0 x1) (op (op x0 x2) x1)) x0 x2) = x1))
  have e54 : ∀ (x0 x2 x3 : M), (d1 x0 (i4 x3 x0 x2) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i4 h x0 x2)) (fun (h : M) => ⟨(d1 x0 h x2), (e53 x0 h x2)⟩) (d1 x0 (i4 x3 x0 x2) x2) x3 (e53 x0 (i4 x3 x0 x2) x2)
  have e55 : ∀ (x0 x1 x2 : M), (d1 x0 (i4 x1 x0 x2) x2) = x1 := fun x0 x1 x2 => ((e54 x0 x2 x1) : (d1 x0 (i4 x1 x0 x2) x2) = x1)
  have e56 : ∀ (x0 x1 x2 : M), (i4 x0 (i3 x0 x1 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i3 x0 x1 x2) x2)) (e35 x0 x1 x2).symm) : (i4 x0 (i3 x0 x1 x2) x2) = (i4 (d1 (i3 x0 x1 x2) x1 x2) (i3 x0 x1 x2) x2)).trans ((e53 (i3 x0 x1 x2) x1 x2) : (i4 (d1 (i3 x0 x1 x2) x1 x2) (i3 x0 x1 x2) x2) = x1))
  have e74 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x2) x1 (i2 (i1 x2 x1) x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) h) x1 (i2 (i1 x2 x1) x0))) (e13 x2 x1).symm) : (i3 (op (op x0 x1) x2) x1 (i2 (i1 x2 x1) x0)) = (i3 (op (op x0 x1) (op (i1 x2 x1) x1)) x1 (i2 (i1 x2 x1) x0))).trans ((e40 x0 x1 (i1 x2 x1)) : (i3 (op (op x0 x1) (op (i1 x2 x1) x1)) x1 (i2 (i1 x2 x1) x0)) = x0))
  have e79 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x1) (op x2 x1)) x0 (i2 x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op (op x0 x1) (op x2 x1)) h (i2 x2 x0))) (e40 x0 x1 x2).symm) : (i4 (op (op x0 x1) (op x2 x1)) x0 (i2 x2 x0)) = (i4 (op (op x0 x1) (op x2 x1)) (i3 (op (op x0 x1) (op x2 x1)) x1 (i2 x2 x0)) (i2 x2 x0))).trans ((e56 (op (op x0 x1) (op x2 x1)) x1 (i2 x2 x0)) : (i4 (op (op x0 x1) (op x2 x1)) (i3 (op (op x0 x1) (op x2 x1)) x1 (i2 x2 x0)) (i2 x2 x0)) = x1))
  have e113 : ∀ (x0 x1 x2 : M), (i3 x0 x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2))) (e15 (op x2 x1) x0).symm) : (i3 x0 x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2)) = (i3 (op (op x2 x1) (i2 x0 (op x2 x1))) x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2))).trans ((e74 x2 x1 (i2 x0 (op x2 x1))) : (i3 (op (op x2 x1) (i2 x0 (op x2 x1))) x1 (i2 (i1 (i2 x0 (op x2 x1)) x1) x2)) = x2))
  obtain ⟨d2, e121⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 x0) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e122 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d2 x1 x0 x2) := fun x0 x1 x2 => ((e121 x1 x0 x2).symm : (op (op x0 x1) (op x2 x1)) = (d2 x1 x0 x2))
  have e123 : ∀ (x0 x1 x2 : M), (i4 (d2 x0 x1 x2) x1 (i2 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x1 (i2 x2 x1))) (e121 x0 x1 x2)) : (i4 (d2 x0 x1 x2) x1 (i2 x2 x1)) = (i4 (op (op x1 x0) (op x2 x0)) x1 (i2 x2 x1))).trans ((e79 x1 x0 x2) : (i4 (op (op x1 x0) (op x2 x0)) x1 (i2 x2 x1)) = x0))
  have e135 : ∀ (x0 x1 x2 : M), (i4 (d2 x0 x1 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (d2 x0 x1 (op x1 x2)) x1 h)) (e16 x1 x2).symm) : (i4 (d2 x0 x1 (op x1 x2)) x1 x2) = (i4 (d2 x0 x1 (op x1 x2)) x1 (i2 (op x1 x2) x1))).trans ((e123 x0 x1 (op x1 x2)) : (i4 (d2 x0 x1 (op x1 x2)) x1 (i2 (op x1 x2) x1)) = x0))
  have e158 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (op x1 x2)) = (d1 x1 x0 x2) := fun x0 x1 x2 => (((e55 x1 (d2 x0 x1 (op x1 x2)) x2).symm : (d2 x0 x1 (op x1 x2)) = (d1 x1 (i4 (d2 x0 x1 (op x1 x2)) x1 x2) x2)).trans ((congrArg (fun (h : M) => (d1 x1 h x2)) (e135 x0 x1 x2)) : (d1 x1 (i4 (d2 x0 x1 (op x1 x2)) x1 x2) x2) = (d1 x1 x0 x2)))
  have e276 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (i2 (i1 (i2 x0 (op x1 x2)) x2) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 x0 h (i2 (i1 (i2 x0 (op x1 x2)) x2) x1))) (e113 x0 x2 x1).symm) : (i4 x0 x1 (i2 (i1 (i2 x0 (op x1 x2)) x2) x1)) = (i4 x0 (i3 x0 x2 (i2 (i1 (i2 x0 (op x1 x2)) x2) x1)) (i2 (i1 (i2 x0 (op x1 x2)) x2) x1))).trans ((e56 x0 x2 (i2 (i1 (i2 x0 (op x1 x2)) x2) x1)) : (i4 x0 (i3 x0 x2 (i2 (i1 (i2 x0 (op x1 x2)) x2) x1)) (i2 (i1 (i2 x0 (op x1 x2)) x2) x1)) = x2))
  obtain ⟨d3, e621⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (i2 (i1 (i2 x1 (op x2 x0)) x0) x2) := ⟨fun x0 x1 x2 => (i2 (i1 (i2 x1 (op x2 x0)) x0) x2), fun x0 x1 x2 => rfl⟩
  have e623 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (d3 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 x0 x1 h)) (e621 x2 x0 x1)) : (i4 x0 x1 (d3 x2 x0 x1)) = (i4 x0 x1 (i2 (i1 (i2 x0 (op x1 x2)) x2) x1))).trans ((e276 x0 x1 x2) : (i4 x0 x1 (i2 (i1 (i2 x0 (op x1 x2)) x2) x1)) = x2))
  have e639 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d3 x1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h (d3 x1 x2 x0))) (e623 x2 x0 x1).symm) : (d1 x0 x1 (d3 x1 x2 x0)) = (d1 x0 (i4 x2 x0 (d3 x1 x2 x0)) (d3 x1 x2 x0))).trans ((e55 x0 x2 (d3 x1 x2 x0)) : (d1 x0 (i4 x2 x0 (d3 x1 x2 x0)) (d3 x1 x2 x0)) = x2))
  have e25508 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x0 h))) (e158 x0 x1 x2).symm) : (op x0 (op x0 (d1 x1 x0 x2))) = (op x0 (op x0 (d2 x0 x1 (op x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e122 x1 x0 (op x1 x2)).symm) : (op x0 (op x0 (d2 x0 x1 (op x1 x2)))) = (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))))).trans ((e12 x0 x1 x2) : (op x0 (op x0 (op (op x1 x0) (op (op x1 x2) x0)))) = x1))
  have e25538 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e639 x2 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (d1 x2 x0 (d3 x0 x1 x2))))).trans ((e25508 x0 x2 (d3 x0 x1 x2)) : (op x0 (op x0 (d1 x2 x0 (d3 x0 x1 x2)))) = x2))
  intro ua ub
  exact (e25538 ua ua ua).symm.trans (e25538 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 x1) (op (op x0 x2) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
