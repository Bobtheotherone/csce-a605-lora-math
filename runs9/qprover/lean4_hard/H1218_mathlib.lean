import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x0) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x0) x1) (op x2 x1))))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 (op (op (op c900 c900) c900) (op c900 c900)))))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op c900 (op (op h c900) (op c900 c900)))))) s2_4) : (op c900 (op c900 (op c900 (op (op (op c900 c900) c900) (op c900 c900))))) = (op c900 (op c900 (op c900 (op (op (op c901 c901) c900) (op c900 c900))))))).trans ((s2_3 c900 c901 c900) : (op c900 (op c900 (op c900 (op (op (op c901 c901) c900) (op c900 c900))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_9 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 x0))))) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op h x0) (op x2 x0)))))) (s4_6 x1).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 x0))))) = (op x0 (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) x0) (op x2 x0)))))).trans ((s4_5 x0 (i1 x1) x2) : (op x0 (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) x0) (op x2 x0))))) = (i1 x1)))
    have s4_13 : (i1 c900) = (i1 c901) := ((((s4_9 c910 c900 c900).symm : (i1 c900) = (op c910 (op c910 (op c910 (op (op c900 c910) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op h (op c900 c910)))))) s4_8) : (op c910 (op c910 (op c910 (op (op c900 c910) (op c900 c910))))) = (op c910 (op c910 (op c910 (op (op c901 c910) (op c900 c910))))))).trans ((s4_9 c910 c901 c900) : (op c910 (op c910 (op c910 (op (op c901 c910) (op c900 c910))))) = (i1 c901)))
    have s4_14 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_13) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_13) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_14 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) h))))) (s6_10 x2 x0).symm) : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) x2)))) = (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op (i2 x2 x0) x0)))))).trans ((s6_7 x0 x1 (i2 x2 x0)) : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op (i2 x2 x0) x0))))) = x1))
    have s6_22 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (s6_17 (op (op x2 x2) x0) x1 x0).symm) : (op x0 (op x0 (op x0 x1))) = (op x0 (op x0 (op x0 (op (op (op x2 x2) x0) (op (op (op x2 x2) x0) (op (op (op x2 x2) x0) (op (op (op x1 x1) (op (op x2 x2) x0)) x0)))))))).trans ((s6_17 x0 x2 (op (op (op x2 x2) x0) (op (op (op x2 x2) x0) (op (op (op x1 x1) (op (op x2 x2) x0)) x0)))) : (op x0 (op x0 (op x0 (op (op (op x2 x2) x0) (op (op (op x2 x2) x0) (op (op (op x2 x2) x0) (op (op (op x1 x1) (op (op x2 x2) x0)) x0))))))) = x2))
    exact (((s6_22 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s6_22 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 x0) x1) x0 (e6 x1 (op x1 x0))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c910) c900) (op c911 c900)) = (op (op (op c910 c910) c901) (op c911 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1)
    have s8_12 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s8_14 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
    have s8_23 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) x2)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) h))))) (s8_12 x2 x0).symm) : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) x2)))) = (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op (i2 x2 x0) x0)))))).trans ((s8_9 x0 x1 (i2 x2 x0)) : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op (i2 x2 x0) x0))))) = x1))
    have s8_30 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (s8_14 (op (op x2 x2) x0) x1).symm) : (op x0 (op x0 (op x0 x1))) = (op x0 (op x0 (op x0 (op (op (op x2 x2) x0) (i3 x1 (op (op x2 x2) x0))))))).trans ((s8_23 x0 x2 (i3 x1 (op (op x2 x2) x0))) : (op x0 (op x0 (op x0 (op (op (op x2 x2) x0) (i3 x1 (op (op x2 x2) x0)))))) = x2))
    exact (((s8_30 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s8_30 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x1) (i4 x3 x1 x2)) (op x2 (i4 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x1) x0) (op x2 x0))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x1) x0) (op x2 x0))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op (op (op x1 x1) x0) (op x2 x0)) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op (op (op x1 x1) x0) (op x2 x0)) x1 x2) x0 (e8 x1 x2 (op (op (op x1 x1) x0) (op x2 x0)))
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1)
  have e11 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e12 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e13 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e15 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 x1) x0) = x1)
  have e18 : ∀ (x0 x1 x2 : M), (i4 (op (op (op x0 x0) x1) (op x2 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e9 x1 x0 x2) : (i4 (op (op (op x0 x0) x1) (op x2 x1)) x0 x2) = x1)
  have e24 : ∀ (x0 x1 : M), (i2 x0 (i3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (i3 x0 x1))) (e15 x1 x0).symm) : (i2 x0 (i3 x0 x1)) = (i2 (op x1 (i3 x0 x1)) (i3 x0 x1))).trans ((e14 x1 (i3 x0 x1)) : (i2 (op x1 (i3 x0 x1)) (i3 x0 x1)) = x1))
  have e30 : ∀ (x0 x2 x3 : M), (op (op (op x0 x0) (i4 x3 x0 x2)) (op x2 (i4 x3 x0 x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i4 h x0 x2)) (fun (h : M) => ⟨(op (op (op x0 x0) h) (op x2 h)), (e18 x0 h x2)⟩) (op (op (op x0 x0) (i4 x3 x0 x2)) (op x2 (i4 x3 x0 x2))) x3 (e18 x0 (i4 x3 x0 x2) x2)
  obtain ⟨d1, e31⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x1) x0) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x1) x0) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e34 : ∀ (x0 x1 x2 : M), (d1 (i4 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e31 (i4 x0 x1 x2) x1 x2) : (d1 (i4 x0 x1 x2) x1 x2) = (op (op (op x1 x1) (i4 x0 x1 x2)) (op x2 (i4 x0 x1 x2)))).trans ((e30 x1 x2 x0) : (op (op (op x1 x1) (i4 x0 x1 x2)) (op x2 (i4 x0 x1 x2))) = x0))
  have e35 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x1) (op x2 x1)) (i1 x0) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op (op h x1) (op x2 x1)) (i1 x0) x2)) (e11 x0).symm) : (i4 (op (op x0 x1) (op x2 x1)) (i1 x0) x2) = (i4 (op (op (op (i1 x0) (i1 x0)) x1) (op x2 x1)) (i1 x0) x2)).trans ((e18 (i1 x0) x1 x2) : (i4 (op (op (op (i1 x0) (i1 x0)) x1) (op x2 x1)) (i1 x0) x2) = x1))
  have e53 : ∀ (x0 x2 x3 : M), (op (op x0 (i4 x3 (i1 x0) x2)) (op x2 (i4 x3 (i1 x0) x2))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i4 h (i1 x0) x2)) (fun (h : M) => ⟨(op (op x0 h) (op x2 h)), (e35 x0 h x2)⟩) (op (op x0 (i4 x3 (i1 x0) x2)) (op x2 (i4 x3 (i1 x0) x2))) x3 (e35 x0 (i4 x3 (i1 x0) x2) x2)
  obtain ⟨d2, e54⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op x1 x0) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e55 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d2 x1 x0 x2) := fun x0 x1 x2 => ((e54 x1 x0 x2).symm : (op (op x0 x1) (op x2 x1)) = (d2 x1 x0 x2))
  have e56 : ∀ (x0 x1 x2 : M), (i4 (d2 x0 x1 x2) (i1 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i1 x1) x2)) (e54 x0 x1 x2)) : (i4 (d2 x0 x1 x2) (i1 x1) x2) = (i4 (op (op x1 x0) (op x2 x0)) (i1 x1) x2)).trans ((e35 x1 x0 x2) : (i4 (op (op x1 x0) (op x2 x0)) (i1 x1) x2) = x0))
  have e57 : ∀ (x0 x1 x2 : M), (d2 (i4 x0 (i1 x1) x2) x1 x2) = x0 := fun x0 x1 x2 => (((e54 (i4 x0 (i1 x1) x2) x1 x2) : (d2 (i4 x0 (i1 x1) x2) x1 x2) = (op (op x1 (i4 x0 (i1 x1) x2)) (op x2 (i4 x0 (i1 x1) x2)))).trans ((e53 x1 x2 x0) : (op (op x1 (i4 x0 (i1 x1) x2)) (op x2 (i4 x0 (i1 x1) x2))) = x0))
  have e61 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) (i1 (i2 x0 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op h (op x1 x2)) (i1 (i2 x0 x2)) x1)) (e13 x0 x2).symm) : (i4 (op x0 (op x1 x2)) (i1 (i2 x0 x2)) x1) = (i4 (op (op (i2 x0 x2) x2) (op x1 x2)) (i1 (i2 x0 x2)) x1)).trans ((e35 (i2 x0 x2) x2 x1) : (i4 (op (op (i2 x0 x2) x2) (op x1 x2)) (i1 (i2 x0 x2)) x1) = x2))
  have e69 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1) x2) = (d2 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i1 x1) x2)) (e56 x0 x1 x2).symm) : (d1 x0 (i1 x1) x2) = (d1 (i4 (d2 x0 x1 x2) (i1 x1) x2) (i1 x1) x2)).trans ((e34 (d2 x0 x1 x2) (i1 x1) x2) : (d1 (i4 (d2 x0 x1 x2) (i1 x1) x2) (i1 x1) x2) = (d2 x0 x1 x2)))
  have e72 : ∀ (x0 x1 : M), (i1 (d2 x0 x1 x1)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e55 x1 x0 x1).symm) : (i1 (d2 x0 x1 x1)) = (i1 (op (op x1 x0) (op x1 x0)))).trans ((e12 (op x1 x0)) : (i1 (op (op x1 x0) (op x1 x0))) = (op x1 x0)))
  have e76 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (i2 x2 x0)) = (op (op x1 x0) x2) := fun x0 x1 x2 => (((e55 x1 x0 (i2 x2 x0)).symm : (d2 x0 x1 (i2 x2 x0)) = (op (op x1 x0) (op (i2 x2 x0) x0))).trans ((congrArg (fun (h : M) => (op (op x1 x0) h)) (e13 x2 x0)) : (op (op x1 x0) (op (i2 x2 x0) x0)) = (op (op x1 x0) x2)))
  have e86 : ∀ (x0 x1 : M), (op x0 (i4 x1 (i1 x0) x0)) = (i1 x1) := fun x0 x1 => (((e72 (i4 x1 (i1 x0) x0) x0).symm : (op x0 (i4 x1 (i1 x0) x0)) = (i1 (d2 (i4 x1 (i1 x0) x0) x0 x0))).trans ((congrArg (fun (h : M) => (i1 h)) (e57 x1 x0 x0)) : (i1 (d2 (i4 x1 (i1 x0) x0) x0 x0)) = (i1 x1)))
  have e88 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x1) x2) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e69 x0 (op x1 x1) x2).symm : (d2 x0 (op x1 x1) x2) = (d1 x0 (i1 (op x1 x1)) x2)).trans ((congrArg (fun (h : M) => (d1 x0 h x2)) (e12 x1)) : (d1 x0 (i1 (op x1 x1)) x2) = (d1 x0 x1 x2)))
  have e92 : ∀ (x0 x1 : M), (i4 x0 (i1 x1) x1) = (i3 (i1 x0) x1) := fun x0 x1 => (((e16 x1 (i4 x0 (i1 x1) x1)).symm : (i4 x0 (i1 x1) x1) = (i3 (op x1 (i4 x0 (i1 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e86 x1 x0)) : (i3 (op x1 (i4 x0 (i1 x1) x1)) x1) = (i3 (i1 x0) x1)))
  have e107 : ∀ (x0 x1 : M), (d2 (i3 (i1 x0) x1) x1 x1) = x0 := fun x0 x1 => ((((e69 (i3 (i1 x0) x1) x1 x1).symm : (d2 (i3 (i1 x0) x1) x1 x1) = (d1 (i3 (i1 x0) x1) (i1 x1) x1)).trans ((congrArg (fun (h : M) => (d1 h (i1 x1) x1)) (e92 x0 x1).symm) : (d1 (i3 (i1 x0) x1) (i1 x1) x1) = (d1 (i4 x0 (i1 x1) x1) (i1 x1) x1))).trans ((e34 x0 (i1 x1) x1) : (d1 (i4 x0 (i1 x1) x1) (i1 x1) x1) = x0))
  have e132 : ∀ (x0 x1 : M), (d1 (i3 (i1 x0) (op x1 x1)) x1 (op x1 x1)) = x0 := fun x0 x1 => (((e88 (i3 (i1 x0) (op x1 x1)) x1 (op x1 x1)).symm : (d1 (i3 (i1 x0) (op x1 x1)) x1 (op x1 x1)) = (d2 (i3 (i1 x0) (op x1 x1)) (op x1 x1) (op x1 x1))).trans ((e107 x0 (op x1 x1)) : (d2 (i3 (i1 x0) (op x1 x1)) (op x1 x1) (op x1 x1)) = x0))
  have e223 : ∀ (x1 x2 : M), (i3 (i1 (d1 x2 x1 (op x1 x1))) (op x1 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1 (op x1 x1))) (fun (h : M) => ⟨(i3 (i1 h) (op x1 x1)), (e132 h x1)⟩) (i3 (i1 (d1 x2 x1 (op x1 x1))) (op x1 x1)) x2 (e132 (d1 x2 x1 (op x1 x1)) x1)
  obtain ⟨d3, e224⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i3 (i1 x0) (op x1 x1)) := ⟨fun x0 x1 => (i3 (i1 x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e225 : ∀ (x0 x1 : M), (i3 (i1 x0) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e224 x0 x1).symm : (i3 (i1 x0) (op x1 x1)) = (d3 x0 x1))
  have e227 : ∀ (x0 x1 : M), (d3 (d1 x0 x1 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e224 (d1 x0 x1 (op x1 x1)) x1) : (d3 (d1 x0 x1 (op x1 x1)) x1) = (i3 (i1 (d1 x0 x1 (op x1 x1))) (op x1 x1))).trans ((e223 x1 x0) : (i3 (i1 (d1 x0 x1 (op x1 x1))) (op x1 x1)) = x0))
  obtain ⟨d4, e240⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 x1 (op x1 x1)) := ⟨fun x0 x1 => (d1 x0 x1 (op x1 x1)), fun x0 x1 => rfl⟩
  have e241 : ∀ (x0 x1 : M), (d1 x0 x1 (op x1 x1)) = (d4 x0 x1) := fun x0 x1 => ((e240 x0 x1).symm : (d1 x0 x1 (op x1 x1)) = (d4 x0 x1))
  have e242 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e240 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (d1 x0 x1 (op x1 x1)) x1)).trans ((e227 x0 x1) : (d3 (d1 x0 x1 (op x1 x1)) x1) = x0))
  have e250 : ∀ (x0 x1 : M), (i3 (i1 x0) x1) = (d3 x0 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (i1 x0) h)) (e11 x1).symm) : (i3 (i1 x0) x1) = (i3 (i1 x0) (op (i1 x1) (i1 x1)))).trans ((e225 x0 (i1 x1)) : (i3 (i1 x0) (op (i1 x1) (i1 x1))) = (d3 x0 (i1 x1))))
  have e256 : ∀ (x0 x1 : M), (d2 x0 x1 x1) = (d4 x0 (i1 x1)) := fun x0 x1 => ((((e69 x0 x1 x1).symm : (d2 x0 x1 x1) = (d1 x0 (i1 x1) x1)).trans ((congrArg (fun (h : M) => (d1 x0 (i1 x1) h)) (e11 x1).symm) : (d1 x0 (i1 x1) x1) = (d1 x0 (i1 x1) (op (i1 x1) (i1 x1))))).trans ((e241 x0 (i1 x1)) : (d1 x0 (i1 x1) (op (i1 x1) (i1 x1))) = (d4 x0 (i1 x1))))
  have e274 : ∀ (x0 x1 : M), (i2 (i1 x0) (d3 x0 (i1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (i1 x0) h)) (e250 x0 x1).symm) : (i2 (i1 x0) (d3 x0 (i1 x1))) = (i2 (i1 x0) (i3 (i1 x0) x1))).trans ((e24 (i1 x0) x1) : (i2 (i1 x0) (i3 (i1 x0) x1)) = x1))
  have e280 : ∀ (x0 x1 : M), (i1 (d4 x0 (i1 x1))) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e256 x0 x1).symm) : (i1 (d4 x0 (i1 x1))) = (i1 (d2 x0 x1 x1))).trans ((e72 x0 x1) : (i1 (d2 x0 x1 x1)) = (op x1 x0)))
  have e301 : ∀ (x0 x2 : M), (i1 (i2 (i1 x0) (d3 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 (i1 x0) (d3 x0 h))) (fun (h : M) => ⟨(i1 h), (e274 x0 h)⟩) (i1 (i2 (i1 x0) (d3 x0 x2))) x2 (e274 x0 (i2 (i1 x0) (d3 x0 x2)))
  have e302 : ∀ (x0 x1 : M), (i1 (i2 (i1 x0) (d3 x0 x1))) = x1 := fun x0 x1 => ((e301 x0 x1) : (i1 (i2 (i1 x0) (d3 x0 x1))) = x1)
  obtain ⟨d5, e309⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (i2 (i1 x0) (d3 x0 x0)) := ⟨fun x0 => (i2 (i1 x0) (d3 x0 x0)), fun x0 => rfl⟩
  have e311 : ∀ (x0 : M), (i1 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e309 x0)) : (i1 (d5 x0)) = (i1 (i2 (i1 x0) (d3 x0 x0)))).trans ((e302 x0 x0) : (i1 (i2 (i1 x0) (d3 x0 x0))) = x0))
  have e325 : ∀ (x0 x1 : M), (i1 (i2 (i1 (d4 x0 x1)) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (i2 (i1 (d4 x0 x1)) h))) (e242 x0 x1).symm) : (i1 (i2 (i1 (d4 x0 x1)) x0)) = (i1 (i2 (i1 (d4 x0 x1)) (d3 (d4 x0 x1) x1)))).trans ((e302 (d4 x0 x1) x1) : (i1 (i2 (i1 (d4 x0 x1)) (d3 (d4 x0 x1) x1))) = x1))
  have e334 : ∀ (x0 : M), (op x0 x0) = (d5 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e311 x0).symm) : (op x0 x0) = (op x0 (i1 (d5 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d5 x0)))) (e311 x0).symm) : (op x0 (i1 (d5 x0))) = (op (i1 (d5 x0)) (i1 (d5 x0))))).trans ((e11 (d5 x0)) : (op (i1 (d5 x0)) (i1 (d5 x0))) = (d5 x0)))
  have e339 : ∀ (x0 x1 x2 : M), (d2 x0 (d5 x1) x2) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e69 x0 (d5 x1) x2).symm : (d2 x0 (d5 x1) x2) = (d1 x0 (i1 (d5 x1)) x2)).trans ((congrArg (fun (h : M) => (d1 x0 h x2)) (e311 x1)) : (d1 x0 (i1 (d5 x1)) x2) = (d1 x0 x1 x2)))
  have e346 : ∀ (x0 x1 : M), (op (d5 x0) x1) = (i1 (d4 x1 x0)) := fun x0 x1 => (((e280 x1 (d5 x0)).symm : (op (d5 x0) x1) = (i1 (d4 x1 (i1 (d5 x0))))).trans ((congrArg (fun (h : M) => (i1 (d4 x1 h))) (e311 x0)) : (i1 (d4 x1 (i1 (d5 x0)))) = (i1 (d4 x1 x0))))
  have e382 : ∀ (x0 x1 x2 : M), (i4 (op (i1 (d4 x0 x1)) (op x2 x0)) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op (i1 (d4 x0 x1)) (op x2 x0)) h x2)) (e325 x0 x1).symm) : (i4 (op (i1 (d4 x0 x1)) (op x2 x0)) x1 x2) = (i4 (op (i1 (d4 x0 x1)) (op x2 x0)) (i1 (i2 (i1 (d4 x0 x1)) x0)) x2)).trans ((e61 (i1 (d4 x0 x1)) x2 x0) : (i4 (op (i1 (d4 x0 x1)) (op x2 x0)) (i1 (i2 (i1 (d4 x0 x1)) x0)) x2) = x0))
  have e469 : ∀ (x0 x1 x2 : M), (op (i1 (d4 x0 x1)) x2) = (d1 x0 x1 (i2 x2 x0)) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x2)) (e346 x1 x0).symm) : (op (i1 (d4 x0 x1)) x2) = (op (op (d5 x1) x0) x2)).trans ((e76 x0 (d5 x1) x2).symm : (op (op (d5 x1) x0) x2) = (d2 x0 (d5 x1) (i2 x2 x0)))).trans ((e339 x0 x1 (i2 x2 x0)) : (d2 x0 (d5 x1) (i2 x2 x0)) = (d1 x0 x1 (i2 x2 x0))))
  have e632 : ∀ (x0 x1 x2 : M), (op (i1 (d4 x0 x1)) (op x2 x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e34 (op (i1 (d4 x0 x1)) (op x2 x0)) x1 x2).symm : (op (i1 (d4 x0 x1)) (op x2 x0)) = (d1 (i4 (op (i1 (d4 x0 x1)) (op x2 x0)) x1 x2) x1 x2)).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e382 x0 x1 x2)) : (d1 (i4 (op (i1 (d4 x0 x1)) (op x2 x0)) x1 x2) x1 x2) = (d1 x0 x1 x2)))
  have e661 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i2 (i3 x2 (i1 (d4 x0 x1))) x0)) = x2 := fun x0 x1 x2 => (((e469 x0 x1 (i3 x2 (i1 (d4 x0 x1)))).symm : (d1 x0 x1 (i2 (i3 x2 (i1 (d4 x0 x1))) x0)) = (op (i1 (d4 x0 x1)) (i3 x2 (i1 (d4 x0 x1))))).trans ((e15 (i1 (d4 x0 x1)) x2) : (op (i1 (d4 x0 x1)) (i3 x2 (i1 (d4 x0 x1)))) = x2))
  obtain ⟨d6, e821⟩ : ∃ d6 : M → M → M → M, ∀ (x0 x1 x2 : M), (d6 x0 x1 x2) = (i2 (i3 x0 (i1 (d4 x1 x2))) x1) := ⟨fun x0 x1 x2 => (i2 (i3 x0 (i1 (d4 x1 x2))) x1), fun x0 x1 x2 => rfl⟩
  have e823 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d6 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 x1 h)) (e821 x2 x0 x1)) : (d1 x0 x1 (d6 x2 x0 x1)) = (d1 x0 x1 (i2 (i3 x2 (i1 (d4 x0 x1))) x0))).trans ((e661 x0 x1 x2) : (d1 x0 x1 (i2 (i3 x2 (i1 (d4 x0 x1))) x0)) = x2))
  have e11978 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (d1 x0 x1 x2)))) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (e632 x0 x1 x2).symm) : (op x0 (op x0 (op x0 (d1 x0 x1 x2)))) = (op x0 (op x0 (op x0 (op (i1 (d4 x0 x1)) (op x2 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op h (op x2 x0)))))) (e346 x1 x0).symm) : (op x0 (op x0 (op x0 (op (i1 (d4 x0 x1)) (op x2 x0))))) = (op x0 (op x0 (op x0 (op (op (d5 x1) x0) (op x2 x0))))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op h x0) (op x2 x0)))))) (e334 x1).symm) : (op x0 (op x0 (op x0 (op (op (d5 x1) x0) (op x2 x0))))) = (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))))).trans ((e10 x0 x1 x2) : (op x0 (op x0 (op x0 (op (op (op x1 x1) x0) (op x2 x0))))) = x1))
  have e11996 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (e823 x0 x2 x1).symm) : (op x0 (op x0 (op x0 x1))) = (op x0 (op x0 (op x0 (d1 x0 x2 (d6 x1 x0 x2)))))).trans ((e11978 x0 x2 (d6 x1 x0 x2)) : (op x0 (op x0 (op x0 (d1 x0 x2 (d6 x1 x0 x2))))) = x2))
  intro ua ub
  exact (e11996 ua ua ua).symm.trans (e11996 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x0) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
