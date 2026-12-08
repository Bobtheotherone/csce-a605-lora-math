import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x2))) (op x0 (op x0 x2))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x2))) (op x0 (op x0 x2))) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op (op c900 (op c900 (op c910 c910))) (op c900 (op c900 c910))) c910)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op c900 (op c910 c910))) h) c910)) s2_4) : (op (op (op c900 (op c900 (op c910 c910))) (op c900 (op c900 c910))) c910) = (op (op (op c900 (op c900 (op c910 c910))) (op c901 (op c901 c910))) c910))).trans ((s2_3 c900 c910 c901) : (op (op (op c900 (op c900 (op c910 c910))) (op c901 (op c901 c910))) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x1 x2))) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 (op x1 x2))) x2)) (s4_6 x0 (op x2 x2)).symm) : (op (op x0 (op x1 (op x1 x2))) x2) = (op (op (op (i1 x0 (op x2 x2)) (op (i1 x0 (op x2 x2)) (op x2 x2))) (op x1 (op x1 x2))) x2)).trans ((s4_5 (i1 x0 (op x2 x2)) x2 x1) : (op (op (op (i1 x0 (op x2 x2)) (op (i1 x0 (op x2 x2)) (op x2 x2))) (op x1 (op x1 x2))) x2) = x1))
    have s4_23 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s4_12 x0 x0 (op x2 (op x2 x1))).symm) : (op x0 x1) = (op (op (op x0 (op x0 (op x0 (op x2 (op x2 x1))))) (op x2 (op x2 x1))) x1)).trans ((s4_12 (op x0 (op x0 (op x0 (op x2 (op x2 x1))))) x2 x1) : (op (op (op x0 (op x0 (op x0 (op x2 (op x2 x1))))) (op x2 (op x2 x1))) x1) = x2))
    exact (((s4_23 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_23 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x1)) x1) x0 (e4 x1 (op x0 (op x1 x1)))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 (op c900 c900)) = (op c910 (op c901 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s6_22 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x1 x2))) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 (op x1 x2))) x2)) (s6_8 x0 (op x2 x2)).symm) : (op (op x0 (op x1 (op x1 x2))) x2) = (op (op (op (i1 x0 (op x2 x2)) (op (i1 x0 (op x2 x2)) (op x2 x2))) (op x1 (op x1 x2))) x2)).trans ((s6_7 (i1 x0 (op x2 x2)) x2 x1) : (op (op (op (i1 x0 (op x2 x2)) (op (i1 x0 (op x2 x2)) (op x2 x2))) (op x1 (op x1 x2))) x2) = x1))
    have s6_35 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s6_22 x0 x0 (op x2 (op x2 x1))).symm) : (op x0 x1) = (op (op (op x0 (op x0 (op x0 (op x2 (op x2 x1))))) (op x2 (op x2 x1))) x1)).trans ((s6_22 (op x0 (op x0 (op x0 (op x2 (op x2 x1))))) x2 x1) : (op (op (op x0 (op x0 (op x0 (op x2 (op x2 x1))))) (op x2 (op x2 x1))) x1) = x2))
    exact (((s6_35 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_35 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (op (i3 x2 x1) (i3 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x0 x0))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x0 x0))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x1 (op x0 x0)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x1 (op x0 x0)) x1) x0 (e6 x1 (op x1 (op x0 x0)))
  have j8 : ∀ (c910 c900 c901 : M), (op c910 (op c910 c900)) = (op c910 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
    have s8_34 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 (op x1 x2))) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 (op x1 x2))) x2)) (s8_10 x0 (op x2 x2)).symm) : (op (op x0 (op x1 (op x1 x2))) x2) = (op (op (op (i1 x0 (op x2 x2)) (op (i1 x0 (op x2 x2)) (op x2 x2))) (op x1 (op x1 x2))) x2)).trans ((s8_9 (i1 x0 (op x2 x2)) x2 x1) : (op (op (op (i1 x0 (op x2 x2)) (op (i1 x0 (op x2 x2)) (op x2 x2))) (op x1 (op x1 x2))) x2) = x1))
    have s8_53 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s8_34 x0 x0 (op x2 (op x2 x1))).symm) : (op x0 x1) = (op (op (op x0 (op x0 (op x0 (op x2 (op x2 x1))))) (op x2 (op x2 x1))) x1)).trans ((s8_34 (op x0 (op x0 (op x0 (op x2 (op x2 x1))))) x2 x1) : (op (op (op x0 (op x0 (op x0 (op x2 (op x2 x1))))) (op x2 (op x2 x1))) x1) = x2))
    exact (((s8_53 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s8_53 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op x1 (op x1 (i4 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x1 x0))) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x1 x0))) (fun a b h => j8 x1 a b h) x2)⟩
  have e10 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e12 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 x1)) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x1)) x1) = x0)
  have e16 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op x0 (op x1 x1)) x0) = x1)
  have e17 : ∀ (x0 x1 : M), (op x0 (op x0 (i4 x1 x0))) = x1 := fun x0 x1 => ((e8 x0 x1) : (op x0 (op x0 (i4 x1 x0))) = x1)
  have e24 : ∀ (x0 x2 : M), (op (i3 (op x0 x2) x0) (i3 (op x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 (op x0 h) x0)) (fun (h : M) => ⟨(op h h), (e16 x0 h)⟩) (op (i3 (op x0 x2) x0) (i3 (op x0 x2) x0)) x2 (e16 x0 (i3 (op x0 x2) x0))
  have e25 : ∀ (x0 x1 : M), (op (i3 (op x0 x1) x0) (i3 (op x0 x1) x0)) = x1 := fun x0 x1 => ((e24 x0 x1) : (op (i3 (op x0 x1) x0) (i3 (op x0 x1) x0)) = x1)
  have e26 : ∀ (x0 x1 : M), (i3 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i2 x0 x1))) (e13 x0 x1).symm) : (i3 x0 (i2 x0 x1)) = (i3 (op (i2 x0 x1) (op x1 x1)) (i2 x0 x1))).trans ((e16 (i2 x0 x1) x1) : (i3 (op (i2 x0 x1) (op x1 x1)) (i2 x0 x1)) = x1))
  have e27 : ∀ (x0 x2 : M), (i2 x0 (i3 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i3 x0 h)) (fun (h : M) => ⟨(i2 x0 h), (e26 x0 h)⟩) (i2 x0 (i3 x0 x2)) x2 (e26 x0 (i3 x0 x2))
  have e28 : ∀ (x0 x1 : M), (i2 x0 (i3 x0 x1)) = x1 := fun x0 x1 => ((e27 x0 x1) : (i2 x0 (i3 x0 x1)) = x1)
  have e30 : ∀ (x0 x2 : M), (op x0 (i4 (op x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (i4 h x0)), (e17 x0 h)⟩) (op x0 (i4 (op x0 x2) x0)) x2 (e17 x0 (op x0 x2))
  have e31 : ∀ (x0 x1 : M), (op x0 (i4 (op x0 x1) x0)) = x1 := fun x0 x1 => ((e30 x0 x1) : (op x0 (i4 (op x0 x1) x0)) = x1)
  have e33 : ∀ (x0 x1 : M), (i1 x0 (i4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (i4 x0 x1))) (e17 x1 x0).symm) : (i1 x0 (i4 x0 x1)) = (i1 (op x1 (op x1 (i4 x0 x1))) (i4 x0 x1))).trans ((e12 x1 (i4 x0 x1)) : (i1 (op x1 (op x1 (i4 x0 x1))) (i4 x0 x1)) = x1))
  have e38 : ∀ (x0 x1 : M), (op x0 (i4 x1 x0)) = (i4 (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (i4 h x0))) (e31 x0 x1).symm) : (op x0 (i4 x1 x0)) = (op x0 (i4 (op x0 (i4 (op x0 x1) x0)) x0))).trans ((e31 x0 (i4 (op x0 x1) x0)) : (op x0 (i4 (op x0 (i4 (op x0 x1) x0)) x0)) = (i4 (op x0 x1) x0)))
  have e44 : ∀ (x0 x1 x2 : M), (op (i2 x0 (i3 (op x1 x2) x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 (i3 (op x1 x2) x1)) h)) (e25 x1 x2).symm) : (op (i2 x0 (i3 (op x1 x2) x1)) x2) = (op (i2 x0 (i3 (op x1 x2) x1)) (op (i3 (op x1 x2) x1) (i3 (op x1 x2) x1)))).trans ((e13 x0 (i3 (op x1 x2) x1)) : (op (i2 x0 (i3 (op x1 x2) x1)) (op (i3 (op x1 x2) x1) (i3 (op x1 x2) x1))) = x0))
  have e45 : ∀ (x0 x1 x2 : M), (i2 (op x0 x1) (i3 (op x2 x1) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 h) (i3 (op x2 x1) x2))) (e25 x2 x1).symm) : (i2 (op x0 x1) (i3 (op x2 x1) x2)) = (i2 (op x0 (op (i3 (op x2 x1) x2) (i3 (op x2 x1) x2))) (i3 (op x2 x1) x2))).trans ((e14 x0 (i3 (op x2 x1) x2)) : (i2 (op x0 (op (i3 (op x2 x1) x2) (i3 (op x2 x1) x2))) (i3 (op x2 x1) x2)) = x0))
  have e61 : ∀ (x1 x2 x3 : M), (i2 (op x3 x2) (i3 (op x1 x2) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(i2 h (i3 (op x1 x2) x1)), (e44 h x1 x2)⟩) (i2 (op x3 x2) (i3 (op x1 x2) x1)) x3 (e44 (op x3 x2) x1 x2)
  obtain ⟨d1, e62⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i2 x0 (i3 (op x0 x1) x0)) := ⟨fun x0 x1 => (i2 x0 (i3 (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e63 : ∀ (x0 x1 : M), (i2 x0 (i3 (op x0 x1) x0)) = (d1 x0 x1) := fun x0 x1 => ((e62 x0 x1).symm : (i2 x0 (i3 (op x0 x1) x0)) = (d1 x0 x1))
  have e64 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e62 x0 x1)) : (op (d1 x0 x1) x1) = (op (i2 x0 (i3 (op x0 x1) x0)) x1)).trans ((e44 x0 x0 x1) : (op (i2 x0 (i3 (op x0 x1) x0)) x1) = x0))
  have e65 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e62 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (i2 (op x0 x1) (i3 (op (op x0 x1) x1) (op x0 x1)))).trans ((e61 (op x0 x1) x1 x0) : (i2 (op x0 x1) (i3 (op (op x0 x1) x1) (op x0 x1))) = x0))
  have e77 : ∀ (x0 x1 x2 : M), (op (i2 x0 (i3 x1 (d1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 (i3 h (d1 x1 x2))) x2)) (e64 x1 x2).symm) : (op (i2 x0 (i3 x1 (d1 x1 x2))) x2) = (op (i2 x0 (i3 (op (d1 x1 x2) x2) (d1 x1 x2))) x2)).trans ((e44 x0 (d1 x1 x2) x2) : (op (i2 x0 (i3 (op (d1 x1 x2) x2) (d1 x1 x2))) x2) = x0))
  have e80 : ∀ (x0 x1 : M), (d1 x0 (op (i1 x0 x1) x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (i1 x0 x1) x1))) (e11 x0 x1).symm) : (d1 x0 (op (i1 x0 x1) x1)) = (d1 (op (i1 x0 x1) (op (i1 x0 x1) x1)) (op (i1 x0 x1) x1))).trans ((e65 (i1 x0 x1) (op (i1 x0 x1) x1)) : (d1 (op (i1 x0 x1) (op (i1 x0 x1) x1)) (op (i1 x0 x1) x1)) = (i1 x0 x1)))
  have e85 : ∀ (x0 x1 : M), (i3 (op x0 x1) x0) = (i3 x0 (d1 x0 x1)) := fun x0 x1 => (((e26 x0 (i3 (op x0 x1) x0)).symm : (i3 (op x0 x1) x0) = (i3 x0 (i2 x0 (i3 (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e63 x0 x1)) : (i3 x0 (i2 x0 (i3 (op x0 x1) x0))) = (i3 x0 (d1 x0 x1))))
  have e100 : ∀ (x0 x1 x2 : M), (i2 (op x0 x1) (i3 x2 (d1 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 x1) (i3 h (d1 x2 x1)))) (e64 x2 x1).symm) : (i2 (op x0 x1) (i3 x2 (d1 x2 x1))) = (i2 (op x0 x1) (i3 (op (d1 x2 x1) x1) (d1 x2 x1)))).trans ((e45 x0 x1 (d1 x2 x1)) : (i2 (op x0 x1) (i3 (op (d1 x2 x1) x1) (d1 x2 x1))) = x0))
  have e115 : ∀ (x0 x1 x2 : M), (i2 x0 (i3 x1 (d1 x1 x2))) = (d1 x0 x2) := fun x0 x1 x2 => (((e65 (i2 x0 (i3 x1 (d1 x1 x2))) x2).symm : (i2 x0 (i3 x1 (d1 x1 x2))) = (d1 (op (i2 x0 (i3 x1 (d1 x1 x2))) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e77 x0 x1 x2)) : (d1 (op (i2 x0 (i3 x1 (d1 x1 x2))) x2) x2) = (d1 x0 x2)))
  have e118 : ∀ (x0 x1 : M), (d1 x0 (i4 (op x1 x0) x1)) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (d1 x0 h)) (e38 x1 x0).symm) : (d1 x0 (i4 (op x1 x0) x1)) = (d1 x0 (op x1 (i4 x0 x1)))).trans ((congrArg (fun (h : M) => (d1 x0 (op h (i4 x0 x1)))) (e33 x0 x1).symm) : (d1 x0 (op x1 (i4 x0 x1))) = (d1 x0 (op (i1 x0 (i4 x0 x1)) (i4 x0 x1))))).trans ((e80 x0 (i4 x0 x1)) : (d1 x0 (op (i1 x0 (i4 x0 x1)) (i4 x0 x1))) = (i1 x0 (i4 x0 x1)))).trans ((e33 x0 x1) : (i1 x0 (i4 x0 x1)) = x1))
  have e155 : ∀ (x0 x1 x2 : M), (i2 (op x0 (i4 (op x1 x2) x1)) (i3 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op x0 (i4 (op x1 x2) x1)) (i3 x2 h))) (e118 x2 x1).symm) : (i2 (op x0 (i4 (op x1 x2) x1)) (i3 x2 x1)) = (i2 (op x0 (i4 (op x1 x2) x1)) (i3 x2 (d1 x2 (i4 (op x1 x2) x1))))).trans ((e100 x0 (i4 (op x1 x2) x1) x2) : (i2 (op x0 (i4 (op x1 x2) x1)) (i3 x2 (d1 x2 (i4 (op x1 x2) x1)))) = x0))
  have e206 : ∀ (x1 x2 x3 : M), (op (i2 x3 (i3 x2 x1)) (i4 (op x1 x2) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i2 h (i3 x2 x1))) (fun (h : M) => ⟨(op h (i4 (op x1 x2) x1)), (e155 h x1 x2)⟩) (op (i2 x3 (i3 x2 x1)) (i4 (op x1 x2) x1)) x3 (e155 (i2 x3 (i3 x2 x1)) x1 x2)
  obtain ⟨d2, e207⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op x0 (i4 (op x1 x2) x1)) := ⟨fun x0 x1 x2 => (op x0 (i4 (op x1 x2) x1)), fun x0 x1 x2 => rfl⟩
  have e209 : ∀ (x0 x1 x2 : M), (i2 (d2 x0 x1 x2) (i3 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (i3 x2 x1))) (e207 x0 x1 x2)) : (i2 (d2 x0 x1 x2) (i3 x2 x1)) = (i2 (op x0 (i4 (op x1 x2) x1)) (i3 x2 x1))).trans ((e155 x0 x1 x2) : (i2 (op x0 (i4 (op x1 x2) x1)) (i3 x2 x1)) = x0))
  have e210 : ∀ (x0 x1 x2 : M), (d2 (i2 x0 (i3 x1 x2)) x2 x1) = x0 := fun x0 x1 x2 => (((e207 (i2 x0 (i3 x1 x2)) x2 x1) : (d2 (i2 x0 (i3 x1 x2)) x2 x1) = (op (i2 x0 (i3 x1 x2)) (i4 (op x2 x1) x2))).trans ((e206 x2 x1 x0) : (op (i2 x0 (i3 x1 x2)) (i4 (op x2 x1) x2)) = x0))
  have e217 : ∀ (x0 x1 x2 : M), (i2 (d2 x0 (i2 x1 x2) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (d2 x0 (i2 x1 x2) x1) h)) (e26 x1 x2).symm) : (i2 (d2 x0 (i2 x1 x2) x1) x2) = (i2 (d2 x0 (i2 x1 x2) x1) (i3 x1 (i2 x1 x2)))).trans ((e209 x0 (i2 x1 x2) x1) : (i2 (d2 x0 (i2 x1 x2) x1) (i3 x1 (i2 x1 x2))) = x0))
  have e219 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1 (op x1 x2)) x2) = x0 := fun x0 x1 x2 => ((((e115 (d2 x0 x1 (op x1 x2)) x1 x2).symm : (d1 (d2 x0 x1 (op x1 x2)) x2) = (i2 (d2 x0 x1 (op x1 x2)) (i3 x1 (d1 x1 x2)))).trans ((congrArg (fun (h : M) => (i2 (d2 x0 x1 (op x1 x2)) h)) (e85 x1 x2).symm) : (i2 (d2 x0 x1 (op x1 x2)) (i3 x1 (d1 x1 x2))) = (i2 (d2 x0 x1 (op x1 x2)) (i3 (op x1 x2) x1)))).trans ((e209 x0 x1 (op x1 x2)) : (i2 (d2 x0 x1 (op x1 x2)) (i3 (op x1 x2) x1)) = x0))
  have e227 : ∀ (x0 x1 : M), (d2 x0 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0 x1)) (e28 x1 x0).symm) : (d2 x0 x0 x1) = (d2 (i2 x1 (i3 x1 x0)) x0 x1)).trans ((e210 x1 x1 x0) : (d2 (i2 x1 (i3 x1 x0)) x0 x1) = x1))
  obtain ⟨d3, e258⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 x0 (i2 x0 x1) x0) := ⟨fun x0 x1 => (d2 x0 (i2 x0 x1) x0), fun x0 x1 => rfl⟩
  have e260 : ∀ (x0 x1 : M), (i2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e258 x0 x1)) : (i2 (d3 x0 x1) x1) = (i2 (d2 x0 (i2 x0 x1) x0) x1)).trans ((e217 x0 x0 x1) : (i2 (d2 x0 (i2 x0 x1) x0) x1) = x0))
  have e271 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e260 x0 x1).symm) : (op x0 (op x1 x1)) = (op (i2 (d3 x0 x1) x1) (op x1 x1))).trans ((e13 (d3 x0 x1) x1) : (op (i2 (d3 x0 x1) x1) (op x1 x1)) = (d3 x0 x1)))
  have e316 : ∀ (x1 x2 x3 : M), (d2 (d1 x3 x2) x1 (op x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(d2 h x1 (op x1 x2)), (e219 h x1 x2)⟩) (d2 (d1 x3 x2) x1 (op x1 x2)) x3 (e219 (d1 x3 x2) x1 x2)
  obtain ⟨d4, e317⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d2 x0 x0 (op x0 x1)) := ⟨fun x0 x1 => (d2 x0 x0 (op x0 x1)), fun x0 x1 => rfl⟩
  have e318 : ∀ (x0 x1 : M), (op x0 x1) = (d4 x0 x1) := fun x0 x1 => (((e227 x0 (op x0 x1)).symm : (op x0 x1) = (d2 x0 x0 (op x0 x1))).trans ((e317 x0 x1).symm : (d2 x0 x0 (op x0 x1)) = (d4 x0 x1)))
  have e320 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e317 (d1 x0 x1) x1) : (d4 (d1 x0 x1) x1) = (d2 (d1 x0 x1) (d1 x0 x1) (op (d1 x0 x1) x1))).trans ((e316 (d1 x0 x1) x1 x0) : (d2 (d1 x0 x1) (d1 x0 x1) (op (d1 x0 x1) x1)) = x0))
  have e347 : ∀ (x0 x1 : M), (i1 (d4 x0 (d4 x0 x1)) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 h x1)) (e318 x0 (d4 x0 x1)).symm) : (i1 (d4 x0 (d4 x0 x1)) x1) = (i1 (op x0 (d4 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (i1 (op x0 h) x1)) (e318 x0 x1).symm) : (i1 (op x0 (d4 x0 x1)) x1) = (i1 (op x0 (op x0 x1)) x1))).trans ((e12 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0))
  have e348 : ∀ (x1 x2 : M), (d4 (i1 x2 x1) (d4 (i1 x2 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(d4 h (d4 h x1)), (e347 h x1)⟩) (d4 (i1 x2 x1) (d4 (i1 x2 x1) x1)) x2 (e347 (i1 x2 x1) x1)
  have e349 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) (d4 (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e348 x1 x0) : (d4 (i1 x0 x1) (d4 (i1 x0 x1) x1)) = x0)
  have e352 : ∀ (x0 x1 : M), (d4 x0 (d4 x0 (i4 x1 x0))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 x0 (d4 h (i4 x1 x0)))) (e33 x1 x0).symm) : (d4 x0 (d4 x0 (i4 x1 x0))) = (d4 x0 (d4 (i1 x1 (i4 x1 x0)) (i4 x1 x0)))).trans ((congrArg (fun (h : M) => (d4 h (d4 (i1 x1 (i4 x1 x0)) (i4 x1 x0)))) (e33 x1 x0).symm) : (d4 x0 (d4 (i1 x1 (i4 x1 x0)) (i4 x1 x0))) = (d4 (i1 x1 (i4 x1 x0)) (d4 (i1 x1 (i4 x1 x0)) (i4 x1 x0))))).trans ((e349 x1 (i4 x1 x0)) : (d4 (i1 x1 (i4 x1 x0)) (d4 (i1 x1 (i4 x1 x0)) (i4 x1 x0))) = x1))
  have e361 : ∀ (x0 x1 : M), (d4 x0 (d4 x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((((e318 x0 (d4 x1 x1)).symm : (d4 x0 (d4 x1 x1)) = (op x0 (d4 x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e318 x1 x1).symm) : (op x0 (d4 x1 x1)) = (op x0 (op x1 x1)))).trans ((e271 x0 x1) : (op x0 (op x1 x1)) = (d3 x0 x1)))
  have e390 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1 (d4 x1 x2)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 x1 h) x2)) (e318 x1 x2).symm) : (d1 (d2 x0 x1 (d4 x1 x2)) x2) = (d1 (d2 x0 x1 (op x1 x2)) x2)).trans ((e219 x0 x1 x2) : (d1 (d2 x0 x1 (op x1 x2)) x2) = x0))
  have e391 : ∀ (x1 x2 x3 : M), (d2 (d1 x3 x2) x1 (d4 x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x2)) (fun (h : M) => ⟨(d2 h x1 (d4 x1 x2)), (e390 h x1 x2)⟩) (d2 (d1 x3 x2) x1 (d4 x1 x2)) x3 (e390 (d1 x3 x2) x1 x2)
  have e392 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1) x2 (d4 x2 x1)) = x0 := fun x0 x1 x2 => ((e391 x2 x1 x0) : (d2 (d1 x0 x1) x2 (d4 x2 x1)) = x0)
  have e394 : ∀ (x0 x1 x2 : M), (d2 x0 x1 (d4 x1 x2)) = (d4 x0 x2) := fun x0 x1 x2 => (((e320 (d2 x0 x1 (d4 x1 x2)) x2).symm : (d2 x0 x1 (d4 x1 x2)) = (d4 (d1 (d2 x0 x1 (d4 x1 x2)) x2) x2)).trans ((congrArg (fun (h : M) => (d4 h x2)) (e390 x0 x1 x2)) : (d4 (d1 (d2 x0 x1 (d4 x1 x2)) x2) x2) = (d4 x0 x2)))
  have e404 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (d4 x1 (i4 x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d1 x0 (d4 x1 (i4 x2 x1))) x1 h)) (e352 x1 x2).symm) : (d2 (d1 x0 (d4 x1 (i4 x2 x1))) x1 x2) = (d2 (d1 x0 (d4 x1 (i4 x2 x1))) x1 (d4 x1 (d4 x1 (i4 x2 x1))))).trans ((e392 x0 (d4 x1 (i4 x2 x1)) x1) : (d2 (d1 x0 (d4 x1 (i4 x2 x1))) x1 (d4 x1 (d4 x1 (i4 x2 x1)))) = x0))
  have e541 : ∀ (x1 x2 x3 : M), (d1 (d2 x3 x1 x2) (d4 x1 (i4 x2 x1))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x1 x2)) (fun (h : M) => ⟨(d1 h (d4 x1 (i4 x2 x1))), (e404 h x1 x2)⟩) (d1 (d2 x3 x1 x2) (d4 x1 (i4 x2 x1))) x3 (e404 (d2 x3 x1 x2) x1 x2)
  obtain ⟨d5, e542⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (d1 x0 (d4 x1 (i4 x2 x1))) := ⟨fun x0 x1 x2 => (d1 x0 (d4 x1 (i4 x2 x1))), fun x0 x1 x2 => rfl⟩
  have e544 : ∀ (x0 x1 x2 : M), (d2 (d5 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e542 x0 x1 x2)) : (d2 (d5 x0 x1 x2) x1 x2) = (d2 (d1 x0 (d4 x1 (i4 x2 x1))) x1 x2)).trans ((e404 x0 x1 x2) : (d2 (d1 x0 (d4 x1 (i4 x2 x1))) x1 x2) = x0))
  have e545 : ∀ (x0 x1 x2 : M), (d5 (d2 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((e542 (d2 x0 x1 x2) x1 x2) : (d5 (d2 x0 x1 x2) x1 x2) = (d1 (d2 x0 x1 x2) (d4 x1 (i4 x2 x1)))).trans ((e541 x1 x2 x0) : (d1 (d2 x0 x1 x2) (d4 x1 (i4 x2 x1))) = x0))
  have e554 : ∀ (x0 x1 x2 : M), (d4 (d5 x0 x1 (d4 x1 x2)) x2) = x0 := fun x0 x1 x2 => (((e394 (d5 x0 x1 (d4 x1 x2)) x1 x2).symm : (d4 (d5 x0 x1 (d4 x1 x2)) x2) = (d2 (d5 x0 x1 (d4 x1 x2)) x1 (d4 x1 x2))).trans ((e544 x0 x1 (d4 x1 x2)) : (d2 (d5 x0 x1 (d4 x1 x2)) x1 (d4 x1 x2)) = x0))
  have e558 : ∀ (x0 x1 : M), (d5 x0 x1 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h x1 x0)) (e227 x1 x0).symm) : (d5 x0 x1 x0) = (d5 (d2 x1 x1 x0) x1 x0)).trans ((e545 x1 x1 x0) : (d5 (d2 x1 x1 x0) x1 x0) = x1))
  have e561 : ∀ (x0 x1 x2 : M), (d5 (d4 x0 x1) x2 (d4 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x2 (d4 x2 x1))) (e394 x0 x2 x1).symm) : (d5 (d4 x0 x1) x2 (d4 x2 x1)) = (d5 (d2 x0 x2 (d4 x2 x1)) x2 (d4 x2 x1))).trans ((e545 x0 x2 (d4 x2 x1)) : (d5 (d2 x0 x2 (d4 x2 x1)) x2 (d4 x2 x1)) = x0))
  obtain ⟨d7, e636⟩ : ∃ d7 : M → M → M, ∀ (x0 x1 : M), (d7 x0 x1) = (d5 x0 x0 (d4 x0 x1)) := ⟨fun x0 x1 => (d5 x0 x0 (d4 x0 x1)), fun x0 x1 => rfl⟩
  have e638 : ∀ (x0 x1 : M), (d4 (d7 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e636 x0 x1)) : (d4 (d7 x0 x1) x1) = (d4 (d5 x0 x0 (d4 x0 x1)) x1)).trans ((e554 x0 x0 x1) : (d4 (d5 x0 x0 (d4 x0 x1)) x1) = x0))
  have e703 : ∀ (x0 x1 x2 : M), (d5 (d4 x0 (d4 (i1 x1 x2) x2)) (i1 x1 x2) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 (d4 x0 (d4 (i1 x1 x2) x2)) (i1 x1 x2) h)) (e349 x1 x2).symm) : (d5 (d4 x0 (d4 (i1 x1 x2) x2)) (i1 x1 x2) x1) = (d5 (d4 x0 (d4 (i1 x1 x2) x2)) (i1 x1 x2) (d4 (i1 x1 x2) (d4 (i1 x1 x2) x2)))).trans ((e561 x0 (d4 (i1 x1 x2) x2) (i1 x1 x2)) : (d5 (d4 x0 (d4 (i1 x1 x2) x2)) (i1 x1 x2) (d4 (i1 x1 x2) (d4 (i1 x1 x2) x2))) = x0))
  have e1674 : ∀ (x1 x2 x3 : M), (d4 (d5 x3 (i1 x1 x2) x1) (d4 (i1 x1 x2) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d5 h (i1 x1 x2) x1)) (fun (h : M) => ⟨(d4 h (d4 (i1 x1 x2) x2)), (e703 h x1 x2)⟩) (d4 (d5 x3 (i1 x1 x2) x1) (d4 (i1 x1 x2) x2)) x3 (e703 (d5 x3 (i1 x1 x2) x1) x1 x2)
  obtain ⟨d10, e1675⟩ : ∃ d10 : M → M → M → M, ∀ (x0 x1 x2 : M), (d10 x0 x1 x2) = (d4 x0 (d4 (i1 x1 x2) x2)) := ⟨fun x0 x1 x2 => (d4 x0 (d4 (i1 x1 x2) x2)), fun x0 x1 x2 => rfl⟩
  have e1676 : ∀ (x0 x1 x2 : M), (d4 x0 (d4 (i1 x1 x2) x2)) = (d10 x0 x1 x2) := fun x0 x1 x2 => ((e1675 x0 x1 x2).symm : (d4 x0 (d4 (i1 x1 x2) x2)) = (d10 x0 x1 x2))
  have e1678 : ∀ (x0 x1 x2 : M), (d10 (d5 x0 (i1 x1 x2) x1) x1 x2) = x0 := fun x0 x1 x2 => (((e1675 (d5 x0 (i1 x1 x2) x1) x1 x2) : (d10 (d5 x0 (i1 x1 x2) x1) x1 x2) = (d4 (d5 x0 (i1 x1 x2) x1) (d4 (i1 x1 x2) x2))).trans ((e1674 x1 x2 x0) : (d4 (d5 x0 (i1 x1 x2) x1) (d4 (i1 x1 x2) x2)) = x0))
  have e1711 : ∀ (x0 x1 : M), (d10 (i1 x0 x1) x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d10 h x0 x1)) (e558 x0 (i1 x0 x1)).symm) : (d10 (i1 x0 x1) x0 x1) = (d10 (d5 x0 (i1 x0 x1) x0) x0 x1)).trans ((e1678 x0 x0 x1) : (d10 (d5 x0 (i1 x0 x1) x0) x0 x1) = x0))
  have e1722 : ∀ (x0 x1 x2 : M), (d4 x0 (d3 (i1 x1 (d4 x2 x2)) x2)) = (d10 x0 x1 (d4 x2 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 x0 h)) (e361 (i1 x1 (d4 x2 x2)) x2).symm) : (d4 x0 (d3 (i1 x1 (d4 x2 x2)) x2)) = (d4 x0 (d4 (i1 x1 (d4 x2 x2)) (d4 x2 x2)))).trans ((e1676 x0 x1 (d4 x2 x2)) : (d4 x0 (d4 (i1 x1 (d4 x2 x2)) (d4 x2 x2))) = (d10 x0 x1 (d4 x2 x2))))
  have e9120 : ∀ (x0 x1 x2 : M), (d4 (d4 (d4 x0 (d3 x0 x1)) (d4 x2 (d4 x2 x1))) x1) = x2 := fun x0 x1 x2 => ((((((((((e318 (d4 (d4 x0 (d3 x0 x1)) (d4 x2 (d4 x2 x1))) x1).symm : (d4 (d4 (d4 x0 (d3 x0 x1)) (d4 x2 (d4 x2 x1))) x1) = (op (d4 (d4 x0 (d3 x0 x1)) (d4 x2 (d4 x2 x1))) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e318 (d4 x0 (d3 x0 x1)) (d4 x2 (d4 x2 x1))).symm) : (op (d4 (d4 x0 (d3 x0 x1)) (d4 x2 (d4 x2 x1))) x1) = (op (op (d4 x0 (d3 x0 x1)) (d4 x2 (d4 x2 x1))) x1))).trans ((congrArg (fun (h : M) => (op (op (d4 x0 (d3 x0 x1)) h) x1)) (e318 x2 (d4 x2 x1)).symm) : (op (op (d4 x0 (d3 x0 x1)) (d4 x2 (d4 x2 x1))) x1) = (op (op (d4 x0 (d3 x0 x1)) (op x2 (d4 x2 x1))) x1))).trans ((congrArg (fun (h : M) => (op (op (d4 x0 (d3 x0 x1)) (op x2 h)) x1)) (e318 x2 x1).symm) : (op (op (d4 x0 (d3 x0 x1)) (op x2 (d4 x2 x1))) x1) = (op (op (d4 x0 (d3 x0 x1)) (op x2 (op x2 x1))) x1))).trans ((congrArg (fun (h : M) => (op (op h (op x2 (op x2 x1))) x1)) (e318 x0 (d3 x0 x1)).symm) : (op (op (d4 x0 (d3 x0 x1)) (op x2 (op x2 x1))) x1) = (op (op (op x0 (d3 x0 x1)) (op x2 (op x2 x1))) x1))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) (op x2 (op x2 x1))) x1)) (e361 x0 x1).symm) : (op (op (op x0 (d3 x0 x1)) (op x2 (op x2 x1))) x1) = (op (op (op x0 (d4 x0 (d4 x1 x1))) (op x2 (op x2 x1))) x1))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) (op x2 (op x2 x1))) x1)) (e318 x0 (d4 x1 x1)).symm) : (op (op (op x0 (d4 x0 (d4 x1 x1))) (op x2 (op x2 x1))) x1) = (op (op (op x0 (op x0 (d4 x1 x1))) (op x2 (op x2 x1))) x1))).trans ((congrArg (fun (h : M) => (op (op (op x0 (op x0 h)) (op x2 (op x2 x1))) x1)) (e318 x1 x1).symm) : (op (op (op x0 (op x0 (d4 x1 x1))) (op x2 (op x2 x1))) x1) = (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1))).trans ((e10 x0 x1 x2) : (op (op (op x0 (op x0 (op x1 x1))) (op x2 (op x2 x1))) x1) = x2))
  have e9181 : ∀ (x0 x1 x2 : M), (d4 (d4 x0 (d4 x1 (d4 x1 x2))) x2) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d4 (d4 h (d4 x1 (d4 x1 x2))) x2)) (e1711 x0 (d4 x2 x2)).symm) : (d4 (d4 x0 (d4 x1 (d4 x1 x2))) x2) = (d4 (d4 (d10 (i1 x0 (d4 x2 x2)) x0 (d4 x2 x2)) (d4 x1 (d4 x1 x2))) x2)).trans ((congrArg (fun (h : M) => (d4 (d4 h (d4 x1 (d4 x1 x2))) x2)) (e1722 (i1 x0 (d4 x2 x2)) x0 x2).symm) : (d4 (d4 (d10 (i1 x0 (d4 x2 x2)) x0 (d4 x2 x2)) (d4 x1 (d4 x1 x2))) x2) = (d4 (d4 (d4 (i1 x0 (d4 x2 x2)) (d3 (i1 x0 (d4 x2 x2)) x2)) (d4 x1 (d4 x1 x2))) x2))).trans ((e9120 (i1 x0 (d4 x2 x2)) x2 x1) : (d4 (d4 (d4 (i1 x0 (d4 x2 x2)) (d3 (i1 x0 (d4 x2 x2)) x2)) (d4 x1 (d4 x1 x2))) x2) = x1))
  have e9212 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h x1)) (e638 x0 (d4 x2 (d4 x2 x1))).symm) : (d4 x0 x1) = (d4 (d4 (d7 x0 (d4 x2 (d4 x2 x1))) (d4 x2 (d4 x2 x1))) x1)).trans ((e9181 (d7 x0 (d4 x2 (d4 x2 x1))) x2 x1) : (d4 (d4 (d7 x0 (d4 x2 (d4 x2 x1))) (d4 x2 (d4 x2 x1))) x1) = x2))
  intro ua ub
  exact (e9212 ua ua ua).symm.trans (e9212 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 (op x2 x2))) (op x0 (op x0 x2))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
