import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2)
    have s2_4 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c900 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c900 c910) h))) s2_4) : (op c910 (op (op c900 c910) (op c900 (op c910 c910)))) = (op c910 (op (op c900 c910) (op c901 (op c910 c910)))))).trans ((s2_3 c910 c900 c901) : (op c910 (op (op c900 c910) (op c901 (op c910 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x1)) x1) x0 (e2 x1 (op x0 (op x1 x1)))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 x1)) = x0)
    have s4_8 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s4_10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) (op x0 x0))))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) (op x0 x0)))) = (i1 x2 x0)))
    have s4_15 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_10 c910 c900 c900).symm : (i1 c900 c910) = (op c910 (op (op c900 c910) c900))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_8) : (op c910 (op (op c900 c910) c900)) = (op c910 (op (op c901 c910) c901)))).trans ((s4_10 c910 c901 c901) : (op c910 (op (op c901 c910) c901)) = (i1 c901 c910)))
    have s4_19 : c900 = c901 := ((((s4_6 c900 c910).symm : c900 = (op (i1 c900 c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op h (op c910 c910))) s4_15) : (op (i1 c900 c910) (op c910 c910)) = (op (i1 c901 c910) (op c910 c910)))).trans ((s4_6 c901 c910) : (op (i1 c901 c910) (op c910 c910)) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 x1) x0) x1) x0 (e4 x1 (op (op x0 x1) x0))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 x1)) = x0)
    have s6_12 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s6_17 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s6_8 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) (op x0 x0))))).trans ((s6_7 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) (op x0 x0)))) = (i1 x2 x0)))
    have s6_27 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_17 c910 c910 c900).symm : (i1 c900 c910) = (op c910 (op (op c910 c910) c900))).trans ((congrArg (fun (h : M) => (op c910 h)) s6_12) : (op c910 (op (op c910 c910) c900)) = (op c910 (op (op c910 c910) c901)))).trans ((s6_17 c910 c910 c901) : (op c910 (op (op c910 c910) c901)) = (i1 c901 c910)))
    have s6_31 : c900 = c901 := ((((s6_8 c900 c910).symm : c900 = (op (i1 c900 c910) (op c910 c910))).trans ((congrArg (fun (h : M) => (op h (op c910 c910))) s6_27) : (op (i1 c900 c910) (op c910 c910)) = (op (i1 c901 c910) (op c910 c910)))).trans ((s6_8 c901 c910) : (op (i1 c901 c910) (op c910 c910)) = c901))
    exact (s6_31 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x1) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x1) x0) x1) x0 (e6 x1 (op (op x1 x1) x0))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 x1)) = x0)
    have s8_16 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s8_22 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s8_10 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) (op x0 x0))))).trans ((s8_9 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) (op x0 x0)))) = (i1 x2 x0)))
    have s8_37 : (i1 c900 c911) = (i1 c901 c911) := ((((s8_22 c911 c910 c900).symm : (i1 c900 c911) = (op c911 (op (op c910 c911) c900))).trans ((congrArg (fun (h : M) => (op c911 h)) s8_16) : (op c911 (op (op c910 c911) c900)) = (op c911 (op (op c910 c911) c901)))).trans ((s8_22 c911 c910 c901) : (op c911 (op (op c910 c911) c901)) = (i1 c901 c911)))
    have s8_41 : c900 = c901 := ((((s8_10 c900 c911).symm : c900 = (op (i1 c900 c911) (op c911 c911))).trans ((congrArg (fun (h : M) => (op h (op c911 c911))) s8_37) : (op (i1 c900 c911) (op c911 c911)) = (op (i1 c901 c911) (op c911 c911)))).trans ((s8_10 c901 c911) : (op (i1 c901 c911) (op c911 c911)) = c901))
    exact (s8_41 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i4 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op (op x1 x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op (op x1 x2) x0) x1 x2) x0 (e8 x1 x2 (op (op x1 x2) x0))
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 x1)) = x0)
  have e12 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x1)) x1) = x0)
  have e14 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0)
  have e15 : ∀ (x0 x1 : M), (op (op x0 x0) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 x0) (i3 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x0) x1) x0) = x1)
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i4 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e8 x0 x1 x2) : (op (op x0 x1) (i4 x2 x0 x1)) = x2)
  have e18 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e9 x2 x0 x1) : (i4 (op (op x0 x1) x2) x0 x1) = x2)
  have e27 : ∀ (x0 x1 x2 : M), (op x0 (i4 x1 (i1 x0 x2) (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i4 x1 (i1 x0 x2) (op x2 x2)))) (e11 x0 x2).symm) : (op x0 (i4 x1 (i1 x0 x2) (op x2 x2))) = (op (op (i1 x0 x2) (op x2 x2)) (i4 x1 (i1 x0 x2) (op x2 x2)))).trans ((e17 (i1 x0 x2) (op x2 x2) x1) : (op (op (i1 x0 x2) (op x2 x2)) (i4 x1 (i1 x0 x2) (op x2 x2))) = x1))
  have e30 : ∀ (x0 x1 : M), (i4 x0 x1 x1) = (i3 x0 x1) := fun x0 x1 => (((e16 x1 (i4 x0 x1 x1)).symm : (i4 x0 x1 x1) = (i3 (op (op x1 x1) (i4 x0 x1 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e17 x1 x1 x0)) : (i3 (op (op x1 x1) (i4 x0 x1 x1)) x1) = (i3 x0 x1)))
  have e40 : ∀ (x0 x2 x3 : M), (i4 (op x0 x3) (i1 x0 x2) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i4 h (i1 x0 x2) (op x2 x2)), (e27 x0 h x2)⟩) (i4 (op x0 x3) (i1 x0 x2) (op x2 x2)) x3 (e27 x0 (op x0 x3) x2)
  obtain ⟨d1, e41⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i4 x0 (i1 x1 x0) (op x0 x0)) := ⟨fun x0 x1 => (i4 x0 (i1 x1 x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e43 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e41 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (i4 x1 (i1 x0 x1) (op x1 x1)))).trans ((e27 x0 x1 x1) : (op x0 (i4 x1 (i1 x0 x1) (op x1 x1))) = x1))
  have e44 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e41 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (i4 (op x0 x1) (i1 x0 (op x0 x1)) (op (op x0 x1) (op x0 x1)))).trans ((e40 x0 (op x0 x1) x1) : (i4 (op x0 x1) (i1 x0 (op x0 x1)) (op (op x0 x1) (op x0 x1))) = x1))
  have e51 : ∀ (x0 x1 : M), (i2 (op x0 x1) (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) (d1 x0 x1))) (e43 x1 x0).symm) : (i2 (op x0 x1) (d1 x0 x1)) = (i2 (op (op x1 (d1 x0 x1)) x1) (d1 x0 x1))).trans ((e14 x1 (d1 x0 x1)) : (i2 (op (op x1 (d1 x0 x1)) x1) (d1 x0 x1)) = x1))
  have e54 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (i4 x0 x1 x2) := fun x0 x1 x2 => (((e18 x1 x2 (d1 x0 (op x1 x2))).symm : (d1 x0 (op x1 x2)) = (i4 (op (op x1 x2) (d1 x0 (op x1 x2))) x1 x2)).trans ((congrArg (fun (h : M) => (i4 h x1 x2)) (e43 (op x1 x2) x0)) : (i4 (op (op x1 x2) (d1 x0 (op x1 x2))) x1 x2) = (i4 x0 x1 x2)))
  have e57 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x1 (i1 x1 x0)) := fun x0 x1 => (((e44 (i1 x1 x0) (op x0 x0)).symm : (op x0 x0) = (d1 (op (i1 x1 x0) (op x0 x0)) (i1 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1 x0))) (e11 x1 x0)) : (d1 (op (i1 x1 x0) (op x0 x0)) (i1 x1 x0)) = (d1 x1 (i1 x1 x0))))
  have e67 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1) (d1 x2 (i1 x2 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 x1) h)) (e57 x1 x2).symm) : (op (i1 x0 x1) (d1 x2 (i1 x2 x1))) = (op (i1 x0 x1) (op x1 x1))).trans ((e11 x0 x1) : (op (i1 x0 x1) (op x1 x1)) = x0))
  have e69 : ∀ (x0 x1 x2 : M), (i1 (op x0 (d1 x1 (i1 x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op x0 h) x2)) (e57 x2 x1).symm) : (i1 (op x0 (d1 x1 (i1 x1 x2))) x2) = (i1 (op x0 (op x2 x2)) x2)).trans ((e12 x0 x2) : (i1 (op x0 (op x2 x2)) x2) = x0))
  have e71 : ∀ (x0 x1 x2 : M), (op (d1 x0 (i1 x0 x1)) (i3 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i3 x2 x1))) (e57 x1 x0).symm) : (op (d1 x0 (i1 x0 x1)) (i3 x2 x1)) = (op (op x1 x1) (i3 x2 x1))).trans ((e15 x1 x2) : (op (op x1 x1) (i3 x2 x1)) = x2))
  have e73 : ∀ (x0 x1 x2 : M), (i3 (op (d1 x0 (i1 x0 x1)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h x2) x1)) (e57 x1 x0).symm) : (i3 (op (d1 x0 (i1 x0 x1)) x2) x1) = (i3 (op (op x1 x1) x2) x1)).trans ((e16 x1 x2) : (i3 (op (op x1 x1) x2) x1) = x2))
  have e104 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x0 x1)) = (d1 x2 (i1 x2 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e67 x0 x1 x2).symm) : (d1 x0 (i1 x0 x1)) = (d1 (op (i1 x0 x1) (d1 x2 (i1 x2 x1))) (i1 x0 x1))).trans ((e44 (i1 x0 x1) (d1 x2 (i1 x2 x1))) : (d1 (op (i1 x0 x1) (d1 x2 (i1 x2 x1))) (i1 x0 x1)) = (d1 x2 (i1 x2 x1))))
  have e107 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2) (d1 x1 (i1 x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2)) (fun (h : M) => ⟨(op h (d1 x1 (i1 x1 x2))), (e69 h x1 x2)⟩) (op (i1 x3 x2) (d1 x1 (i1 x1 x2))) x3 (e69 (i1 x3 x2) x1 x2)
  obtain ⟨d2, e108⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (d1 x0 (i1 x0 x1))) := ⟨fun x0 x1 => (op x0 (d1 x0 (i1 x0 x1))), fun x0 x1 => rfl⟩
  have e110 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e108 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (op x0 (d1 x0 (i1 x0 x1))) x1)).trans ((e69 x0 x0 x1) : (i1 (op x0 (d1 x0 (i1 x0 x1))) x1) = x0))
  have e111 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e108 (i1 x0 x1) x1) : (d2 (i1 x0 x1) x1) = (op (i1 x0 x1) (d1 (i1 x0 x1) (i1 (i1 x0 x1) x1)))).trans ((e107 (i1 x0 x1) x1 x0) : (op (i1 x0 x1) (d1 (i1 x0 x1) (i1 (i1 x0 x1) x1))) = x0))
  have e117 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e110 x0 x1).symm) : (op x0 (op x1 x1)) = (op (i1 (d2 x0 x1) x1) (op x1 x1))).trans ((e11 (d2 x0 x1) x1) : (op (i1 (d2 x0 x1) x1) (op x1 x1)) = (d2 x0 x1)))
  have e140 : ∀ (x0 x1 : M), (op x0 x0) = (i3 (d2 (op x1 x1) x0) x1) := fun x0 x1 => (((e16 x1 (op x0 x0)).symm : (op x0 x0) = (i3 (op (op x1 x1) (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e117 (op x1 x1) x0)) : (i3 (op (op x1 x1) (op x0 x0)) x1) = (i3 (d2 (op x1 x1) x0) x1)))
  have e176 : ∀ (x0 x1 x3 : M), (op (d1 x0 (i1 x0 x1)) (i3 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i3 h x1)) (fun (h : M) => ⟨(op (d1 x0 (i1 x0 x1)) h), (e73 x0 x1 h)⟩) (op (d1 x0 (i1 x0 x1)) (i3 x3 x1)) x3 (e73 x0 x1 (i3 x3 x1))
  obtain ⟨d3, e177⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 (i1 x0 x1)) x0) := ⟨fun x0 x1 => (op (d1 x0 (i1 x0 x1)) x0), fun x0 x1 => rfl⟩
  have e179 : ∀ (x0 x1 : M), (i3 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h x1)) (e177 x0 x1)) : (i3 (d3 x0 x1) x1) = (i3 (op (d1 x0 (i1 x0 x1)) x0) x1)).trans ((e73 x0 x1 x0) : (i3 (op (d1 x0 (i1 x0 x1)) x0) x1) = x0))
  have e180 : ∀ (x0 x1 : M), (d3 (i3 x0 x1) x1) = x0 := fun x0 x1 => (((e177 (i3 x0 x1) x1) : (d3 (i3 x0 x1) x1) = (op (d1 (i3 x0 x1) (i1 (i3 x0 x1) x1)) (i3 x0 x1))).trans ((e176 (i3 x0 x1) x1 x0) : (op (d1 (i3 x0 x1) (i1 (i3 x0 x1) x1)) (i3 x0 x1)) = x0))
  have e188 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d3 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e179 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (i3 (d3 x1 x0) x0))).trans ((e15 x0 (d3 x1 x0)) : (op (op x0 x0) (i3 (d3 x1 x0) x0)) = (d3 x1 x0)))
  have e189 : ∀ (x0 x1 x2 : M), (op (d1 x0 (i1 x0 x1)) x2) = (d3 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 (i1 x0 x1)) h)) (e179 x2 x1).symm) : (op (d1 x0 (i1 x0 x1)) x2) = (op (d1 x0 (i1 x0 x1)) (i3 (d3 x2 x1) x1))).trans ((e71 x0 x1 (d3 x2 x1)) : (op (d1 x0 (i1 x0 x1)) (i3 (d3 x2 x1) x1)) = (d3 x2 x1)))
  have e214 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = (d3 (op x1 x1) x0) := fun x0 x1 => (((e117 (op x0 x0) x1).symm : (d2 (op x0 x0) x1) = (op (op x0 x0) (op x1 x1))).trans ((e188 x0 (op x1 x1)) : (op (op x0 x0) (op x1 x1)) = (d3 (op x1 x1) x0)))
  have e318 : ∀ (x0 x1 : M), (op x0 x0) = (i1 (d3 (op x1 x1) x0) x1) := fun x0 x1 => (((e110 (op x0 x0) x1).symm : (op x0 x0) = (i1 (d2 (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e214 x0 x1)) : (i1 (d2 (op x0 x0) x1) x1) = (i1 (d3 (op x1 x1) x0) x1)))
  have e546 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d2 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e117 x2 x0).symm) : (op x0 (op (op x1 x0) (d2 x2 x0))) = (op x0 (op (op x1 x0) (op x2 (op x0 x0))))).trans ((e10 x0 x1 x2) : (op x0 (op (op x1 x0) (op x2 (op x0 x0)))) = x2))
  have e547 : ∀ (x0 x1 x3 : M), (op (op x1 x0) (d2 (op x0 x3) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x1 x0) (d2 h x0)), (e546 x0 x1 h)⟩) (op (op x1 x0) (d2 (op x0 x3) x0)) x3 (e546 x0 x1 (op x0 x3))
  have e548 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d2 (op x1 x2) x1)) = x2 := fun x0 x1 x2 => ((e547 x1 x0 x2) : (op (op x0 x1) (d2 (op x1 x2) x1)) = x2)
  have e560 : ∀ (x0 x1 : M), (op x0 (d3 (d2 x1 x0) x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e189 x0 x0 (d2 x1 x0)).symm) : (op x0 (d3 (d2 x1 x0) x0)) = (op x0 (op (d1 x0 (i1 x0 x0)) (d2 x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h (d2 x1 x0)))) (e57 x0 x0).symm) : (op x0 (op (d1 x0 (i1 x0 x0)) (d2 x1 x0))) = (op x0 (op (op x0 x0) (d2 x1 x0))))).trans ((e546 x0 x0 x1) : (op x0 (op (op x0 x0) (d2 x1 x0))) = x1))
  have e574 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (i2 x1 x0) := fun x0 x1 => (((e14 (d2 (op x0 x1) x0) x0).symm : (d2 (op x0 x1) x0) = (i2 (op (op (d2 (op x0 x1) x0) x0) (d2 (op x0 x1) x0)) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e548 (d2 (op x0 x1) x0) x0 x1)) : (i2 (op (op (d2 (op x0 x1) x0) x0) (d2 (op x0 x1) x0)) x0) = (i2 x1 x0)))
  have e584 : ∀ (x0 x1 : M), (d3 (d2 (op x0 x1) x0) x0) = x1 := fun x0 x1 => ((((e189 x0 x0 (d2 (op x0 x1) x0)).symm : (d3 (d2 (op x0 x1) x0) x0) = (op (d1 x0 (i1 x0 x0)) (d2 (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (op h (d2 (op x0 x1) x0))) (e57 x0 x0).symm) : (op (d1 x0 (i1 x0 x0)) (d2 (op x0 x1) x0)) = (op (op x0 x0) (d2 (op x0 x1) x0)))).trans ((e548 x0 x0 x1) : (op (op x0 x0) (d2 (op x0 x1) x0)) = x1))
  have e639 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (d3 h x0))) (e111 x1 x0).symm) : (op x0 (d3 x1 x0)) = (op x0 (d3 (d2 (i1 x1 x0) x0) x0))).trans ((e560 x0 (i1 x1 x0)) : (op x0 (d3 (d2 (i1 x1 x0) x0) x0)) = (i1 x1 x0)))
  have e662 : ∀ (x0 : M), (i3 (i2 x0 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h x0)) (e574 x0 x0).symm) : (i3 (i2 x0 x0) x0) = (i3 (d2 (op x0 x0) x0) x0)).trans ((e140 x0 x0).symm : (i3 (d2 (op x0 x0) x0) x0) = (op x0 x0)))
  have e674 : ∀ (x0 x1 : M), (d3 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e574 x1 x0).symm) : (d3 (i2 x0 x1) x1) = (d3 (d2 (op x1 x0) x1) x1)).trans ((e584 x1 x0) : (d3 (d2 (op x1 x0) x1) x1) = x0))
  have e678 : ∀ (x0 x1 : M), (d3 x0 (d1 x1 x0)) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d1 x1 x0))) (e51 x1 x0).symm) : (d3 x0 (d1 x1 x0)) = (d3 (i2 (op x1 x0) (d1 x1 x0)) (d1 x1 x0))).trans ((e674 (op x1 x0) (d1 x1 x0)) : (d3 (i2 (op x1 x0) (d1 x1 x0)) (d1 x1 x0)) = (op x1 x0)))
  have e680 : ∀ (x0 x1 : M), (i2 x0 x1) = (i3 x0 x1) := fun x0 x1 => (((e179 (i2 x0 x1) x1).symm : (i2 x0 x1) = (i3 (d3 (i2 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e674 x0 x1)) : (i3 (d3 (i2 x0 x1) x1) x1) = (i3 x0 x1)))
  have e697 : ∀ (x0 x1 : M), (i3 (op (op x0 x1) x0) x1) = x0 := fun x0 x1 => (((e680 (op (op x0 x1) x0) x1).symm : (i3 (op (op x0 x1) x0) x1) = (i2 (op (op x0 x1) x0) x1)).trans ((e14 x0 x1) : (i2 (op (op x0 x1) x0) x1) = x0))
  have e698 : ∀ (x1 x2 : M), (op (op (i3 x2 x1) x1) (i3 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i3 h x1)) (fun (h : M) => ⟨(op (op h x1) h), (e697 h x1)⟩) (op (op (i3 x2 x1) x1) (i3 x2 x1)) x2 (e697 (i3 x2 x1) x1)
  have e699 : ∀ (x0 x1 : M), (op (op (i3 x0 x1) x1) (i3 x0 x1)) = x0 := fun x0 x1 => ((e698 x1 x0) : (op (op (i3 x0 x1) x1) (i3 x0 x1)) = x0)
  have e701 : ∀ (x0 x1 : M), (i3 (op x0 x1) (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h x1) (d1 x0 x1))) (e43 x1 x0).symm) : (i3 (op x0 x1) (d1 x0 x1)) = (i3 (op (op x1 (d1 x0 x1)) x1) (d1 x0 x1))).trans ((e697 x1 (d1 x0 x1)) : (i3 (op (op x1 (d1 x0 x1)) x1) (d1 x0 x1)) = x1))
  have e731 : ∀ (x0 x1 : M), (i1 (i3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e639 x1 (i3 x0 x1)).symm : (i1 (i3 x0 x1) x1) = (op x1 (d3 (i3 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e180 x0 x1)) : (op x1 (d3 (i3 x0 x1) x1)) = (op x1 x0)))
  have e739 : ∀ (x0 : M), (i3 (i3 x0 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (i3 h x0)) (e680 x0 x0).symm) : (i3 (i3 x0 x0) x0) = (i3 (i2 x0 x0) x0)).trans ((e662 x0) : (i3 (i2 x0 x0) x0) = (op x0 x0)))
  have e741 : ∀ (x0 : M), (d2 (d3 x0 x0) x0) = (i3 x0 x0) := fun x0 => ((((((e117 (d3 x0 x0) x0).symm : (d2 (d3 x0 x0) x0) = (op (d3 x0 x0) (op x0 x0))).trans ((congrArg (fun (h : M) => (op (d3 x0 x0) h)) (e739 x0).symm) : (op (d3 x0 x0) (op x0 x0)) = (op (d3 x0 x0) (i3 (i3 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op h (i3 (i3 x0 x0) x0))) (e188 x0 x0).symm) : (op (d3 x0 x0) (i3 (i3 x0 x0) x0)) = (op (op (op x0 x0) x0) (i3 (i3 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op (op h x0) (i3 (i3 x0 x0) x0))) (e739 x0).symm) : (op (op (op x0 x0) x0) (i3 (i3 x0 x0) x0)) = (op (op (i3 (i3 x0 x0) x0) x0) (i3 (i3 x0 x0) x0)))).trans ((e699 (i3 x0 x0) x0) : (op (op (i3 (i3 x0 x0) x0) x0) (i3 (i3 x0 x0) x0)) = (i3 x0 x0)))
  have e761 : ∀ (x0 x1 : M), (op (i3 x0 x1) (i3 x0 x1)) = x0 := fun x0 x1 => (((((((((congrArg (fun (h : M) => (op (i3 x0 x1) h)) (e30 x0 x1).symm) : (op (i3 x0 x1) (i3 x0 x1)) = (op (i3 x0 x1) (i4 x0 x1 x1))).trans ((congrArg (fun (h : M) => (op (i3 x0 x1) h)) (e54 x0 x1 x1).symm) : (op (i3 x0 x1) (i4 x0 x1 x1)) = (op (i3 x0 x1) (d1 x0 (op x1 x1))))).trans ((congrArg (fun (h : M) => (op h (d1 x0 (op x1 x1)))) (e30 x0 x1).symm) : (op (i3 x0 x1) (d1 x0 (op x1 x1))) = (op (i4 x0 x1 x1) (d1 x0 (op x1 x1))))).trans ((congrArg (fun (h : M) => (op h (d1 x0 (op x1 x1)))) (e54 x0 x1 x1).symm) : (op (i4 x0 x1 x1) (d1 x0 (op x1 x1))) = (op (d1 x0 (op x1 x1)) (d1 x0 (op x1 x1))))).trans ((e318 (d1 x0 (op x1 x1)) x1) : (op (d1 x0 (op x1 x1)) (d1 x0 (op x1 x1))) = (i1 (d3 (op x1 x1) (d1 x0 (op x1 x1))) x1))).trans ((congrArg (fun (h : M) => (i1 h x1)) (e678 (op x1 x1) x0)) : (i1 (d3 (op x1 x1) (d1 x0 (op x1 x1))) x1) = (i1 (op x0 (op x1 x1)) x1))).trans ((congrArg (fun (h : M) => (i1 h x1)) (e117 x0 x1)) : (i1 (op x0 (op x1 x1)) x1) = (i1 (d2 x0 x1) x1))).trans ((e110 x0 x1) : (i1 (d2 x0 x1) x1) = x0))
  have e805 : ∀ (x0 : M), (op x0 x0) = (d3 x0 x0) := fun x0 => ((((e731 x0 x0).symm : (op x0 x0) = (i1 (i3 x0 x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e741 x0).symm) : (i1 (i3 x0 x0) x0) = (i1 (d2 (d3 x0 x0) x0) x0))).trans ((e110 (d3 x0 x0) x0) : (i1 (d2 (d3 x0 x0) x0) x0) = (d3 x0 x0)))
  have e842 : ∀ (x0 x1 : M), (d3 (i3 x0 x1) (i3 x0 x1)) = x0 := fun x0 x1 => (((e805 (i3 x0 x1)).symm : (d3 (i3 x0 x1) (i3 x0 x1)) = (op (i3 x0 x1) (i3 x0 x1))).trans ((e761 x0 x1) : (op (i3 x0 x1) (i3 x0 x1)) = x0))
  have e847 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x1 x1) := fun x0 x1 => ((((e842 (op x0 x1) (d1 x0 x1)).symm : (op x0 x1) = (d3 (i3 (op x0 x1) (d1 x0 x1)) (i3 (op x0 x1) (d1 x0 x1)))).trans ((congrArg (fun (h : M) => (d3 h (i3 (op x0 x1) (d1 x0 x1)))) (e701 x0 x1)) : (d3 (i3 (op x0 x1) (d1 x0 x1)) (i3 (op x0 x1) (d1 x0 x1))) = (d3 x1 (i3 (op x0 x1) (d1 x0 x1))))).trans ((congrArg (fun (h : M) => (d3 x1 h)) (e701 x0 x1)) : (d3 x1 (i3 (op x0 x1) (d1 x0 x1))) = (d3 x1 x1)))
  have e865 : ∀ (x0 x1 : M), (d1 (d3 x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e847 x1 x0).symm) : (d1 (d3 x0 x0) x1) = (d1 (op x1 x0) x1)).trans ((e44 x1 x0) : (d1 (op x1 x0) x1) = x0))
  have e904 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x0 x1)) = x2 := fun x0 x1 x2 => (((e104 (d3 x2 x2) x1 x0).symm : (d1 x0 (i1 x0 x1)) = (d1 (d3 x2 x2) (i1 (d3 x2 x2) x1))).trans ((e865 x2 (i1 (d3 x2 x2) x1)) : (d1 (d3 x2 x2) (i1 (d3 x2 x2) x1)) = x2))
  intro ua ub
  exact (e904 ua ua ua).symm.trans (e904 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
