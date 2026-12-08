import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x2 x1) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x2 x1) (op x0 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op c910 (op (op c900 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op c910 (op (op c900 c910) h)))) s2_4) : (op (op c910 c910) (op c910 (op (op c900 c910) (op c900 c910)))) = (op (op c910 c910) (op c910 (op (op c900 c910) (op c901 c910)))))).trans ((s2_3 c910 c900 c901) : (op (op c910 c910) (op c910 (op (op c900 c910) (op c901 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op x1 (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op h (op x2 x0))))) (s4_6 x1 x0).symm) : (op (op x0 x0) (op x0 (op x1 (op x2 x0)))) = (op (op x0 x0) (op x0 (op (op (i1 x1 x0) x0) (op x2 x0))))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op x0 (op (op (i1 x1 x0) x0) (op x2 x0)))) = x2))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (s4_6 x1 (op x2 x0)).symm) : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))))).trans ((s4_10 x0 (i1 x1 (op x2 x0)) x2) : (op (op x0 x0) (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))) = x2))
    exact (((s4_15 c900 c900 c900).symm : c900 = (op (op c900 c900) (op c900 c900))).trans ((s4_15 c900 c900 c901) : (op (op c900 c900) (op c900 c900)) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c900) (op c910 c900)) = (op (op c911 c901) (op c910 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_15 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op x1 (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op h (op x2 x0))))) (s6_8 x1 x0).symm) : (op (op x0 x0) (op x0 (op x1 (op x2 x0)))) = (op (op x0 x0) (op x0 (op (op (i1 x1 x0) x0) (op x2 x0))))).trans ((s6_7 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op x0 (op (op (i1 x1 x0) x0) (op x2 x0)))) = x2))
    have s6_21 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (s6_8 x1 (op x2 x0)).symm) : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))))).trans ((s6_15 x0 (i1 x1 (op x2 x0)) x2) : (op (op x0 x0) (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))) = x2))
    exact (((s6_21 c900 c900 c900).symm : c900 = (op (op c900 c900) (op c900 c900))).trans ((s6_21 c900 c900 c901) : (op (op c900 c900) (op c900 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (i3 x3 x1 x2)) (op x1 (i3 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x0) (op x1 x0))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x0) (op x1 x0))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x2 x0) (op x1 x0)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x2 x0) (op x1 x0)) x1 x2) x0 (e6 x1 x2 (op (op x2 x0) (op x1 x0)))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c910) (op c900 c910)) = (op (op c911 c910) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_35 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op x1 (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op h (op x2 x0))))) (s8_10 x1 x0).symm) : (op (op x0 x0) (op x0 (op x1 (op x2 x0)))) = (op (op x0 x0) (op x0 (op (op (i1 x1 x0) x0) (op x2 x0))))).trans ((s8_9 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op x0 (op (op (i1 x1 x0) x0) (op x2 x0)))) = x2))
    have s8_52 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (s8_10 x1 (op x2 x0)).symm) : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))))).trans ((s8_35 x0 (i1 x1 (op x2 x0)) x2) : (op (op x0 x0) (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))) = x2))
    exact (((s8_52 c900 c900 c900).symm : c900 = (op (op c900 c900) (op c900 c900))).trans ((s8_52 c900 c900 c901) : (op (op c900 c900) (op c900 c900)) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 x1) (op (i4 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x1) (op x0 x1))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x1) (op x0 x1))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e10 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e14 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e16 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x2 x1)) x2 x0) = x1 := fun x0 x1 x2 => ((e7 x1 x2 x0) : (i3 (op (op x0 x1) (op x2 x1)) x2 x0) = x1)
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (i4 x2 x1 x0) x1)) = x2 := fun x0 x1 x2 => ((e8 x1 x0 x2) : (op (op x0 x1) (op (i4 x2 x1 x0) x1)) = x2)
  have e27 : ∀ (x0 x2 x3 : M), (op (op x0 (i3 x3 x2 x0)) (op x2 (i3 x3 x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i3 h x2 x0)) (fun (h : M) => ⟨(op (op x0 h) (op x2 h)), (e16 x0 h x2)⟩) (op (op x0 (i3 x3 x2 x0)) (op x2 (i3 x3 x2 x0))) x3 (e16 x0 (i3 x3 x2 x0) x2)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 x0) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e29 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e28 x1 x0 x2).symm : (op (op x0 x1) (op x2 x1)) = (d1 x1 x0 x2))
  have e31 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e28 (i3 x0 x1 x2) x2 x1) : (d1 (i3 x0 x1 x2) x2 x1) = (op (op x2 (i3 x0 x1 x2)) (op x1 (i3 x0 x1 x2)))).trans ((e27 x2 x1 x0) : (op (op x2 (i3 x0 x1 x2)) (op x1 (i3 x0 x1 x2))) = x0))
  have e32 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h (op x1 x2)) x1 (i1 x0 x2))) (e11 x0 x2).symm) : (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) = (i3 (op (op (i1 x0 x2) x2) (op x1 x2)) x1 (i1 x0 x2))).trans ((e16 (i1 x0 x2) x2 x1) : (i3 (op (op (i1 x0 x2) x2) (op x1 x2)) x1 (i1 x0 x2)) = x2))
  have e33 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x2) (i1 x2 x1) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) h) (i1 x2 x1) x0)) (e11 x2 x1).symm) : (i3 (op (op x0 x1) x2) (i1 x2 x1) x0) = (i3 (op (op x0 x1) (op (i1 x2 x1) x1)) (i1 x2 x1) x0)).trans ((e16 x0 x1 (i1 x2 x1)) : (i3 (op (op x0 x1) (op (i1 x2 x1) x1)) (i1 x2 x1) x0) = x1))
  have e38 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 x0) x2) = (op x1 (op x2 x0)) := fun x0 x1 x2 => (((e29 (i1 x1 x0) x0 x2).symm : (d1 x0 (i1 x1 x0) x2) = (op (op (i1 x1 x0) x0) (op x2 x0))).trans ((congrArg (fun (h : M) => (op h (op x2 x0))) (e11 x1 x0)) : (op (op (i1 x1 x0) x0) (op x2 x0)) = (op x1 (op x2 x0))))
  have e46 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i4 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((e29 x1 x0 (i4 x2 x0 x1)).symm : (d1 x0 x1 (i4 x2 x0 x1)) = (op (op x1 x0) (op (i4 x2 x0 x1) x0))).trans ((e17 x1 x0 x2) : (op (op x1 x0) (op (i4 x2 x0 x1) x0)) = x2))
  have e47 : ∀ (x0 x1 x3 : M), (i4 (d1 x0 x1 x3) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 x1 h)) (fun (h : M) => ⟨(i4 h x0 x1), (e46 x0 x1 h)⟩) (i4 (d1 x0 x1 x3) x0 x1) x3 (e46 x0 x1 (d1 x0 x1 x3))
  have e48 : ∀ (x0 x1 x2 : M), (i4 (d1 x0 x1 x2) x0 x1) = x2 := fun x0 x1 x2 => ((e47 x0 x1 x2) : (i4 (d1 x0 x1 x2) x0 x1) = x2)
  have e51 : ∀ (x0 x1 x2 : M), (i4 x0 (i3 x0 x1 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i3 x0 x1 x2) x2)) (e31 x0 x1 x2).symm) : (i4 x0 (i3 x0 x1 x2) x2) = (i4 (d1 (i3 x0 x1 x2) x2 x1) (i3 x0 x1 x2) x2)).trans ((e48 (i3 x0 x1 x2) x2 x1) : (i4 (d1 (i3 x0 x1 x2) x2 x1) (i3 x0 x1 x2) x2) = x1))
  have e54 : ∀ (x0 x1 x2 : M), (i3 x0 x1 (i1 (i1 x0 (op x1 x2)) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1 (i1 (i1 x0 (op x1 x2)) x2))) (e11 x0 (op x1 x2)).symm) : (i3 x0 x1 (i1 (i1 x0 (op x1 x2)) x2)) = (i3 (op (i1 x0 (op x1 x2)) (op x1 x2)) x1 (i1 (i1 x0 (op x1 x2)) x2))).trans ((e32 (i1 x0 (op x1 x2)) x1 x2) : (i3 (op (i1 x0 (op x1 x2)) (op x1 x2)) x1 (i1 (i1 x0 (op x1 x2)) x2)) = x2))
  have e58 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x2 (i1 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op x0 (op x1 x2)) h (i1 x0 x2))) (e32 x0 x1 x2).symm) : (i4 (op x0 (op x1 x2)) x2 (i1 x0 x2)) = (i4 (op x0 (op x1 x2)) (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) (i1 x0 x2))).trans ((e51 (op x0 (op x1 x2)) x1 (i1 x0 x2)) : (i4 (op x0 (op x1 x2)) (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) (i1 x0 x2)) = x1))
  have e63 : ∀ (x0 x1 x2 : M), (op x0 (op (i4 x1 x2 (i1 x0 x2)) x2)) = x1 := fun x0 x1 x2 => (((e38 x2 x0 (i4 x1 x2 (i1 x0 x2))).symm : (op x0 (op (i4 x1 x2 (i1 x0 x2)) x2)) = (d1 x2 (i1 x0 x2) (i4 x1 x2 (i1 x0 x2)))).trans ((e46 x2 (i1 x0 x2) x1) : (d1 x2 (i1 x0 x2) (i4 x1 x2 (i1 x0 x2))) = x1))
  have e79 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (i1 (i1 x0 (op x2 x1)) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 x0 h (i1 (i1 x0 (op x2 x1)) x1))) (e54 x0 x2 x1).symm) : (i4 x0 x1 (i1 (i1 x0 (op x2 x1)) x1)) = (i4 x0 (i3 x0 x2 (i1 (i1 x0 (op x2 x1)) x1)) (i1 (i1 x0 (op x2 x1)) x1))).trans ((e51 x0 x2 (i1 (i1 x0 (op x2 x1)) x1)) : (i4 x0 (i3 x0 x2 (i1 (i1 x0 (op x2 x1)) x1)) (i1 (i1 x0 (op x2 x1)) x1)) = x2))
  have e92 : ∀ (x0 x2 x3 : M), (op (i4 (op x0 x3) x2 (i1 x0 x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i4 (op x0 h) x2 (i1 x0 x2))) (fun (h : M) => ⟨(op h x2), (e58 x0 h x2)⟩) (op (i4 (op x0 x3) x2 (i1 x0 x2)) x2) x3 (e58 x0 (i4 (op x0 x3) x2 (i1 x0 x2)) x2)
  have e93 : ∀ (x0 x1 x2 : M), (op (i4 (op x0 x1) x2 (i1 x0 x2)) x2) = x1 := fun x0 x1 x2 => ((e92 x0 x2 x1) : (op (i4 (op x0 x1) x2 (i1 x0 x2)) x2) = x1)
  have e99 : ∀ (x0 x2 x3 : M), (i4 (op x0 (op x3 x2)) x2 (i1 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(i4 (op x0 h) x2 (i1 x0 x2)), (e93 x0 h x2)⟩) (i4 (op x0 (op x3 x2)) x2 (i1 x0 x2)) x3 (e93 x0 (op x3 x2) x2)
  obtain ⟨d2, e100⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i4 (op x0 x0) x1 (i1 x0 x1)) := ⟨fun x0 x1 => (i4 (op x0 x0) x1 (i1 x0 x1)), fun x0 x1 => rfl⟩
  have e102 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e100 x0 x1)) : (op (d2 x0 x1) x1) = (op (i4 (op x0 x0) x1 (i1 x0 x1)) x1)).trans ((e93 x0 x0 x1) : (op (i4 (op x0 x0) x1 (i1 x0 x1)) x1) = x0))
  have e103 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e100 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (i4 (op (op x0 x1) (op x0 x1)) x1 (i1 (op x0 x1) x1))).trans ((e99 (op x0 x1) x1 x0) : (i4 (op (op x0 x1) (op x0 x1)) x1 (i1 (op x0 x1) x1)) = x0))
  have e125 : ∀ (x0 x1 : M), (i1 x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e102 x0 x1).symm) : (i1 x0 x1) = (i1 (op (d2 x0 x1) x1) x1)).trans ((e12 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1) x1) = (d2 x0 x1)))
  have e140 : ∀ (x0 x1 : M), (d2 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i2 x0 x1))) (e13 x1 x0).symm) : (d2 x0 (i2 x0 x1)) = (d2 (op x1 (i2 x0 x1)) (i2 x0 x1))).trans ((e103 x1 (i2 x0 x1)) : (d2 (op x1 (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e149 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x1 (d2 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op x0 (op x1 x2)) x1 h)) (e125 x0 x2).symm) : (i3 (op x0 (op x1 x2)) x1 (d2 x0 x2)) = (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2))).trans ((e32 x0 x1 x2) : (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) = x2))
  have e152 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x2 (d2 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op x0 (op x1 x2)) h (d2 x0 x2))) (e149 x0 x1 x2).symm) : (i4 (op x0 (op x1 x2)) x2 (d2 x0 x2)) = (i4 (op x0 (op x1 x2)) (i3 (op x0 (op x1 x2)) x1 (d2 x0 x2)) (d2 x0 x2))).trans ((e51 (op x0 (op x1 x2)) x1 (d2 x0 x2)) : (i4 (op x0 (op x1 x2)) (i3 (op x0 (op x1 x2)) x1 (d2 x0 x2)) (d2 x0 x2)) = x1))
  have e155 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x2) (d2 x2 x1) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) x2) h x0)) (e125 x2 x1).symm) : (i3 (op (op x0 x1) x2) (d2 x2 x1) x0) = (i3 (op (op x0 x1) x2) (i1 x2 x1) x0)).trans ((e33 x0 x1 x2) : (i3 (op (op x0 x1) x2) (i1 x2 x1) x0) = x1))
  have e156 : ∀ (x0 x1 x2 : M), (i3 x0 (d2 (i2 x0 (op x1 x2)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (d2 (i2 x0 (op x1 x2)) x2) x1)) (e13 (op x1 x2) x0).symm) : (i3 x0 (d2 (i2 x0 (op x1 x2)) x2) x1) = (i3 (op (op x1 x2) (i2 x0 (op x1 x2))) (d2 (i2 x0 (op x1 x2)) x2) x1)).trans ((e155 x1 x2 (i2 x0 (op x1 x2))) : (i3 (op (op x1 x2) (i2 x0 (op x1 x2))) (d2 (i2 x0 (op x1 x2)) x2) x1) = x2))
  have e160 : ∀ (x0 x1 x2 : M), (op x0 (op (i4 x1 x2 (d2 x0 x2)) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (i4 x1 x2 h) x2))) (e125 x0 x2).symm) : (op x0 (op (i4 x1 x2 (d2 x0 x2)) x2)) = (op x0 (op (i4 x1 x2 (i1 x0 x2)) x2))).trans ((e63 x0 x1 x2) : (op x0 (op (i4 x1 x2 (i1 x0 x2)) x2)) = x1))
  have e161 : ∀ (x0 x2 x3 : M), (op (i4 (op x0 x3) x2 (d2 x0 x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (i4 h x2 (d2 x0 x2)) x2), (e160 x0 h x2)⟩) (op (i4 (op x0 x3) x2 (d2 x0 x2)) x2) x3 (e160 x0 (op x0 x3) x2)
  have e162 : ∀ (x0 x1 x2 : M), (op (i4 (op x0 x1) x2 (d2 x0 x2)) x2) = x1 := fun x0 x1 x2 => ((e161 x0 x2 x1) : (op (i4 (op x0 x1) x2 (d2 x0 x2)) x2) = x1)
  have e174 : ∀ (x0 x1 x2 : M), (i2 x0 (i4 (op x1 x0) x2 (d2 x1 x2))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (i4 (op x1 x0) x2 (d2 x1 x2)))) (e162 x1 x0 x2).symm) : (i2 x0 (i4 (op x1 x0) x2 (d2 x1 x2))) = (i2 (op (i4 (op x1 x0) x2 (d2 x1 x2)) x2) (i4 (op x1 x0) x2 (d2 x1 x2)))).trans ((e14 (i4 (op x1 x0) x2 (d2 x1 x2)) x2) : (i2 (op (i4 (op x1 x0) x2 (d2 x1 x2)) x2) (i4 (op x1 x0) x2 (d2 x1 x2))) = x2))
  have e206 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (d2 (d2 x0 (op x2 x1)) x1)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i4 x0 x1 h)) (e125 (d2 x0 (op x2 x1)) x1).symm) : (i4 x0 x1 (d2 (d2 x0 (op x2 x1)) x1)) = (i4 x0 x1 (i1 (d2 x0 (op x2 x1)) x1))).trans ((congrArg (fun (h : M) => (i4 x0 x1 (i1 h x1))) (e125 x0 (op x2 x1)).symm) : (i4 x0 x1 (i1 (d2 x0 (op x2 x1)) x1)) = (i4 x0 x1 (i1 (i1 x0 (op x2 x1)) x1)))).trans ((e79 x0 x1 x2) : (i4 x0 x1 (i1 (i1 x0 (op x2 x1)) x1)) = x2))
  have e207 : ∀ (x0 x1 x3 : M), (d2 (d2 x0 (op (i4 x0 x1 x3) x1)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i4 x0 x1 h)) (fun (h : M) => ⟨(d2 (d2 x0 (op h x1)) x1), (e206 x0 x1 h)⟩) (d2 (d2 x0 (op (i4 x0 x1 x3) x1)) x1) x3 (e206 x0 x1 (i4 x0 x1 x3))
  obtain ⟨d3, e208⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (d2 (d2 x1 (op x0 x2)) x2) := ⟨fun x0 x1 x2 => (d2 (d2 x1 (op x0 x2)) x2), fun x0 x1 x2 => rfl⟩
  have e210 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (d3 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 x0 x1 h)) (e208 x2 x0 x1)) : (i4 x0 x1 (d3 x2 x0 x1)) = (i4 x0 x1 (d2 (d2 x0 (op x2 x1)) x1))).trans ((e206 x0 x1 x2) : (i4 x0 x1 (d2 (d2 x0 (op x2 x1)) x1)) = x2))
  have e211 : ∀ (x0 x1 x2 : M), (d3 (i4 x0 x1 x2) x0 x1) = x2 := fun x0 x1 x2 => (((e208 (i4 x0 x1 x2) x0 x1) : (d3 (i4 x0 x1 x2) x0 x1) = (d2 (d2 x0 (op (i4 x0 x1 x2) x1)) x1)).trans ((e207 x0 x1 x2) : (d2 (d2 x0 (op (i4 x0 x1 x2) x1)) x1) = x2))
  have e219 : ∀ (x0 x1 x2 : M), (d1 x0 (d3 x1 x2 x0) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 (d3 x1 x2 x0) h)) (e210 x2 x0 x1).symm) : (d1 x0 (d3 x1 x2 x0) x1) = (d1 x0 (d3 x1 x2 x0) (i4 x2 x0 (d3 x1 x2 x0)))).trans ((e46 x0 (d3 x1 x2 x0) x2) : (d1 x0 (d3 x1 x2 x0) (i4 x2 x0 (d3 x1 x2 x0))) = x2))
  have e224 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (i3 x1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1 (i3 x1 x0 x2))) (e51 x1 x0 x2).symm) : (d3 x0 x1 (i3 x1 x0 x2)) = (d3 (i4 x1 (i3 x1 x0 x2) x2) x1 (i3 x1 x0 x2))).trans ((e211 x1 (i3 x1 x0 x2) x2) : (d3 (i4 x1 (i3 x1 x0 x2) x2) x1 (i3 x1 x0 x2)) = x2))
  have e313 : ∀ (x0 x1 x2 : M), (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 h)) (e156 x0 x1 x2).symm) : (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 x2) = (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 (i3 x0 (d2 (i2 x0 (op x1 x2)) x2) x1))).trans ((e224 (d2 (i2 x0 (op x1 x2)) x2) x0 x1) : (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 (i3 x0 (d2 (i2 x0 (op x1 x2)) x2) x1)) = x1))
  obtain ⟨d4, e332⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i4 (op x0 x1) x0 (d2 x0 x0)) := ⟨fun x0 x1 => (i4 (op x0 x1) x0 (d2 x0 x0)), fun x0 x1 => rfl⟩
  have e334 : ∀ (x0 x1 : M), (i2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e332 x1 x0)) : (i2 x0 (d4 x1 x0)) = (i2 x0 (i4 (op x1 x0) x1 (d2 x1 x1)))).trans ((e174 x0 x1 x1) : (i2 x0 (i4 (op x1 x0) x1 (d2 x1 x1))) = x1))
  have e352 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e334 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i2 x1 (d4 x0 x1)))).trans ((e13 (d4 x0 x1) x1) : (op (d4 x0 x1) (i2 x1 (d4 x0 x1))) = x1))
  have e353 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e334 x0 x1).symm) : (d2 x0 x1) = (d2 x0 (i2 x0 (d4 x1 x0)))).trans ((e140 x0 (d4 x1 x0)) : (d2 x0 (i2 x0 (d4 x1 x0))) = (d4 x1 x0)))
  have e382 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (d2 (d4 (op x2 x1) x0) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x1 (d2 (d4 (op x2 x1) x0) x1))) (e352 (op x2 x1) x0).symm) : (i4 x0 x1 (d2 (d4 (op x2 x1) x0) x1)) = (i4 (op (d4 (op x2 x1) x0) (op x2 x1)) x1 (d2 (d4 (op x2 x1) x0) x1))).trans ((e152 (d4 (op x2 x1) x0) x2 x1) : (i4 (op (d4 (op x2 x1) x0) (op x2 x1)) x1 (d2 (d4 (op x2 x1) x0) x1)) = x2))
  have e531 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 (i2 x1 (op x2 x0))) x1 x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1 x0)) (e353 (i2 x1 (op x2 x0)) x0).symm) : (d3 (d4 x0 (i2 x1 (op x2 x0))) x1 x0) = (d3 (d2 (i2 x1 (op x2 x0)) x0) x1 x0)).trans ((e313 x1 x2 x0) : (d3 (d2 (i2 x1 (op x2 x0)) x0) x1 x0) = x2))
  obtain ⟨d5, e533⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (d4 x1 (i2 x2 (op x0 x1))) := ⟨fun x0 x1 x2 => (d4 x1 (i2 x2 (op x0 x1))), fun x0 x1 x2 => rfl⟩
  have e535 : ∀ (x0 x1 x2 : M), (d3 (d5 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x2 x1)) (e533 x0 x1 x2)) : (d3 (d5 x0 x1 x2) x2 x1) = (d3 (d4 x1 (i2 x2 (op x0 x1))) x2 x1)).trans ((e531 x1 x2 x0) : (d3 (d4 x1 (i2 x2 (op x0 x1))) x2 x1) = x0))
  have e548 : ∀ (x0 x1 x2 : M), (i4 x0 x1 x2) = (d5 x2 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 x0 x1 h)) (e535 x2 x1 x0).symm) : (i4 x0 x1 x2) = (i4 x0 x1 (d3 (d5 x2 x1 x0) x0 x1))).trans ((e210 x0 x1 (d5 x2 x1 x0)) : (i4 x0 x1 (d3 (d5 x2 x1 x0) x0 x1)) = (d5 x2 x1 x0)))
  have e549 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d5 x1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h (d5 x1 x0 x2))) (e535 x1 x0 x2).symm) : (d1 x0 x1 (d5 x1 x0 x2)) = (d1 x0 (d3 (d5 x1 x0 x2) x2 x0) (d5 x1 x0 x2))).trans ((e219 x0 (d5 x1 x0 x2) x2) : (d1 x0 (d3 (d5 x1 x0 x2) x2 x0) (d5 x1 x0 x2)) = x2))
  have e650 : ∀ (x0 x1 x2 : M), (d5 (d4 x0 (d4 (op x1 x0) x2)) x0 x2) = x1 := fun x0 x1 x2 => ((((e548 x2 x0 (d4 x0 (d4 (op x1 x0) x2))).symm : (d5 (d4 x0 (d4 (op x1 x0) x2)) x0 x2) = (i4 x2 x0 (d4 x0 (d4 (op x1 x0) x2)))).trans ((congrArg (fun (h : M) => (i4 x2 x0 h)) (e353 (d4 (op x1 x0) x2) x0).symm) : (i4 x2 x0 (d4 x0 (d4 (op x1 x0) x2))) = (i4 x2 x0 (d2 (d4 (op x1 x0) x2) x0)))).trans ((e382 x2 x0 x1) : (i4 x2 x0 (d2 (d4 (op x1 x0) x2) x0)) = x1))
  obtain ⟨d6, e652⟩ : ∃ d6 : M → M → M → M, ∀ (x0 x1 x2 : M), (d6 x0 x1 x2) = (d4 x1 (d4 (op x0 x1) x2)) := ⟨fun x0 x1 x2 => (d4 x1 (d4 (op x0 x1) x2)), fun x0 x1 x2 => rfl⟩
  have e654 : ∀ (x0 x1 x2 : M), (d5 (d6 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x1 x2)) (e652 x0 x1 x2)) : (d5 (d6 x0 x1 x2) x1 x2) = (d5 (d4 x1 (d4 (op x0 x1) x2)) x1 x2)).trans ((e650 x1 x0 x2) : (d5 (d4 x1 (d4 (op x0 x1) x2)) x1 x2) = x0))
  have e669 : ∀ (x0 x1 x2 : M), (d1 x0 (d6 x1 x0 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 (d6 x1 x0 x2) h)) (e654 x1 x0 x2).symm) : (d1 x0 (d6 x1 x0 x2) x1) = (d1 x0 (d6 x1 x0 x2) (d5 (d6 x1 x0 x2) x0 x2))).trans ((e549 x0 (d6 x1 x0 x2) x2) : (d1 x0 (d6 x1 x0 x2) (d5 (d6 x1 x0 x2) x0 x2)) = x2))
  have e12296 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (d1 x0 x1 x2))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (e29 x1 x0 x2).symm) : (op (op x0 x0) (op x0 (d1 x0 x1 x2))) = (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0))))).trans ((e10 x0 x1 x2) : (op (op x0 x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x2))
  have e12315 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 h))) (e669 x0 x2 x1).symm) : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 (d1 x0 (d6 x2 x0 x1) x2)))).trans ((e12296 x0 (d6 x2 x0 x1) x2) : (op (op x0 x0) (op x0 (d1 x0 (d6 x2 x0 x1) x2))) = x2))
  intro ua ub
  exact (e12315 ua ua ua).symm.trans (e12315 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x2 x1) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
