import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 x1) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 x1) (op x0 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op c910 (op (op c900 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op (op c900 c910) h)))) s2_4) : (op c910 (op c910 (op (op c900 c910) (op c900 c910)))) = (op c910 (op c910 (op (op c900 c910) (op c901 c910)))))).trans ((s2_3 c910 c900 c901) : (op c910 (op c910 (op (op c900 c910) (op c901 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_10 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h (op x2 x0))))) (s4_6 x1 x0).symm) : (op x0 (op x0 (op x1 (op x2 x0)))) = (op x0 (op x0 (op (op (i1 x1 x0) x0) (op x2 x0))))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op x0 (op x0 (op (op (i1 x1 x0) x0) (op x2 x0)))) = x2))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s4_6 x1 (op x2 x0)).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))))).trans ((s4_10 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))) = x2))
    exact (((s4_17 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s4_17 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c900) (op c910 c900)) = (op (op c911 c901) (op c910 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_15 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h (op x2 x0))))) (s6_8 x1 x0).symm) : (op x0 (op x0 (op x1 (op x2 x0)))) = (op x0 (op x0 (op (op (i1 x1 x0) x0) (op x2 x0))))).trans ((s6_7 x0 (i1 x1 x0) x2) : (op x0 (op x0 (op (op (i1 x1 x0) x0) (op x2 x0)))) = x2))
    have s6_23 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s6_8 x1 (op x2 x0)).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))))).trans ((s6_15 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))) = x2))
    exact (((s6_23 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s6_23 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (i3 x3 x1 x2)) (op x1 (i3 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x0) (op x1 x0))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x0) (op x1 x0))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op (op x2 x0) (op x1 x0)) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op (op x2 x0) (op x1 x0)) x1 x2) x0 (e6 x1 x2 (op (op x2 x0) (op x1 x0)))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c910) (op c900 c910)) = (op (op c911 c910) (op c901 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_34 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op x2 x0)))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h (op x2 x0))))) (s8_10 x1 x0).symm) : (op x0 (op x0 (op x1 (op x2 x0)))) = (op x0 (op x0 (op (op (i1 x1 x0) x0) (op x2 x0))))).trans ((s8_9 x0 (i1 x1 x0) x2) : (op x0 (op x0 (op (op (i1 x1 x0) x0) (op x2 x0)))) = x2))
    have s8_51 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s8_10 x1 (op x2 x0)).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))))).trans ((s8_34 x0 (i1 x1 (op x2 x0)) x2) : (op x0 (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))) = x2))
    exact (((s8_51 c900 c900 c900).symm : c900 = (op c900 (op c900 c900))).trans ((s8_51 c900 c900 c901) : (op c900 (op c900 c900)) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 x1) (op (i4 x3 x1 x2) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x1) (op x0 x1))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x1) (op x0 x1))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2)
  have e15 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e20 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) (op x2 x1)) x2 x0) = x1 := fun x0 x1 x2 => ((e7 x1 x2 x0) : (i3 (op (op x0 x1) (op x2 x1)) x2 x0) = x1)
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (i4 x2 x1 x0) x1)) = x2 := fun x0 x1 x2 => ((e8 x1 x0 x2) : (op (op x0 x1) (op (i4 x2 x1 x0) x1)) = x2)
  have e35 : ∀ (x0 x2 x3 : M), (op (op x0 (i3 x3 x2 x0)) (op x2 (i3 x3 x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i3 h x2 x0)) (fun (h : M) => ⟨(op (op x0 h) (op x2 h)), (e20 x0 h x2)⟩) (op (op x0 (i3 x3 x2 x0)) (op x2 (i3 x3 x2 x0))) x3 (e20 x0 (i3 x3 x2 x0) x2)
  obtain ⟨d1, e36⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 x0) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x1 x0) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e37 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e36 x1 x0 x2).symm : (op (op x0 x1) (op x2 x1)) = (d1 x1 x0 x2))
  have e39 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e36 (i3 x0 x1 x2) x2 x1) : (d1 (i3 x0 x1 x2) x2 x1) = (op (op x2 (i3 x0 x1 x2)) (op x1 (i3 x0 x1 x2)))).trans ((e35 x2 x1 x0) : (op (op x2 (i3 x0 x1 x2)) (op x1 (i3 x0 x1 x2))) = x0))
  have e40 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op h (op x1 x2)) x1 (i1 x0 x2))) (e15 x0 x2).symm) : (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) = (i3 (op (op (i1 x0 x2) x2) (op x1 x2)) x1 (i1 x0 x2))).trans ((e20 (i1 x0 x2) x2 x1) : (i3 (op (op (i1 x0 x2) x2) (op x1 x2)) x1 (i1 x0 x2)) = x2))
  have e41 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x2) (i1 x2 x1) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) h) (i1 x2 x1) x0)) (e15 x2 x1).symm) : (i3 (op (op x0 x1) x2) (i1 x2 x1) x0) = (i3 (op (op x0 x1) (op (i1 x2 x1) x1)) (i1 x2 x1) x0)).trans ((e20 x0 x1 (i1 x2 x1)) : (i3 (op (op x0 x1) (op (i1 x2 x1) x1)) (i1 x2 x1) x0) = x1))
  have e46 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 x0) x2) = (op x1 (op x2 x0)) := fun x0 x1 x2 => (((e37 (i1 x1 x0) x0 x2).symm : (d1 x0 (i1 x1 x0) x2) = (op (op (i1 x1 x0) x0) (op x2 x0))).trans ((congrArg (fun (h : M) => (op h (op x2 x0))) (e15 x1 x0)) : (op (op (i1 x1 x0) x0) (op x2 x0)) = (op x1 (op x2 x0))))
  have e54 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (i4 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((e37 x1 x0 (i4 x2 x0 x1)).symm : (d1 x0 x1 (i4 x2 x0 x1)) = (op (op x1 x0) (op (i4 x2 x0 x1) x0))).trans ((e21 x1 x0 x2) : (op (op x1 x0) (op (i4 x2 x0 x1) x0)) = x2))
  have e55 : ∀ (x0 x1 x3 : M), (i4 (d1 x0 x1 x3) x0 x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 x1 h)) (fun (h : M) => ⟨(i4 h x0 x1), (e54 x0 x1 h)⟩) (i4 (d1 x0 x1 x3) x0 x1) x3 (e54 x0 x1 (d1 x0 x1 x3))
  have e56 : ∀ (x0 x1 x2 : M), (i4 (d1 x0 x1 x2) x0 x1) = x2 := fun x0 x1 x2 => ((e55 x0 x1 x2) : (i4 (d1 x0 x1 x2) x0 x1) = x2)
  have e59 : ∀ (x0 x1 x2 : M), (i4 x0 (i3 x0 x1 x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h (i3 x0 x1 x2) x2)) (e39 x0 x1 x2).symm) : (i4 x0 (i3 x0 x1 x2) x2) = (i4 (d1 (i3 x0 x1 x2) x2 x1) (i3 x0 x1 x2) x2)).trans ((e56 (i3 x0 x1 x2) x2 x1) : (i4 (d1 (i3 x0 x1 x2) x2 x1) (i3 x0 x1 x2) x2) = x1))
  have e62 : ∀ (x0 x1 x2 : M), (i3 x0 x1 (i1 (i1 x0 (op x1 x2)) x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1 (i1 (i1 x0 (op x1 x2)) x2))) (e15 x0 (op x1 x2)).symm) : (i3 x0 x1 (i1 (i1 x0 (op x1 x2)) x2)) = (i3 (op (i1 x0 (op x1 x2)) (op x1 x2)) x1 (i1 (i1 x0 (op x1 x2)) x2))).trans ((e40 (i1 x0 (op x1 x2)) x1 x2) : (i3 (op (i1 x0 (op x1 x2)) (op x1 x2)) x1 (i1 (i1 x0 (op x1 x2)) x2)) = x2))
  have e66 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x2 (i1 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op x0 (op x1 x2)) h (i1 x0 x2))) (e40 x0 x1 x2).symm) : (i4 (op x0 (op x1 x2)) x2 (i1 x0 x2)) = (i4 (op x0 (op x1 x2)) (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) (i1 x0 x2))).trans ((e59 (op x0 (op x1 x2)) x1 (i1 x0 x2)) : (i4 (op x0 (op x1 x2)) (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) (i1 x0 x2)) = x1))
  have e71 : ∀ (x0 x1 x2 : M), (op x0 (op (i4 x1 x2 (i1 x0 x2)) x2)) = x1 := fun x0 x1 x2 => (((e46 x2 x0 (i4 x1 x2 (i1 x0 x2))).symm : (op x0 (op (i4 x1 x2 (i1 x0 x2)) x2)) = (d1 x2 (i1 x0 x2) (i4 x1 x2 (i1 x0 x2)))).trans ((e54 x2 (i1 x0 x2) x1) : (d1 x2 (i1 x0 x2) (i4 x1 x2 (i1 x0 x2))) = x1))
  have e87 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (i1 (i1 x0 (op x2 x1)) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 x0 h (i1 (i1 x0 (op x2 x1)) x1))) (e62 x0 x2 x1).symm) : (i4 x0 x1 (i1 (i1 x0 (op x2 x1)) x1)) = (i4 x0 (i3 x0 x2 (i1 (i1 x0 (op x2 x1)) x1)) (i1 (i1 x0 (op x2 x1)) x1))).trans ((e59 x0 x2 (i1 (i1 x0 (op x2 x1)) x1)) : (i4 x0 (i3 x0 x2 (i1 (i1 x0 (op x2 x1)) x1)) (i1 (i1 x0 (op x2 x1)) x1)) = x2))
  have e100 : ∀ (x0 x2 x3 : M), (op (i4 (op x0 x3) x2 (i1 x0 x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (i4 (op x0 h) x2 (i1 x0 x2))) (fun (h : M) => ⟨(op h x2), (e66 x0 h x2)⟩) (op (i4 (op x0 x3) x2 (i1 x0 x2)) x2) x3 (e66 x0 (i4 (op x0 x3) x2 (i1 x0 x2)) x2)
  have e101 : ∀ (x0 x1 x2 : M), (op (i4 (op x0 x1) x2 (i1 x0 x2)) x2) = x1 := fun x0 x1 x2 => ((e100 x0 x2 x1) : (op (i4 (op x0 x1) x2 (i1 x0 x2)) x2) = x1)
  have e107 : ∀ (x0 x2 x3 : M), (i4 (op x0 (op x3 x2)) x2 (i1 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(i4 (op x0 h) x2 (i1 x0 x2)), (e101 x0 h x2)⟩) (i4 (op x0 (op x3 x2)) x2 (i1 x0 x2)) x3 (e101 x0 (op x3 x2) x2)
  obtain ⟨d2, e108⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i4 (op x0 x0) x1 (i1 x0 x1)) := ⟨fun x0 x1 => (i4 (op x0 x0) x1 (i1 x0 x1)), fun x0 x1 => rfl⟩
  have e110 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e108 x0 x1)) : (op (d2 x0 x1) x1) = (op (i4 (op x0 x0) x1 (i1 x0 x1)) x1)).trans ((e101 x0 x0 x1) : (op (i4 (op x0 x0) x1 (i1 x0 x1)) x1) = x0))
  have e111 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e108 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (i4 (op (op x0 x1) (op x0 x1)) x1 (i1 (op x0 x1) x1))).trans ((e107 (op x0 x1) x1 x0) : (i4 (op (op x0 x1) (op x0 x1)) x1 (i1 (op x0 x1) x1)) = x0))
  have e133 : ∀ (x0 x1 : M), (i1 x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e110 x0 x1).symm) : (i1 x0 x1) = (i1 (op (d2 x0 x1) x1) x1)).trans ((e16 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1) x1) = (d2 x0 x1)))
  have e148 : ∀ (x0 x1 : M), (d2 x0 (i2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (i2 x0 x1))) (e17 x1 x0).symm) : (d2 x0 (i2 x0 x1)) = (d2 (op x1 (i2 x0 x1)) (i2 x0 x1))).trans ((e111 x1 (i2 x0 x1)) : (d2 (op x1 (i2 x0 x1)) (i2 x0 x1)) = x1))
  have e157 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 x2)) x1 (d2 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op x0 (op x1 x2)) x1 h)) (e133 x0 x2).symm) : (i3 (op x0 (op x1 x2)) x1 (d2 x0 x2)) = (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2))).trans ((e40 x0 x1 x2) : (i3 (op x0 (op x1 x2)) x1 (i1 x0 x2)) = x2))
  have e160 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x2 (d2 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 (op x0 (op x1 x2)) h (d2 x0 x2))) (e157 x0 x1 x2).symm) : (i4 (op x0 (op x1 x2)) x2 (d2 x0 x2)) = (i4 (op x0 (op x1 x2)) (i3 (op x0 (op x1 x2)) x1 (d2 x0 x2)) (d2 x0 x2))).trans ((e59 (op x0 (op x1 x2)) x1 (d2 x0 x2)) : (i4 (op x0 (op x1 x2)) (i3 (op x0 (op x1 x2)) x1 (d2 x0 x2)) (d2 x0 x2)) = x1))
  have e163 : ∀ (x0 x1 x2 : M), (i3 (op (op x0 x1) x2) (d2 x2 x1) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 (op (op x0 x1) x2) h x0)) (e133 x2 x1).symm) : (i3 (op (op x0 x1) x2) (d2 x2 x1) x0) = (i3 (op (op x0 x1) x2) (i1 x2 x1) x0)).trans ((e41 x0 x1 x2) : (i3 (op (op x0 x1) x2) (i1 x2 x1) x0) = x1))
  have e164 : ∀ (x0 x1 x2 : M), (i3 x0 (d2 (i2 x0 (op x1 x2)) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h (d2 (i2 x0 (op x1 x2)) x2) x1)) (e17 (op x1 x2) x0).symm) : (i3 x0 (d2 (i2 x0 (op x1 x2)) x2) x1) = (i3 (op (op x1 x2) (i2 x0 (op x1 x2))) (d2 (i2 x0 (op x1 x2)) x2) x1)).trans ((e163 x1 x2 (i2 x0 (op x1 x2))) : (i3 (op (op x1 x2) (i2 x0 (op x1 x2))) (d2 (i2 x0 (op x1 x2)) x2) x1) = x2))
  have e168 : ∀ (x0 x1 x2 : M), (op x0 (op (i4 x1 x2 (d2 x0 x2)) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (i4 x1 x2 h) x2))) (e133 x0 x2).symm) : (op x0 (op (i4 x1 x2 (d2 x0 x2)) x2)) = (op x0 (op (i4 x1 x2 (i1 x0 x2)) x2))).trans ((e71 x0 x1 x2) : (op x0 (op (i4 x1 x2 (i1 x0 x2)) x2)) = x1))
  have e169 : ∀ (x0 x2 x3 : M), (op (i4 (op x0 x3) x2 (d2 x0 x2)) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (i4 h x2 (d2 x0 x2)) x2), (e168 x0 h x2)⟩) (op (i4 (op x0 x3) x2 (d2 x0 x2)) x2) x3 (e168 x0 (op x0 x3) x2)
  have e170 : ∀ (x0 x1 x2 : M), (op (i4 (op x0 x1) x2 (d2 x0 x2)) x2) = x1 := fun x0 x1 x2 => ((e169 x0 x2 x1) : (op (i4 (op x0 x1) x2 (d2 x0 x2)) x2) = x1)
  have e182 : ∀ (x0 x1 x2 : M), (i2 x0 (i4 (op x1 x0) x2 (d2 x1 x2))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (i4 (op x1 x0) x2 (d2 x1 x2)))) (e170 x1 x0 x2).symm) : (i2 x0 (i4 (op x1 x0) x2 (d2 x1 x2))) = (i2 (op (i4 (op x1 x0) x2 (d2 x1 x2)) x2) (i4 (op x1 x0) x2 (d2 x1 x2)))).trans ((e18 (i4 (op x1 x0) x2 (d2 x1 x2)) x2) : (i2 (op (i4 (op x1 x0) x2 (d2 x1 x2)) x2) (i4 (op x1 x0) x2 (d2 x1 x2))) = x2))
  have e214 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (d2 (d2 x0 (op x2 x1)) x1)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i4 x0 x1 h)) (e133 (d2 x0 (op x2 x1)) x1).symm) : (i4 x0 x1 (d2 (d2 x0 (op x2 x1)) x1)) = (i4 x0 x1 (i1 (d2 x0 (op x2 x1)) x1))).trans ((congrArg (fun (h : M) => (i4 x0 x1 (i1 h x1))) (e133 x0 (op x2 x1)).symm) : (i4 x0 x1 (i1 (d2 x0 (op x2 x1)) x1)) = (i4 x0 x1 (i1 (i1 x0 (op x2 x1)) x1)))).trans ((e87 x0 x1 x2) : (i4 x0 x1 (i1 (i1 x0 (op x2 x1)) x1)) = x2))
  have e215 : ∀ (x0 x1 x3 : M), (d2 (d2 x0 (op (i4 x0 x1 x3) x1)) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (i4 x0 x1 h)) (fun (h : M) => ⟨(d2 (d2 x0 (op h x1)) x1), (e214 x0 x1 h)⟩) (d2 (d2 x0 (op (i4 x0 x1 x3) x1)) x1) x3 (e214 x0 x1 (i4 x0 x1 x3))
  obtain ⟨d3, e216⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (d2 (d2 x1 (op x0 x2)) x2) := ⟨fun x0 x1 x2 => (d2 (d2 x1 (op x0 x2)) x2), fun x0 x1 x2 => rfl⟩
  have e218 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (d3 x2 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 x0 x1 h)) (e216 x2 x0 x1)) : (i4 x0 x1 (d3 x2 x0 x1)) = (i4 x0 x1 (d2 (d2 x0 (op x2 x1)) x1))).trans ((e214 x0 x1 x2) : (i4 x0 x1 (d2 (d2 x0 (op x2 x1)) x1)) = x2))
  have e219 : ∀ (x0 x1 x2 : M), (d3 (i4 x0 x1 x2) x0 x1) = x2 := fun x0 x1 x2 => (((e216 (i4 x0 x1 x2) x0 x1) : (d3 (i4 x0 x1 x2) x0 x1) = (d2 (d2 x0 (op (i4 x0 x1 x2) x1)) x1)).trans ((e215 x0 x1 x2) : (d2 (d2 x0 (op (i4 x0 x1 x2) x1)) x1) = x2))
  have e227 : ∀ (x0 x1 x2 : M), (d1 x0 (d3 x1 x2 x0) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 (d3 x1 x2 x0) h)) (e218 x2 x0 x1).symm) : (d1 x0 (d3 x1 x2 x0) x1) = (d1 x0 (d3 x1 x2 x0) (i4 x2 x0 (d3 x1 x2 x0)))).trans ((e54 x0 (d3 x1 x2 x0) x2) : (d1 x0 (d3 x1 x2 x0) (i4 x2 x0 (d3 x1 x2 x0))) = x2))
  have e232 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (i3 x1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1 (i3 x1 x0 x2))) (e59 x1 x0 x2).symm) : (d3 x0 x1 (i3 x1 x0 x2)) = (d3 (i4 x1 (i3 x1 x0 x2) x2) x1 (i3 x1 x0 x2))).trans ((e219 x1 (i3 x1 x0 x2) x2) : (d3 (i4 x1 (i3 x1 x0 x2) x2) x1 (i3 x1 x0 x2)) = x2))
  have e321 : ∀ (x0 x1 x2 : M), (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 h)) (e164 x0 x1 x2).symm) : (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 x2) = (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 (i3 x0 (d2 (i2 x0 (op x1 x2)) x2) x1))).trans ((e232 (d2 (i2 x0 (op x1 x2)) x2) x0 x1) : (d3 (d2 (i2 x0 (op x1 x2)) x2) x0 (i3 x0 (d2 (i2 x0 (op x1 x2)) x2) x1)) = x1))
  obtain ⟨d4, e340⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (i4 (op x0 x1) x0 (d2 x0 x0)) := ⟨fun x0 x1 => (i4 (op x0 x1) x0 (d2 x0 x0)), fun x0 x1 => rfl⟩
  have e342 : ∀ (x0 x1 : M), (i2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e340 x1 x0)) : (i2 x0 (d4 x1 x0)) = (i2 x0 (i4 (op x1 x0) x1 (d2 x1 x1)))).trans ((e182 x0 x1 x1) : (i2 x0 (i4 (op x1 x0) x1 (d2 x1 x1))) = x1))
  have e360 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e342 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (i2 x1 (d4 x0 x1)))).trans ((e17 (d4 x0 x1) x1) : (op (d4 x0 x1) (i2 x1 (d4 x0 x1))) = x1))
  have e361 : ∀ (x0 x1 : M), (d2 x0 x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e342 x0 x1).symm) : (d2 x0 x1) = (d2 x0 (i2 x0 (d4 x1 x0)))).trans ((e148 x0 (d4 x1 x0)) : (d2 x0 (i2 x0 (d4 x1 x0))) = (d4 x1 x0)))
  have e390 : ∀ (x0 x1 x2 : M), (i4 x0 x1 (d2 (d4 (op x2 x1) x0) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 h x1 (d2 (d4 (op x2 x1) x0) x1))) (e360 (op x2 x1) x0).symm) : (i4 x0 x1 (d2 (d4 (op x2 x1) x0) x1)) = (i4 (op (d4 (op x2 x1) x0) (op x2 x1)) x1 (d2 (d4 (op x2 x1) x0) x1))).trans ((e160 (d4 (op x2 x1) x0) x2 x1) : (i4 (op (d4 (op x2 x1) x0) (op x2 x1)) x1 (d2 (d4 (op x2 x1) x0) x1)) = x2))
  have e539 : ∀ (x0 x1 x2 : M), (d3 (d4 x0 (i2 x1 (op x2 x0))) x1 x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1 x0)) (e361 (i2 x1 (op x2 x0)) x0).symm) : (d3 (d4 x0 (i2 x1 (op x2 x0))) x1 x0) = (d3 (d2 (i2 x1 (op x2 x0)) x0) x1 x0)).trans ((e321 x1 x2 x0) : (d3 (d2 (i2 x1 (op x2 x0)) x0) x1 x0) = x2))
  obtain ⟨d5, e541⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (d4 x1 (i2 x2 (op x0 x1))) := ⟨fun x0 x1 x2 => (d4 x1 (i2 x2 (op x0 x1))), fun x0 x1 x2 => rfl⟩
  have e543 : ∀ (x0 x1 x2 : M), (d3 (d5 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x2 x1)) (e541 x0 x1 x2)) : (d3 (d5 x0 x1 x2) x2 x1) = (d3 (d4 x1 (i2 x2 (op x0 x1))) x2 x1)).trans ((e539 x1 x2 x0) : (d3 (d4 x1 (i2 x2 (op x0 x1))) x2 x1) = x0))
  have e556 : ∀ (x0 x1 x2 : M), (i4 x0 x1 x2) = (d5 x2 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i4 x0 x1 h)) (e543 x2 x1 x0).symm) : (i4 x0 x1 x2) = (i4 x0 x1 (d3 (d5 x2 x1 x0) x0 x1))).trans ((e218 x0 x1 (d5 x2 x1 x0)) : (i4 x0 x1 (d3 (d5 x2 x1 x0) x0 x1)) = (d5 x2 x1 x0)))
  have e557 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d5 x1 x0 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h (d5 x1 x0 x2))) (e543 x1 x0 x2).symm) : (d1 x0 x1 (d5 x1 x0 x2)) = (d1 x0 (d3 (d5 x1 x0 x2) x2 x0) (d5 x1 x0 x2))).trans ((e227 x0 (d5 x1 x0 x2) x2) : (d1 x0 (d3 (d5 x1 x0 x2) x2 x0) (d5 x1 x0 x2)) = x2))
  have e658 : ∀ (x0 x1 x2 : M), (d5 (d4 x0 (d4 (op x1 x0) x2)) x0 x2) = x1 := fun x0 x1 x2 => ((((e556 x2 x0 (d4 x0 (d4 (op x1 x0) x2))).symm : (d5 (d4 x0 (d4 (op x1 x0) x2)) x0 x2) = (i4 x2 x0 (d4 x0 (d4 (op x1 x0) x2)))).trans ((congrArg (fun (h : M) => (i4 x2 x0 h)) (e361 (d4 (op x1 x0) x2) x0).symm) : (i4 x2 x0 (d4 x0 (d4 (op x1 x0) x2))) = (i4 x2 x0 (d2 (d4 (op x1 x0) x2) x0)))).trans ((e390 x2 x0 x1) : (i4 x2 x0 (d2 (d4 (op x1 x0) x2) x0)) = x1))
  obtain ⟨d6, e660⟩ : ∃ d6 : M → M → M → M, ∀ (x0 x1 x2 : M), (d6 x0 x1 x2) = (d4 x1 (d4 (op x0 x1) x2)) := ⟨fun x0 x1 x2 => (d4 x1 (d4 (op x0 x1) x2)), fun x0 x1 x2 => rfl⟩
  have e662 : ∀ (x0 x1 x2 : M), (d5 (d6 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x1 x2)) (e660 x0 x1 x2)) : (d5 (d6 x0 x1 x2) x1 x2) = (d5 (d4 x1 (d4 (op x0 x1) x2)) x1 x2)).trans ((e658 x1 x0 x2) : (d5 (d4 x1 (d4 (op x0 x1) x2)) x1 x2) = x0))
  have e677 : ∀ (x0 x1 x2 : M), (d1 x0 (d6 x1 x0 x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 (d6 x1 x0 x2) h)) (e662 x1 x0 x2).symm) : (d1 x0 (d6 x1 x0 x2) x1) = (d1 x0 (d6 x1 x0 x2) (d5 (d6 x1 x0 x2) x0 x2))).trans ((e557 x0 (d6 x1 x0 x2) x2) : (d1 x0 (d6 x1 x0 x2) (d5 (d6 x1 x0 x2) x0 x2)) = x2))
  have e942 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x0 x1 x2))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e37 x1 x0 x2).symm) : (op x0 (op x0 (d1 x0 x1 x2))) = (op x0 (op x0 (op (op x1 x0) (op x2 x0))))).trans ((e14 x0 x1 x2) : (op x0 (op x0 (op (op x1 x0) (op x2 x0)))) = x2))
  have e964 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e677 x0 x2 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (d1 x0 (d6 x2 x0 x1) x2)))).trans ((e942 x0 (d6 x2 x0 x1) x2) : (op x0 (op x0 (d1 x0 (d6 x2 x0 x1) x2))) = x2))
  intro ua ub
  exact (e964 ua ua ua).symm.trans (e964 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x2 x1) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
