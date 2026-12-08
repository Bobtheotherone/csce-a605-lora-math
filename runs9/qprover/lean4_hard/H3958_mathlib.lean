import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op (op (op x1 x1) x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op (op (op x1 x1) x1) (op x2 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op (op c900 c910) c910) (op (op (op c910 c910) c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op h c910) (op (op (op c910 c910) c910) (op c900 c910))))) s2_4) : (op c910 (op (op (op c900 c910) c910) (op (op (op c910 c910) c910) (op c900 c910)))) = (op c910 (op (op (op c901 c910) c910) (op (op (op c910 c910) c910) (op c900 c910)))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op (op c901 c910) c910) (op (op (op c910 c910) c910) (op c900 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) h)))) (s4_6 x2 x0).symm) : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) x2))) = (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op (i1 x2 x0) x0))))).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op (i1 x2 x0) x0)))) = x1))
    have s4_18 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) h))) (s4_11 (op (op x0 x0) x0) x2 x0).symm) : (op x0 (op (op (op x1 x0) x0) x2)) = (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op (op (op x2 (op (op x0 x0) x0)) (op (op x0 x0) x0)) (op (op (op (op (op x0 x0) x0) (op (op x0 x0) x0)) (op (op x0 x0) x0)) x0)))))).trans ((s4_11 x0 x1 (op (op (op x2 (op (op x0 x0) x0)) (op (op x0 x0) x0)) (op (op (op (op (op x0 x0) x0) (op (op x0 x0) x0)) (op (op x0 x0) x0)) x0))) : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op (op (op x2 (op (op x0 x0) x0)) (op (op x0 x0) x0)) (op (op (op (op (op x0 x0) x0) (op (op x0 x0) x0)) (op (op x0 x0) x0)) x0))))) = x1))
    have s4_22 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_18 (op (op x2 x0) x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op (op x2 x0) x0) (op (op (op x1 (op (op x2 x0) x0)) (op (op x2 x0) x0)) x0)))).trans ((s4_18 x0 x2 (op (op (op x1 (op (op x2 x0) x0)) (op (op x2 x0) x0)) x0)) : (op x0 (op (op (op x2 x0) x0) (op (op (op x1 (op (op x2 x0) x0)) (op (op x2 x0) x0)) x0))) = x2))
    exact (((s4_22 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_22 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_18 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) h)))) (s6_8 x2 x0).symm) : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) x2))) = (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op (i1 x2 x0) x0))))).trans ((s6_7 x0 x1 (i1 x2 x0)) : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op (i1 x2 x0) x0)))) = x1))
    have s6_30 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) h))) (s6_10 (op (op x0 x0) x0) x2).symm) : (op x0 (op (op (op x1 x0) x0) x2)) = (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (i2 x2 (op (op x0 x0) x0)))))).trans ((s6_18 x0 x1 (i2 x2 (op (op x0 x0) x0))) : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (i2 x2 (op (op x0 x0) x0))))) = x1))
    have s6_37 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_10 (op (op x2 x0) x0) x1).symm) : (op x0 x1) = (op x0 (op (op (op x2 x0) x0) (i2 x1 (op (op x2 x0) x0))))).trans ((s6_30 x0 x2 (i2 x1 (op (op x2 x0) x0))) : (op x0 (op (op (op x2 x0) x0) (i2 x1 (op (op x2 x0) x0)))) = x2))
    exact (((s6_37 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_37 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M, ∀ (x1 : M), (op (op (i3 x1) (i3 x1)) (i3 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j6 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j6 a b h) x1)⟩
  have j8 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s8_11 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_14 : ∀ (x0 : M), (op (op (i3 x0) (i3 x0)) (i3 x0)) = x0 := fun x0 => ((e6 x0) : (op (op (i3 x0) (i3 x0)) (i3 x0)) = x0)
    have s8_19 : ∀ (x0 : M), (op (i3 x0) (i3 x0)) = (i1 x0 (i3 x0)) := fun x0 => (((s8_11 (op (i3 x0) (i3 x0)) (i3 x0)).symm : (op (i3 x0) (i3 x0)) = (i1 (op (op (i3 x0) (i3 x0)) (i3 x0)) (i3 x0))).trans ((congrArg (fun (h : M) => (i1 h (i3 x0))) (s8_14 x0)) : (i1 (op (op (i3 x0) (i3 x0)) (i3 x0)) (i3 x0)) = (i1 x0 (i3 x0))))
    have s8_31 : ∀ (x0 x1 : M), (op (i3 x0) (op x0 (op x0 (op x1 (i3 x0))))) = (i3 x0) := fun x0 x1 => ((((((congrArg (fun (h : M) => (op (i3 x0) (op x0 (op h (op x1 (i3 x0)))))) (s8_10 x0 (i3 x0)).symm) : (op (i3 x0) (op x0 (op x0 (op x1 (i3 x0))))) = (op (i3 x0) (op x0 (op (op (i1 x0 (i3 x0)) (i3 x0)) (op x1 (i3 x0)))))).trans ((congrArg (fun (h : M) => (op (i3 x0) (op x0 (op (op h (i3 x0)) (op x1 (i3 x0)))))) (s8_19 x0).symm) : (op (i3 x0) (op x0 (op (op (i1 x0 (i3 x0)) (i3 x0)) (op x1 (i3 x0))))) = (op (i3 x0) (op x0 (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op x1 (i3 x0))))))).trans ((congrArg (fun (h : M) => (op (i3 x0) (op h (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op x1 (i3 x0)))))) (s8_10 x0 (i3 x0)).symm) : (op (i3 x0) (op x0 (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op x1 (i3 x0))))) = (op (i3 x0) (op (op (i1 x0 (i3 x0)) (i3 x0)) (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op x1 (i3 x0))))))).trans ((congrArg (fun (h : M) => (op (i3 x0) (op (op h (i3 x0)) (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op x1 (i3 x0)))))) (s8_19 x0).symm) : (op (i3 x0) (op (op (i1 x0 (i3 x0)) (i3 x0)) (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op x1 (i3 x0))))) = (op (i3 x0) (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op x1 (i3 x0))))))).trans ((s8_9 (i3 x0) (i3 x0) x1) : (op (i3 x0) (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op (op (op (i3 x0) (i3 x0)) (i3 x0)) (op x1 (i3 x0))))) = (i3 x0)))
    have s8_37 : ∀ (x0 x1 : M), (op (i3 x0) (op x0 (op x0 x1))) = (i3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 x0) (op x0 (op x0 h)))) (s8_10 x1 (i3 x0)).symm) : (op (i3 x0) (op x0 (op x0 x1))) = (op (i3 x0) (op x0 (op x0 (op (i1 x1 (i3 x0)) (i3 x0)))))).trans ((s8_31 x0 (i1 x1 (i3 x0))) : (op (i3 x0) (op x0 (op x0 (op (i1 x1 (i3 x0)) (i3 x0))))) = (i3 x0)))
    have s8_43 : ∀ (x0 x1 : M), (op (i3 x0) (op x0 x1)) = (i3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 x0) (op x0 h))) (s8_12 x0 x1).symm) : (op (i3 x0) (op x0 x1)) = (op (i3 x0) (op x0 (op x0 (i2 x1 x0))))).trans ((s8_37 x0 (i2 x1 x0)) : (op (i3 x0) (op x0 (op x0 (i2 x1 x0)))) = (i3 x0)))
    have s8_53 : ∀ (x0 x1 : M), (op (i3 x0) x1) = (i3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (i3 x0) h)) (s8_12 x0 x1).symm) : (op (i3 x0) x1) = (op (i3 x0) (op x0 (i2 x1 x0)))).trans ((s8_43 x0 (i2 x1 x0)) : (op (i3 x0) (op x0 (i2 x1 x0))) = (i3 x0)))
    have s8_61 : ∀ (x0 x1 : M), (i3 x0) = x1 := fun x0 x1 => (((s8_53 x0 (i2 x1 (i3 x0))).symm : (i3 x0) = (op (i3 x0) (i2 x1 (i3 x0)))).trans ((s8_12 (i3 x0) x1) : (op (i3 x0) (i2 x1 (i3 x0))) = x1))
    exact (((s8_61 c900 c900).symm : c900 = (i3 c900)).trans ((s8_61 c900 c901) : (i3 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i4 x2 x1)) (i4 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j8 x1 a b h) x2)⟩
  have e9 : ∀ (x0 x1 : M), (i4 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j8 x1 (i4 (op (op x1 x0) x0) x1) x0 (e8 x1 (op (op x1 x0) x0))
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e12 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e13 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e18 : ∀ (x0 x1 : M), (i4 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e9 x1 x0) : (i4 (op (op x0 x1) x1) x0) = x1)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e29 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e28 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e40 : ∀ (x0 x1 : M), (i4 (op x0 (i2 x0 x1)) x1) = (i2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i4 (op h (i2 x0 x1)) x1)) (e13 x1 x0).symm) : (i4 (op x0 (i2 x0 x1)) x1) = (i4 (op (op x1 (i2 x0 x1)) (i2 x0 x1)) x1)).trans ((e18 x1 (i2 x0 x1)) : (i4 (op (op x1 (i2 x0 x1)) (i2 x0 x1)) x1) = (i2 x0 x1)))
  have e56 : ∀ (x0 : M), (i2 x0 x0) = (i4 x0 x0) := fun x0 => (((e40 x0 x0).symm : (i2 x0 x0) = (i4 (op x0 (i2 x0 x0)) x0)).trans ((congrArg (fun (h : M) => (i4 h x0)) (e13 x0 x0)) : (i4 (op x0 (i2 x0 x0)) x0) = (i4 x0 x0)))
  have e57 : ∀ (x0 : M), (op x0 (i4 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e56 x0).symm) : (op x0 (i4 x0 x0)) = (op x0 (i2 x0 x0))).trans ((e13 x0 x0) : (op x0 (i2 x0 x0)) = x0))
  have e61 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (d1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op h (op x2 x0))))) (e29 x0).symm) : (op x0 (op (op (op x1 x0) x0) (op (d1 x0) (op x2 x0)))) = (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0))))).trans ((e10 x0 x1 x2) : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x0) x0) (op x2 x0)))) = x1))
  have e62 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x3) x0) x0) (op (d1 x0) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op h x0) x0) (op (d1 x0) (op x2 x0))), (e61 x0 h x2)⟩) (op (op (op (op x0 x3) x0) x0) (op (d1 x0) (op x2 x0))) x3 (e61 x0 (op x0 x3) x2)
  obtain ⟨d2, e63⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 x1) x1) (op (d1 x1) (op x0 x1))) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) (op (d1 x1) (op x0 x1))), fun x0 x1 => rfl⟩
  have e65 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e63 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op (op x1 x0) x0) (op (d1 x0) (op x1 x0))))).trans ((e61 x0 x1 x1) : (op x0 (op (op (op x1 x0) x0) (op (d1 x0) (op x1 x0)))) = x1))
  have e66 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e63 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op (op x0 x1) x0) x0) (op (d1 x0) (op (op x0 x1) x0)))).trans ((e62 x0 (op x0 x1) x1) : (op (op (op (op x0 x1) x0) x0) (op (d1 x0) (op (op x0 x1) x0))) = x1))
  have e68 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x3 (op (d1 x0) (op x2 x0)))) x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (d1 x0) (op x2 x0))))) (fun (h : M) => ⟨(op (op h x0) x0), (e61 x0 h x2)⟩) (op (op (op x0 (op x3 (op (d1 x0) (op x2 x0)))) x0) x0) x3 (e61 x0 (op x0 (op x3 (op (d1 x0) (op x2 x0)))) x2)
  have e69 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op (d1 x0) (op x2 x0)))) x0) x0) = x1 := fun x0 x1 x2 => ((e68 x0 x2 x1) : (op (op (op x0 (op x1 (op (d1 x0) (op x2 x0)))) x0) x0) = x1)
  have e79 : ∀ (x0 x1 : M), (op x0 (op (d1 x0) (op (d1 x0) (op x1 x0)))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (op (d1 x0) (op x1 x0))))) (e29 x0).symm) : (op x0 (op (d1 x0) (op (d1 x0) (op x1 x0)))) = (op x0 (op (op (op x0 x0) x0) (op (d1 x0) (op x1 x0))))).trans ((e61 x0 x0 x1) : (op x0 (op (op (op x0 x0) x0) (op (d1 x0) (op x1 x0)))) = x0))
  have e104 : ∀ (x0 : M), (i4 x0 x0) = (d2 x0 x0) := fun x0 => (((e66 x0 (i4 x0 x0)).symm : (i4 x0 x0) = (d2 (op x0 (i4 x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e57 x0)) : (d2 (op x0 (i4 x0 x0)) x0) = (d2 x0 x0)))
  have e220 : ∀ (x0 x1 : M), (op x0 (op (d1 x0) (op (d1 x0) x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (d1 x0) (op (d1 x0) h)))) (e11 x1 x0).symm) : (op x0 (op (d1 x0) (op (d1 x0) x1))) = (op x0 (op (d1 x0) (op (d1 x0) (op (i1 x1 x0) x0))))).trans ((e79 x0 (i1 x1 x0)) : (op x0 (op (d1 x0) (op (d1 x0) (op (i1 x1 x0) x0)))) = x0))
  have e242 : ∀ (x0 x1 : M), (op x0 (op (d1 x0) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (d1 x0) h))) (e61 (d1 x0) x1 x0).symm) : (op x0 (op (d1 x0) x1)) = (op x0 (op (d1 x0) (op (d1 x0) (op (op (op x1 (d1 x0)) (d1 x0)) (op (d1 (d1 x0)) (op x0 (d1 x0)))))))).trans ((e220 x0 (op (op (op x1 (d1 x0)) (d1 x0)) (op (d1 (d1 x0)) (op x0 (d1 x0))))) : (op x0 (op (d1 x0) (op (d1 x0) (op (op (op x1 (d1 x0)) (d1 x0)) (op (d1 (d1 x0)) (op x0 (d1 x0))))))) = x0))
  have e248 : ∀ (x0 : M), (op (d1 x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op h x0)) (e29 x0).symm) : (op (d1 x0) x0) = (op (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e220 x0 x0).symm) : (op (op (op x0 x0) x0) x0) = (op (op (op x0 (op x0 (op (d1 x0) (op (d1 x0) x0)))) x0) x0))).trans ((e69 x0 x0 (d1 x0)) : (op (op (op x0 (op x0 (op (d1 x0) (op (d1 x0) x0)))) x0) x0) = x0))
  have e253 : ∀ (x0 : M), (i1 x0 x0) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e248 x0).symm) : (i1 x0 x0) = (i1 (op (d1 x0) x0) x0)).trans ((e12 (d1 x0) x0) : (i1 (op (d1 x0) x0) x0) = (d1 x0)))
  have e267 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e248 x0).symm) : (op x0 x0) = (op x0 (op (d1 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 (op (d1 x0) h))) (e248 x0).symm) : (op x0 (op (d1 x0) x0)) = (op x0 (op (d1 x0) (op (d1 x0) x0))))).trans ((e220 x0 x0) : (op x0 (op (d1 x0) (op (d1 x0) x0))) = x0))
  have e268 : ∀ (x0 : M), (i1 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e267 x0).symm) : (i1 x0 x0) = (i1 (op x0 x0) x0)).trans ((e12 x0 x0) : (i1 (op x0 x0) x0) = x0))
  have e269 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => (((((e104 x0).symm : (d2 x0 x0) = (i4 x0 x0)).trans ((congrArg (fun (h : M) => (i4 h x0)) (e267 x0).symm) : (i4 x0 x0) = (i4 (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (i4 (op h x0) x0)) (e267 x0).symm) : (i4 (op x0 x0) x0) = (i4 (op (op x0 x0) x0) x0))).trans ((e18 x0 x0) : (i4 (op (op x0 x0) x0) x0) = x0))
  have e276 : ∀ (x0 : M), (d1 x0) = x0 := fun x0 => (((e253 x0).symm : (d1 x0) = (i1 x0 x0)).trans ((e268 x0) : (i1 x0 x0) = x0))
  have e278 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x1))) (e276 x0).symm) : (op x0 (op x0 x1)) = (op x0 (op (d1 x0) x1))).trans ((e242 x0 x1) : (op x0 (op (d1 x0) x1)) = x0))
  have e281 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((((e18 x0 (op x0 x1)).symm : (op x0 x1) = (i4 (op (op x0 (op x0 x1)) (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (i4 (op h (op x0 x1)) x0)) (e278 x0 x1)) : (i4 (op (op x0 (op x0 x1)) (op x0 x1)) x0) = (i4 (op x0 (op x0 x1)) x0))).trans ((congrArg (fun (h : M) => (i4 h x0)) (e278 x0 x1)) : (i4 (op x0 (op x0 x1)) x0) = (i4 x0 x0))).trans ((e104 x0) : (i4 x0 x0) = (d2 x0 x0))).trans ((e269 x0) : (d2 x0 x0) = x0))
  have e286 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e281 x0 (d2 x1 x0)).symm : x0 = (op x0 (d2 x1 x0))).trans ((e65 x0 x1) : (op x0 (d2 x1 x0)) = x1))
  intro ua ub
  exact (e286 ua ua).symm.trans (e286 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op (op (op x1 x1) x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
