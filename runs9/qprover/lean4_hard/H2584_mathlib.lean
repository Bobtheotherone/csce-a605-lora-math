import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x0 (op x1 x1)) (op x0 x1))) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x0 (op x1 x1)) (op x0 x1))) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 (op c910 c910)) (op c900 c910)) = (op (op c901 (op c910 c910)) (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0)) = x2)
    have s2_4 : (op (op c900 (op c910 c910)) (op c900 c910)) = (op (op c901 (op c910 c910)) (op c901 c910)) := (hyp : (op (op c900 (op c910 c910)) (op c900 c910)) = (op (op c901 (op c910 c910)) (op c901 c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 c900) (op (op c900 (op c910 c910)) (op c900 c910))) (op c910 c910))).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) h) (op c910 c910))) s2_4) : (op (op (op c910 c900) (op (op c900 (op c910 c910)) (op c900 c910))) (op c910 c910)) = (op (op (op c910 c900) (op (op c901 (op c910 c910)) (op c901 c910))) (op c910 c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 c900) (op (op c901 (op c910 c910)) (op c901 c910))) (op c910 c910)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) (op x1 x1)) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x1 x1)) (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x1 x1)) (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x1)) (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 (op x1 x1)) (op x0 x1)) x1) x0 (e2 x1 (op (op x0 (op x1 x1)) (op x0 x1)))
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0)) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (op x1 x1)) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (op x1 x1)) (op (i1 x0 x1) x1)) = x0)
    have s6_12 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s6_25 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x0 x0)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op x0 x0))) (s6_8 x2 x0).symm) : (op (op (op x0 x1) x2) (op x0 x0)) = (op (op (op x0 x1) (op (op (i1 x2 x0) (op x0 x0)) (op (i1 x2 x0) x0))) (op x0 x0))).trans ((s6_7 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) (op (op (i1 x2 x0) (op x0 x0)) (op (i1 x2 x0) x0))) (op x0 x0)) = (i1 x2 x0)))
    have s6_31 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_25 c910 c910 c900).symm : (i1 c900 c910) = (op (op (op c910 c910) c900) (op c910 c910))).trans ((congrArg (fun (h : M) => (op h (op c910 c910))) s6_12) : (op (op (op c910 c910) c900) (op c910 c910)) = (op (op (op c910 c910) c901) (op c910 c910)))).trans ((s6_25 c910 c910 c901) : (op (op (op c910 c910) c901) (op c910 c910)) = (i1 c901 c910)))
    have s6_38 : c900 = c901 := (((((s6_8 c900 c910).symm : c900 = (op (op (i1 c900 c910) (op c910 c910)) (op (i1 c900 c910) c910))).trans ((congrArg (fun (h : M) => (op (op h (op c910 c910)) (op (i1 c900 c910) c910))) s6_31) : (op (op (i1 c900 c910) (op c910 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (op c910 c910)) (op (i1 c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) (op c910 c910)) (op h c910))) s6_31) : (op (op (i1 c901 c910) (op c910 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (op c910 c910)) (op (i1 c901 c910) c910)))).trans ((s6_8 c901 c910) : (op (op (i1 c901 c910) (op c910 c910)) (op (i1 c901 c910) c910)) = c901))
    exact (s6_38 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x1) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x1) x0) x1) x0 (e6 x1 (op (op x1 x1) x0))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0)) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) (op x1 x1)) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) (op x1 x1)) (op (i1 x0 x1) x1)) = x0)
    have s8_16 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s8_34 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x0 x0)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op x0 x0))) (s8_10 x2 x0).symm) : (op (op (op x0 x1) x2) (op x0 x0)) = (op (op (op x0 x1) (op (op (i1 x2 x0) (op x0 x0)) (op (i1 x2 x0) x0))) (op x0 x0))).trans ((s8_9 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) (op (op (i1 x2 x0) (op x0 x0)) (op (i1 x2 x0) x0))) (op x0 x0)) = (i1 x2 x0)))
    have s8_43 : (i1 c900 c910) = (i1 c901 c910) := ((((s8_34 c910 c911 c900).symm : (i1 c900 c910) = (op (op (op c910 c911) c900) (op c910 c910))).trans ((congrArg (fun (h : M) => (op h (op c910 c910))) s8_16) : (op (op (op c910 c911) c900) (op c910 c910)) = (op (op (op c910 c911) c901) (op c910 c910)))).trans ((s8_34 c910 c911 c901) : (op (op (op c910 c911) c901) (op c910 c910)) = (i1 c901 c910)))
    have s8_50 : c900 = c901 := (((((s8_10 c900 c910).symm : c900 = (op (op (i1 c900 c910) (op c910 c910)) (op (i1 c900 c910) c910))).trans ((congrArg (fun (h : M) => (op (op h (op c910 c910)) (op (i1 c900 c910) c910))) s8_43) : (op (op (i1 c900 c910) (op c910 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (op c910 c910)) (op (i1 c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) (op c910 c910)) (op h c910))) s8_43) : (op (op (i1 c901 c910) (op c910 c910)) (op (i1 c900 c910) c910)) = (op (op (i1 c901 c910) (op c910 c910)) (op (i1 c901 c910) c910)))).trans ((s8_10 c901 c910) : (op (op (i1 c901 c910) (op c910 c910)) (op (i1 c901 c910) c910)) = c901))
    exact (s8_50 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i4 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e10 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0)) = x2)
  have e12 : ∀ (x0 x1 : M), (i1 (op (op x0 (op x1 x1)) (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 (op x1 x1)) (op x0 x1)) x1) = x0)
  have e15 : ∀ (x0 x1 : M), (op (op x0 x0) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 x0) (i3 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x0) x1) x0) = x1)
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i4 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e8 x0 x1 x2) : (op (op x0 x1) (i4 x2 x0 x1)) = x2)
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (i4 x1 (op x2 x2) (i3 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i4 x1 (op x2 x2) (i3 x0 x2)))) (e15 x2 x0).symm) : (op x0 (i4 x1 (op x2 x2) (i3 x0 x2))) = (op (op (op x2 x2) (i3 x0 x2)) (i4 x1 (op x2 x2) (i3 x0 x2)))).trans ((e17 (op x2 x2) (i3 x0 x2) x1) : (op (op (op x2 x2) (i3 x0 x2)) (i4 x1 (op x2 x2) (i3 x0 x2))) = x1))
  obtain ⟨d1, e36⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i4 x0 (op x0 x0) (i3 x1 x0)) := ⟨fun x0 x1 => (i4 x0 (op x0 x0) (i3 x1 x0)), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e36 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (i4 x1 (op x1 x1) (i3 x0 x1)))).trans ((e25 x0 x1 x1) : (op x0 (i4 x1 (op x1 x1) (i3 x0 x1))) = x1))
  obtain ⟨d2, e75⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x1 x1)) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) (op x0 x1)), fun x0 x1 => rfl⟩
  have e76 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (op x0 x1)) = (d2 x0 x1) := fun x0 x1 => ((e75 x0 x1).symm : (op (op x0 (op x1 x1)) (op x0 x1)) = (d2 x0 x1))
  have e77 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e75 x0 x1)) : (i1 (d2 x0 x1) x1) = (i1 (op (op x0 (op x1 x1)) (op x0 x1)) x1)).trans ((e12 x0 x1) : (i1 (op (op x0 (op x1 x1)) (op x0 x1)) x1) = x0))
  have e224 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d2 x2 x0)) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op x0 x0))) (e76 x2 x0).symm) : (op (op (op x0 x1) (d2 x2 x0)) (op x0 x0)) = (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0))).trans ((e10 x0 x1 x2) : (op (op (op x0 x1) (op (op x2 (op x0 x0)) (op x2 x0))) (op x0 x0)) = x2))
  have e225 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (d2 (op x3 (op x0 x0)) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op x0 x1) (d2 h x0)), (e224 x0 x1 h)⟩) (op (op x0 x1) (d2 (op x3 (op x0 x0)) x0)) x3 (e224 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d4, e226⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 x0) (d2 x0 x1)) := ⟨fun x0 x1 => (op (op x1 x0) (d2 x0 x1)), fun x0 x1 => rfl⟩
  have e229 : ∀ (x0 x1 : M), (d4 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e226 (op x0 (op x1 x1)) x1) : (d4 (op x0 (op x1 x1)) x1) = (op (op x1 (op x0 (op x1 x1))) (d2 (op x0 (op x1 x1)) x1))).trans ((e225 x1 (op x0 (op x1 x1)) x0) : (op (op x1 (op x0 (op x1 x1))) (d2 (op x0 (op x1 x1)) x1)) = x0))
  have e240 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x2)) (op x2 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d2 x1 x2)) (op x2 x2))) (e38 x2 x0).symm) : (op (op x0 (d2 x1 x2)) (op x2 x2)) = (op (op (op x2 (d1 x0 x2)) (d2 x1 x2)) (op x2 x2))).trans ((e224 x2 (d1 x0 x2) x1) : (op (op (op x2 (d1 x0 x2)) (d2 x1 x2)) (op x2 x2)) = x1))
  have e402 : ∀ (x0 x1 : M), (op x0 x0) = (i3 x1 (d2 x1 x0)) := fun x0 x1 => (((e16 (d2 x1 x0) (op x0 x0)).symm : (op x0 x0) = (i3 (op (op (d2 x1 x0) (d2 x1 x0)) (op x0 x0)) (d2 x1 x0))).trans ((congrArg (fun (h : M) => (i3 h (d2 x1 x0))) (e240 (d2 x1 x0) x1 x0)) : (i3 (op (op (d2 x1 x0) (d2 x1 x0)) (op x0 x0)) (d2 x1 x0)) = (i3 x1 (d2 x1 x0))))
  have e417 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = (d4 x1 x2) := fun x0 x1 x2 => (((e229 (op x0 (d2 x1 x2)) x2).symm : (op x0 (d2 x1 x2)) = (d4 (op (op x0 (d2 x1 x2)) (op x2 x2)) x2)).trans ((congrArg (fun (h : M) => (d4 h x2)) (e240 x0 x1 x2)) : (d4 (op (op x0 (d2 x1 x2)) (op x2 x2)) x2) = (d4 x1 x2)))
  have e470 : ∀ (x0 x1 x2 : M), (i3 (d4 x0 x1) x2) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x2)) (e417 (op x2 x2) x0 x1).symm) : (i3 (d4 x0 x1) x2) = (i3 (op (op x2 x2) (d2 x0 x1)) x2)).trans ((e16 x2 (d2 x0 x1)) : (i3 (op (op x2 x2) (d2 x0 x1)) x2) = (d2 x0 x1)))
  have e543 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d2 x1 x2) := fun x0 x1 x2 => (((e402 x0 (d4 x1 x2)) : (op x0 x0) = (i3 (d4 x1 x2) (d2 (d4 x1 x2) x0))).trans ((e470 x1 x2 (d2 (d4 x1 x2) x0)) : (i3 (d4 x1 x2) (d2 (d4 x1 x2) x0)) = (d2 x1 x2)))
  have e552 : ∀ (x0 x1 x2 : M), (i1 (op x0 x0) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1)) (e543 x0 x2 x1)) : (i1 (op x0 x0) x1) = (i1 (d2 x2 x1) x1)).trans ((e77 x2 x1) : (i1 (d2 x2 x1) x1) = x2))
  intro ua ub
  exact (e552 ua ua ua).symm.trans (e552 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x0 (op x1 x1)) (op x0 x1))) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
