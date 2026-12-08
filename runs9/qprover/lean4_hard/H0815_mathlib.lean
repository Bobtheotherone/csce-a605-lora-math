import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x2 x0)) (op (op x0 x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x2 x0)) (op (op x0 x1) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x1 x2)) (op (op x2 x0) x2)) x0) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x2 x0) x2)) x0)) (s2_3 x2 x0 x1).symm) : (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = (op (op (op x0 (op (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2)) (op (op x2 x0) x2)) x0)).trans ((s2_3 x0 (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2) : (op (op (op x0 (op (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2)) (op (op x2 x0) x2)) x0) = x2))
    have s2_11 : c900 = c901 := ((((s2_9 c910 c900 c900).symm : c900 = (op (op (op c910 c900) (op (op c900 c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) h) c910)) s2_4) : (op (op (op c910 c900) (op (op c900 c910) c900)) c910) = (op (op (op c910 c900) (op (op c901 c910) c901)) c910))).trans ((s2_9 c910 c900 c901) : (op (op (op c910 c900) (op (op c901 c910) c901)) c910) = c901))
    exact (s2_11 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x1 x2)) (op (op x2 x0) x2)) x0) = x2)
    have s6_8 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s6_12 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s6_29 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x2 x0) x2)) x0)) (s6_7 x2 x0 x1).symm) : (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = (op (op (op x0 (op (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2)) (op (op x2 x0) x2)) x0)).trans ((s6_7 x0 (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2) : (op (op (op x0 (op (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2)) (op (op x2 x0) x2)) x0) = x2))
    have s6_33 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (s6_8 x2 x0).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0)).trans ((s6_29 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0) = (i1 x2 x0)))
    have s6_47 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_33 c910 c910 c900).symm : (i1 c900 c910) = (op (op (op c910 c910) c900) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s6_12) : (op (op (op c910 c910) c900) c910) = (op (op (op c910 c910) c901) c910))).trans ((s6_33 c910 c910 c901) : (op (op (op c910 c910) c901) c910) = (i1 c901 c910)))
    have s6_50 : c900 = c901 := (((((s6_8 c900 c910).symm : c900 = (op (op (i1 c900 c910) c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (i1 c900 c910))) s6_47) : (op (op (i1 c900 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) c910) h)) s6_47) : (op (op (i1 c901 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c901 c910)))).trans ((s6_8 c901 c910) : (op (op (i1 c901 c910) c910) (i1 c901 c910)) = c901))
    exact (s6_50 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x1 x1) x0) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x1 x1) x0) x1) x0 (e6 x1 (op (op x1 x1) x0))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c910 c911) c900) = (op (op c910 c911) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x1 x2)) (op (op x2 x0) x2)) x0) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s8_16 : (op (op c910 c911) c900) = (op (op c910 c911) c901) := (hyp : (op (op c910 c911) c900) = (op (op c910 c911) c901))
    have s8_39 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x2 x0) x2)) x0)) (s8_9 x2 x0 x1).symm) : (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = (op (op (op x0 (op (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2)) (op (op x2 x0) x2)) x0)).trans ((s8_9 x0 (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2) : (op (op (op x0 (op (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2)) (op (op x2 x0) x2)) x0) = x2))
    have s8_45 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (s8_10 x2 x0).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0)).trans ((s8_39 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0) = (i1 x2 x0)))
    have s8_63 : (i1 c900 c910) = (i1 c901 c910) := ((((s8_45 c910 c911 c900).symm : (i1 c900 c910) = (op (op (op c910 c911) c900) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s8_16) : (op (op (op c910 c911) c900) c910) = (op (op (op c910 c911) c901) c910))).trans ((s8_45 c910 c911 c901) : (op (op (op c910 c911) c901) c910) = (i1 c901 c910)))
    have s8_67 : c900 = c901 := (((((s8_10 c900 c910).symm : c900 = (op (op (i1 c900 c910) c910) (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (i1 c900 c910))) s8_63) : (op (op (i1 c900 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 c910) c910) h)) s8_63) : (op (op (i1 c901 c910) c910) (i1 c900 c910)) = (op (op (i1 c901 c910) c910) (i1 c901 c910)))).trans ((s8_10 c901 c910) : (op (op (i1 c901 c910) c910) (i1 c901 c910)) = c901))
    exact (s8_67 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 x2) (i4 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x2) x0)) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op (op x1 x2) x0) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op (op x1 x2) x0) x1 x2) x0 (e8 x1 x2 (op (op x1 x2) x0))
  have e10 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x1 x2)) (op (op x2 x0) x2)) x0) = x2)
  have e11 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  have e15 : ∀ (x0 x1 : M), (op (op x0 x0) (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 x0) (i3 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => ((e7 x1 x0) : (i3 (op (op x0 x0) x1) x0) = x1)
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (i4 x2 x0 x1)) = x2 := fun x0 x1 x2 => ((e8 x0 x1 x2) : (op (op x0 x1) (i4 x2 x0 x1)) = x2)
  have e18 : ∀ (x0 x1 x2 : M), (i4 (op (op x0 x1) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e9 x2 x0 x1) : (i4 (op (op x0 x1) x2) x0 x1) = x2)
  have e28 : ∀ (x0 x1 x2 : M), (op x0 (i4 x1 (op x2 x2) (i3 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i4 x1 (op x2 x2) (i3 x0 x2)))) (e15 x2 x0).symm) : (op x0 (i4 x1 (op x2 x2) (i3 x0 x2))) = (op (op (op x2 x2) (i3 x0 x2)) (i4 x1 (op x2 x2) (i3 x0 x2)))).trans ((e17 (op x2 x2) (i3 x0 x2) x1) : (op (op (op x2 x2) (i3 x0 x2)) (i4 x1 (op x2 x2) (i3 x0 x2))) = x1))
  have e29 : ∀ (x0 x1 : M), (i4 x0 x1 x1) = (i3 x0 x1) := fun x0 x1 => (((e16 x1 (i4 x0 x1 x1)).symm : (i4 x0 x1 x1) = (i3 (op (op x1 x1) (i4 x0 x1 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e17 x1 x1 x0)) : (i3 (op (op x1 x1) (i4 x0 x1 x1)) x1) = (i3 x0 x1)))
  have e37 : ∀ (x0 x1 : M), (i4 x0 (i1 x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h (i1 x0 x1) x1)) (e11 x0 x1).symm) : (i4 x0 (i1 x0 x1) x1) = (i4 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1) x1)).trans ((e18 (i1 x0 x1) x1 (i1 x0 x1)) : (i4 (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1) x1) = (i1 x0 x1)))
  have e44 : ∀ (x0 x2 x3 : M), (i4 (op x0 x3) (op x2 x2) (i3 x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(i4 h (op x2 x2) (i3 x0 x2)), (e28 x0 h x2)⟩) (i4 (op x0 x3) (op x2 x2) (i3 x0 x2)) x3 (e28 x0 (op x0 x3) x2)
  obtain ⟨d1, e45⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i4 x0 (op x0 x0) (i3 x1 x0)) := ⟨fun x0 x1 => (i4 x0 (op x0 x0) (i3 x1 x0)), fun x0 x1 => rfl⟩
  have e47 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e45 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (i4 x1 (op x1 x1) (i3 x0 x1)))).trans ((e28 x0 x1 x1) : (op x0 (i4 x1 (op x1 x1) (i3 x0 x1))) = x1))
  have e48 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e45 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (i4 (op x0 x1) (op (op x0 x1) (op x0 x1)) (i3 x0 (op x0 x1)))).trans ((e44 x0 (op x0 x1) x1) : (i4 (op x0 x1) (op (op x0 x1) (op x0 x1)) (i3 x0 (op x0 x1))) = x1))
  have e60 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (i4 x0 x1 x2) := fun x0 x1 x2 => (((e18 x1 x2 (d1 x0 (op x1 x2))).symm : (d1 x0 (op x1 x2)) = (i4 (op (op x1 x2) (d1 x0 (op x1 x2))) x1 x2)).trans ((congrArg (fun (h : M) => (i4 h x1 x2)) (e47 (op x1 x2) x0)) : (i4 (op (op x1 x2) (d1 x0 (op x1 x2))) x1 x2) = (i4 x0 x1 x2)))
  have e168 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x2 x0) x2)) x0)) (e10 x2 x0 x1).symm) : (op (op (op x0 x1) (op (op x2 x0) x2)) x0) = (op (op (op x0 (op (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2)) (op (op x2 x0) x2)) x0)).trans ((e10 x0 (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2) : (op (op (op x0 (op (op (op x2 (op x0 x1)) (op (op x1 x2) x1)) x2)) (op (op x2 x0) x2)) x0) = x2))
  have e183 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e11 x2 x0).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0)).trans ((e168 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) (op (op (i1 x2 x0) x0) (i1 x2 x0))) x0) = (i1 x2 x0)))
  have e227 : ∀ (x0 x1 : M), (i1 (i3 x0 x1) x1) = (op x0 x1) := fun x0 x1 => (((e183 x1 x1 (i3 x0 x1)).symm : (i1 (i3 x0 x1) x1) = (op (op (op x1 x1) (i3 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e15 x1 x0)) : (op (op (op x1 x1) (i3 x0 x1)) x1) = (op x0 x1)))
  have e239 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x2)) (e47 x2 x0).symm) : (op (op x0 x1) x2) = (op (op (op x2 (d1 x0 x2)) x1) x2)).trans ((e183 x2 (d1 x0 x2) x1) : (op (op (op x2 (d1 x0 x2)) x1) x2) = (i1 x1 x2)))
  have e334 : ∀ (x0 x1 x2 : M), (i1 x0 (i4 x1 x2 x0)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 x0 h)) (e60 x1 x2 x0).symm) : (i1 x0 (i4 x1 x2 x0)) = (i1 x0 (d1 x1 (op x2 x0)))).trans ((e239 x2 x0 (d1 x1 (op x2 x0))).symm : (i1 x0 (d1 x1 (op x2 x0))) = (op (op x2 x0) (d1 x1 (op x2 x0))))).trans ((e47 (op x2 x0) x1) : (op (op x2 x0) (d1 x1 (op x2 x0))) = x1))
  have e353 : ∀ (x0 x1 : M), (i1 x0 (i3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e29 x1 x0).symm) : (i1 x0 (i3 x1 x0)) = (i1 x0 (i4 x1 x0 x0))).trans ((e334 x0 x1 x0) : (i1 x0 (i4 x1 x0 x0)) = x1))
  have e354 : ∀ (x0 x1 : M), (i1 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e37 x1 x0).symm) : (i1 x0 (i1 x1 x0)) = (i1 x0 (i4 x1 (i1 x1 x0) x0))).trans ((e334 x0 x1 (i1 x1 x0)) : (i1 x0 (i4 x1 (i1 x1 x0) x0)) = x1))
  have e362 : ∀ (x0 x2 : M), (i3 (i1 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(i3 h x0), (e353 x0 h)⟩) (i3 (i1 x0 x2) x0) x2 (e353 x0 (i1 x0 x2))
  have e363 : ∀ (x0 x1 : M), (i3 (i1 x0 x1) x0) = x1 := fun x0 x1 => ((e362 x0 x1) : (i3 (i1 x0 x1) x0) = x1)
  have e394 : ∀ (x0 x1 : M), (i1 (i3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (i3 x0 x1) h)) (e353 x1 x0).symm) : (i1 (i3 x0 x1) x0) = (i1 (i3 x0 x1) (i1 x1 (i3 x0 x1)))).trans ((e354 (i3 x0 x1) x1) : (i1 (i3 x0 x1) (i1 x1 (i3 x0 x1))) = x1))
  have e395 : ∀ (x0 x1 : M), (i1 x0 x1) = (i3 x0 x1) := fun x0 x1 => (((e363 x1 (i1 x0 x1)).symm : (i1 x0 x1) = (i3 (i1 x1 (i1 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e354 x1 x0)) : (i3 (i1 x1 (i1 x0 x1)) x1) = (i3 x0 x1)))
  have e417 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((e227 x0 x0).symm : (op x0 x0) = (i1 (i3 x0 x0) x0)).trans ((e394 x0 x0) : (i1 (i3 x0 x0) x0) = x0))
  have e418 : ∀ (x0 x1 : M), (i3 x0 (i3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i3 x1 x0))) (e394 x1 x0).symm) : (i3 x0 (i3 x1 x0)) = (i3 (i1 (i3 x1 x0) x1) (i3 x1 x0))).trans ((e363 (i3 x1 x0) x1) : (i3 (i1 (i3 x1 x0) x1) (i3 x1 x0)) = x1))
  have e421 : ∀ (x0 x1 : M), (i3 x0 x1) = (d1 x0 x1) := fun x0 x1 => ((((e29 x0 x1).symm : (i3 x0 x1) = (i4 x0 x1 x1)).trans ((e60 x0 x1 x1).symm : (i4 x0 x1 x1) = (d1 x0 (op x1 x1)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e417 x1)) : (d1 x0 (op x1 x1)) = (d1 x0 x1)))
  have e433 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x0)) = x1 := fun x0 x1 => ((((e421 x0 (d1 x1 x0)).symm : (d1 x0 (d1 x1 x0)) = (i3 x0 (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e421 x1 x0).symm) : (i3 x0 (d1 x1 x0)) = (i3 x0 (i3 x1 x0)))).trans ((e418 x0 x1) : (i3 x0 (i3 x1 x0)) = x1))
  have e436 : ∀ (x0 x1 : M), (op (d1 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e433 x1 x0).symm) : (op (d1 x0 x1) x0) = (op (d1 x0 x1) (d1 x1 (d1 x0 x1)))).trans ((e47 (d1 x0 x1) x1) : (op (d1 x0 x1) (d1 x1 (d1 x0 x1))) = x1))
  have e437 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x0 x1) := fun x0 x1 => (((e433 x0 (op x0 x1)).symm : (op x0 x1) = (d1 x0 (d1 (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e48 x0 x1)) : (d1 x0 (d1 (op x0 x1) x0)) = (d1 x0 x1)))
  have e450 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op h x1)) (e436 x2 x0).symm) : (op x0 x1) = (op (op (d1 x2 x0) x2) x1)).trans ((e239 (d1 x2 x0) x2 x1) : (op (op (d1 x2 x0) x2) x1) = (i1 x2 x1))).trans ((e395 x2 x1) : (i1 x2 x1) = (i3 x2 x1))).trans ((e421 x2 x1) : (i3 x2 x1) = (d1 x2 x1)))
  have e451 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => (((e437 x0 x1).symm : (d1 x0 x1) = (op x0 x1)).trans ((e450 x0 x1 x2) : (op x0 x1) = (d1 x2 x1)))
  have e455 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e433 x0 x0).symm : x0 = (d1 x0 (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e451 x1 x0 x0).symm) : (d1 x0 (d1 x0 x0)) = (d1 x0 (d1 x1 x0)))).trans ((e433 x0 x1) : (d1 x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e455 ua ua).symm.trans (e455 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x0 x2) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x0 x2) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
