import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op (op x2 x2) x3) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op (op x2 x2) x3) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x2 x2) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x2 x2) x3) x0))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 c900)) (op (op (op c900 c900) c900) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op (op c900 c900) c900) c910)))) s2_4) : (op c910 (op (op c900 (op c910 c900)) (op (op (op c900 c900) c900) c910))) = (op c910 (op (op c901 (op c910 c901)) (op (op (op c900 c900) c900) c910))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op (op c901 (op c910 c901)) (op (op (op c900 c900) c900) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x2 x2) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x2 x2) x3) x0))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s6_12 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s6_26 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (s6_7 (op x0 x0) x2 x0 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x0) (op (op x2 (op (op x0 x0) x2)) (op (op (op x0 x0) x0) (op x0 x0)))) x0)))).trans ((s6_7 x0 x1 x0 (op (op x2 (op (op x0 x0) x2)) (op (op (op x0 x0) x0) (op x0 x0)))) : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x0) (op (op x2 (op (op x0 x0) x2)) (op (op (op x0 x0) x0) (op x0 x0)))) x0))) = x1))
    have s6_29 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s6_8 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s6_26 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s6_44 : (i1 c900 c910) = (i1 c901 c910) := ((((s6_29 c910 c900 c910).symm : (i1 c900 c910) = (op c910 (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op c910 h)) s6_12) : (op c910 (op c900 (op c910 c910))) = (op c910 (op c901 (op c910 c910))))).trans ((s6_29 c910 c901 c910) : (op c910 (op c901 (op c910 c910))) = (i1 c901 c910)))
    have s6_47 : c900 = c901 := (((((s6_8 c900 c910).symm : c900 = (op (i1 c900 c910) (op c910 (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (op c910 (i1 c900 c910)))) s6_44) : (op (i1 c900 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op c910 h))) s6_44) : (op (i1 c901 c910) (op c910 (i1 c900 c910))) = (op (i1 c901 c910) (op c910 (i1 c901 c910))))).trans ((s6_8 c901 c910) : (op (i1 c901 c910) (op c910 (i1 c901 c910))) = c901))
    exact (s6_47 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (i3 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op x0 (op x1 x1)) x1) x0 (e6 x1 (op x0 (op x1 x1)))
  have j8 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 c911)) = (op c901 (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x2 x2) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x2 x2) x3) x0))) = x1)
    have s8_10 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s8_16 : (op c900 (op c910 c911)) = (op c901 (op c910 c911)) := (hyp : (op c900 (op c910 c911)) = (op c901 (op c910 c911)))
    have s8_35 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (s8_9 (op x0 x0) x2 x0 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x0) (op (op x2 (op (op x0 x0) x2)) (op (op (op x0 x0) x0) (op x0 x0)))) x0)))).trans ((s8_9 x0 x1 x0 (op (op x2 (op (op x0 x0) x2)) (op (op (op x0 x0) x0) (op x0 x0)))) : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x0) (op (op x2 (op (op x0 x0) x2)) (op (op (op x0 x0) x0) (op x0 x0)))) x0))) = x1))
    have s8_40 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (s8_10 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((s8_35 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s8_59 : (i1 c900 c911) = (i1 c901 c911) := ((((s8_40 c911 c900 c910).symm : (i1 c900 c911) = (op c911 (op c900 (op c910 c911)))).trans ((congrArg (fun (h : M) => (op c911 h)) s8_16) : (op c911 (op c900 (op c910 c911))) = (op c911 (op c901 (op c910 c911))))).trans ((s8_40 c911 c901 c910) : (op c911 (op c901 (op c910 c911))) = (i1 c901 c911)))
    have s8_63 : c900 = c901 := (((((s8_10 c900 c911).symm : c900 = (op (i1 c900 c911) (op c911 (i1 c900 c911)))).trans ((congrArg (fun (h : M) => (op h (op c911 (i1 c900 c911)))) s8_59) : (op (i1 c900 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c900 c911))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c911) (op c911 h))) s8_59) : (op (i1 c901 c911) (op c911 (i1 c900 c911))) = (op (i1 c901 c911) (op c911 (i1 c901 c911))))).trans ((s8_10 c901 c911) : (op (i1 c901 c911) (op c911 (i1 c901 c911))) = c901))
    exact (s8_63 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i4 x3 x1 x2) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x2))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e9 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => j8 x1 x2 (i4 (op x0 (op x1 x2)) x1 x2) x0 (e8 x1 x2 (op x0 (op x1 x2)))
  have e10 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op (op x2 x2) x3) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op (op x2 x2) x3) x0))) = x1)
  have e11 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e15 : ∀ (x0 x1 : M), (op (i3 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (i3 x0 x1) (op x1 x1)) = x0)
  have e16 : ∀ (x0 x1 : M), (i3 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op x0 (op x1 x1)) x1) = x0)
  have e17 : ∀ (x0 x1 x2 : M), (op (i4 x0 x1 x2) (op x1 x2)) = x0 := fun x0 x1 x2 => ((e8 x1 x2 x0) : (op (i4 x0 x1 x2) (op x1 x2)) = x0)
  have e18 : ∀ (x0 x1 x2 : M), (i4 (op x0 (op x1 x2)) x1 x2) = x0 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (i4 (op x0 (op x1 x2)) x1 x2) = x0)
  have e28 : ∀ (x0 x1 x2 : M), (op (i4 x0 (i3 x1 x2) (op x2 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i4 x0 (i3 x1 x2) (op x2 x2)) h)) (e15 x1 x2).symm) : (op (i4 x0 (i3 x1 x2) (op x2 x2)) x1) = (op (i4 x0 (i3 x1 x2) (op x2 x2)) (op (i3 x1 x2) (op x2 x2)))).trans ((e17 x0 (i3 x1 x2) (op x2 x2)) : (op (i4 x0 (i3 x1 x2) (op x2 x2)) (op (i3 x1 x2) (op x2 x2))) = x0))
  have e29 : ∀ (x0 x1 : M), (i4 x0 x1 x1) = (i3 x0 x1) := fun x0 x1 => (((e16 (i4 x0 x1 x1) x1).symm : (i4 x0 x1 x1) = (i3 (op (i4 x0 x1 x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e17 x0 x1 x1)) : (i3 (op (i4 x0 x1 x1) (op x1 x1)) x1) = (i3 x0 x1)))
  have e37 : ∀ (x0 x1 : M), (i4 x0 x1 (i1 x0 x1)) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i4 h x1 (i1 x0 x1))) (e11 x0 x1).symm) : (i4 x0 x1 (i1 x0 x1)) = (i4 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1))).trans ((e18 (i1 x0 x1) x1 (i1 x0 x1)) : (i4 (op (i1 x0 x1) (op x1 (i1 x0 x1))) x1 (i1 x0 x1)) = (i1 x0 x1)))
  have e44 : ∀ (x1 x2 x3 : M), (i4 (op x3 x1) (i3 x1 x2) (op x2 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(i4 h (i3 x1 x2) (op x2 x2)), (e28 h x1 x2)⟩) (i4 (op x3 x1) (i3 x1 x2) (op x2 x2)) x3 (e28 (op x3 x1) x1 x2)
  obtain ⟨d1, e45⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (i4 x0 (i3 x1 x0) (op x0 x0)) := ⟨fun x0 x1 => (i4 x0 (i3 x1 x0) (op x0 x0)), fun x0 x1 => rfl⟩
  have e47 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e45 x0 x1)) : (op (d1 x0 x1) x1) = (op (i4 x0 (i3 x1 x0) (op x0 x0)) x1)).trans ((e28 x0 x1 x0) : (op (i4 x0 (i3 x1 x0) (op x0 x0)) x1) = x0))
  have e48 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e45 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (i4 (op x0 x1) (i3 x1 (op x0 x1)) (op (op x0 x1) (op x0 x1)))).trans ((e44 x1 (op x0 x1) x0) : (i4 (op x0 x1) (i3 x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) = x0))
  have e60 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (i4 x0 x1 x2) := fun x0 x1 x2 => (((e18 (d1 x0 (op x1 x2)) x1 x2).symm : (d1 x0 (op x1 x2)) = (i4 (op (d1 x0 (op x1 x2)) (op x1 x2)) x1 x2)).trans ((congrArg (fun (h : M) => (i4 h x1 x2)) (e47 x0 (op x1 x2))) : (i4 (op (d1 x0 (op x1 x2)) (op x1 x2)) x1 x2) = (i4 x0 x1 x2)))
  have e167 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op x0 x1)) (op h x0)))) (e10 (op x0 x0) x2 x0 x0).symm) : (op x0 (op (op x1 (op x0 x1)) (op x2 x0))) = (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x0) (op (op x2 (op (op x0 x0) x2)) (op (op (op x0 x0) x0) (op x0 x0)))) x0)))).trans ((e10 x0 x1 x0 (op (op x2 (op (op x0 x0) x2)) (op (op (op x0 x0) x0) (op x0 x0)))) : (op x0 (op (op x1 (op x0 x1)) (op (op (op x0 x0) (op (op x2 (op (op x0 x0) x2)) (op (op (op x0 x0) x0) (op x0 x0)))) x0))) = x1))
  have e181 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e11 x1 x0).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0)))).trans ((e167 x0 (i1 x1 x0) x2) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
  have e230 : ∀ (x0 x1 : M), (i1 (i3 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((e181 x1 (i3 x0 x1) x1).symm : (i1 (i3 x0 x1) x1) = (op x1 (op (i3 x0 x1) (op x1 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e15 x0 x1)) : (op x1 (op (i3 x0 x1) (op x1 x1))) = (op x1 x0)))
  have e242 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e47 x2 x0).symm) : (op x0 (op x1 x2)) = (op x0 (op x1 (op (d1 x2 x0) x0)))).trans ((e181 x0 x1 (d1 x2 x0)) : (op x0 (op x1 (op (d1 x2 x0) x0))) = (i1 x1 x0)))
  have e359 : ∀ (x0 x1 x2 : M), (i1 x0 (i4 x1 x0 x2)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 x0 h)) (e60 x1 x0 x2).symm) : (i1 x0 (i4 x1 x0 x2)) = (i1 x0 (d1 x1 (op x0 x2)))).trans ((e242 (d1 x1 (op x0 x2)) x0 x2).symm : (i1 x0 (d1 x1 (op x0 x2))) = (op (d1 x1 (op x0 x2)) (op x0 x2)))).trans ((e47 x1 (op x0 x2)) : (op (d1 x1 (op x0 x2)) (op x0 x2)) = x1))
  have e383 : ∀ (x0 x1 : M), (i1 x0 (i3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e29 x1 x0).symm) : (i1 x0 (i3 x1 x0)) = (i1 x0 (i4 x1 x0 x0))).trans ((e359 x0 x1 x0) : (i1 x0 (i4 x1 x0 x0)) = x1))
  have e384 : ∀ (x0 x1 : M), (i1 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e37 x1 x0).symm) : (i1 x0 (i1 x1 x0)) = (i1 x0 (i4 x1 x0 (i1 x1 x0)))).trans ((e359 x0 x1 (i1 x1 x0)) : (i1 x0 (i4 x1 x0 (i1 x1 x0))) = x1))
  have e393 : ∀ (x0 x2 : M), (i3 (i1 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(i3 h x0), (e383 x0 h)⟩) (i3 (i1 x0 x2) x0) x2 (e383 x0 (i1 x0 x2))
  have e394 : ∀ (x0 x1 : M), (i3 (i1 x0 x1) x0) = x1 := fun x0 x1 => ((e393 x0 x1) : (i3 (i1 x0 x1) x0) = x1)
  have e429 : ∀ (x0 x1 : M), (i1 (i3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (i3 x0 x1) h)) (e383 x1 x0).symm) : (i1 (i3 x0 x1) x0) = (i1 (i3 x0 x1) (i1 x1 (i3 x0 x1)))).trans ((e384 (i3 x0 x1) x1) : (i1 (i3 x0 x1) (i1 x1 (i3 x0 x1))) = x1))
  have e430 : ∀ (x0 x1 : M), (i1 x0 x1) = (i3 x0 x1) := fun x0 x1 => (((e394 x1 (i1 x0 x1)).symm : (i1 x0 x1) = (i3 (i1 x1 (i1 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e384 x1 x0)) : (i3 (i1 x1 (i1 x0 x1)) x1) = (i3 x0 x1)))
  have e456 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((e230 x0 x0).symm : (op x0 x0) = (i1 (i3 x0 x0) x0)).trans ((e429 x0 x0) : (i1 (i3 x0 x0) x0) = x0))
  have e457 : ∀ (x0 x1 : M), (i3 x0 (i3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i3 h (i3 x1 x0))) (e429 x1 x0).symm) : (i3 x0 (i3 x1 x0)) = (i3 (i1 (i3 x1 x0) x1) (i3 x1 x0))).trans ((e394 (i3 x1 x0) x1) : (i3 (i1 (i3 x1 x0) x1) (i3 x1 x0)) = x1))
  have e460 : ∀ (x0 x1 : M), (i3 x0 x1) = (d1 x0 x1) := fun x0 x1 => ((((e29 x0 x1).symm : (i3 x0 x1) = (i4 x0 x1 x1)).trans ((e60 x0 x1 x1).symm : (i4 x0 x1 x1) = (d1 x0 (op x1 x1)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e456 x1)) : (d1 x0 (op x1 x1)) = (d1 x0 x1)))
  have e474 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x0)) = x1 := fun x0 x1 => ((((e460 x0 (d1 x1 x0)).symm : (d1 x0 (d1 x1 x0)) = (i3 x0 (d1 x1 x0))).trans ((congrArg (fun (h : M) => (i3 x0 h)) (e460 x1 x0).symm) : (i3 x0 (d1 x1 x0)) = (i3 x0 (i3 x1 x0)))).trans ((e457 x0 x1) : (i3 x0 (i3 x1 x0)) = x1))
  have e477 : ∀ (x0 x1 : M), (op x0 (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x0 x1))) (e474 x1 x0).symm) : (op x0 (d1 x0 x1)) = (op (d1 x1 (d1 x0 x1)) (d1 x0 x1))).trans ((e47 x1 (d1 x0 x1)) : (op (d1 x1 (d1 x0 x1)) (d1 x0 x1)) = x1))
  have e478 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1 x0) := fun x0 x1 => (((e474 x1 (op x0 x1)).symm : (op x0 x1) = (d1 x1 (d1 (op x0 x1) x1))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e48 x0 x1)) : (d1 x1 (d1 (op x0 x1) x1)) = (d1 x1 x0)))
  have e491 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x2 x0) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 h)) (e477 x2 x1).symm) : (op x0 x1) = (op x0 (op x2 (d1 x2 x1)))).trans ((e242 x0 x2 (d1 x2 x1)) : (op x0 (op x2 (d1 x2 x1))) = (i1 x2 x0))).trans ((e430 x2 x0) : (i1 x2 x0) = (i3 x2 x0))).trans ((e460 x2 x0) : (i3 x2 x0) = (d1 x2 x0)))
  have e492 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => (((e478 x1 x0).symm : (d1 x0 x1) = (op x1 x0)).trans ((e491 x1 x0 x2) : (op x1 x0) = (d1 x2 x1)))
  have e496 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e474 x0 x0).symm : x0 = (d1 x0 (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e492 x1 x0 x0).symm) : (d1 x0 (d1 x0 x0)) = (d1 x0 (d1 x1 x0)))).trans ((e474 x0 x1) : (d1 x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e496 ua ua).symm.trans (e496 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op (op x2 x2) x3) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
