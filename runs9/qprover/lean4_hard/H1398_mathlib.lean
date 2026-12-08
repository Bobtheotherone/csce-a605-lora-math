import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) x0) (op x1 x2)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) x0) (op x1 x2)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1)
    have s2_4 : (op (op c910 c900) c900) = (op (op c910 c901) c901) := (hyp : (op (op c910 c900) c900) = (op (op c910 c901) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) c900) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op h (op c910 c900)) c910)) s2_4) : (op (op (op (op c910 c900) c900) (op c910 c900)) c910) = (op (op (op (op c910 c901) c901) (op c910 c900)) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op (op c910 c901) c901) (op c910 c900)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i1 x2 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 x0) x0) x1) x0 (e2 x1 (op (op x1 x0) x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c900) c900) (op c910 c911)) = (op (op (op c910 c901) c901) (op c910 c911)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) x1) x0) = x1)
    have s4_8 : (op (op (op c910 c900) c900) (op c910 c911)) = (op (op (op c910 c901) c901) (op c910 c911)) := (hyp : (op (op (op c910 c900) c900) (op c910 c911)) = (op (op (op c910 c901) c901) (op c910 c911)))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s4_6 x1 x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x1)).trans ((s4_5 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x1) = (i1 x0 x1)))
    have s4_187 : c900 = c901 := ((((((s4_7 c910 c900).symm : c900 = (i1 (op (op c910 c900) c900) c910)).trans ((s4_11 (op (op c910 c900) c900) c910 c911).symm : (i1 (op (op c910 c900) c900) c910) = (op (op (op (op c910 c900) c900) (op c910 c911)) c910))).trans ((congrArg (fun (h : M) => (op h c910)) s4_8) : (op (op (op (op c910 c900) c900) (op c910 c911)) c910) = (op (op (op (op c910 c901) c901) (op c910 c911)) c910))).trans ((s4_11 (op (op c910 c901) c901) c910 c911) : (op (op (op (op c910 c901) c901) (op c910 c911)) c910) = (i1 (op (op c910 c901) c901) c910))).trans ((s4_7 c910 c901) : (i1 (op (op c910 c901) c901) c910) = c901))
    exact (s4_187 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 (i2 x3 x1 x2)) (i2 x3 x1 x2)) (op x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x0) x0) (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x0) x0) (op x1 x2))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op (op c911 c910) c910) (op c911 c900)) = (op (op (op c911 c910) c910) (op c911 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
    have s6_9 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) x1) x0) = x1)
    have s6_10 : ∀ (x0 x1 x2 : M), (op (op (op x0 (i2 x1 x0 x2)) (i2 x1 x0 x2)) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e4 x0 x2 x1) : (op (op (op x0 (i2 x1 x0 x2)) (i2 x1 x0 x2)) (op x0 x2)) = x1)
    have s6_15 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s6_8 x1 x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x1)).trans ((s6_7 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x1) = (i1 x0 x1)))
    have s6_47 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op x0 x1) := fun x0 x1 x2 => ((((s6_9 x1 (i2 x0 x1 x2)).symm : (i2 x0 x1 x2) = (i1 (op (op x1 (i2 x0 x1 x2)) (i2 x0 x1 x2)) x1)).trans ((s6_15 (op (op x1 (i2 x0 x1 x2)) (i2 x0 x1 x2)) x1 x2).symm : (i1 (op (op x1 (i2 x0 x1 x2)) (i2 x0 x1 x2)) x1) = (op (op (op (op x1 (i2 x0 x1 x2)) (i2 x0 x1 x2)) (op x1 x2)) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (s6_10 x1 x0 x2)) : (op (op (op (op x1 (i2 x0 x1 x2)) (i2 x0 x1 x2)) (op x1 x2)) x1) = (op x0 x1)))
    have s6_53 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x0)) (op x1 x0)) (op x0 x2)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 (op x1 x0)) h) (op x0 x2))) (s6_47 x1 x0 x2).symm) : (op (op (op x0 (op x1 x0)) (op x1 x0)) (op x0 x2)) = (op (op (op x0 (op x1 x0)) (i2 x1 x0 x2)) (op x0 x2))).trans ((congrArg (fun (h : M) => (op (op (op x0 h) (i2 x1 x0 x2)) (op x0 x2))) (s6_47 x1 x0 x2).symm) : (op (op (op x0 (op x1 x0)) (i2 x1 x0 x2)) (op x0 x2)) = (op (op (op x0 (i2 x1 x0 x2)) (i2 x1 x0 x2)) (op x0 x2)))).trans ((s6_10 x0 x1 x2) : (op (op (op x0 (i2 x1 x0 x2)) (i2 x1 x0 x2)) (op x0 x2)) = x1))
    have s6_59 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((((congrArg (fun (h : M) => (op h (op x1 x2))) (s6_8 x1 x0).symm) : (op x0 (op x1 x2)) = (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2))).trans ((congrArg (fun (h : M) => (op (op (op x1 (i1 x0 x1)) h) (op x1 x2))) (s6_15 x0 x1 x3).symm) : (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) = (op (op (op x1 (i1 x0 x1)) (op (op x0 (op x1 x3)) x1)) (op x1 x2)))).trans ((congrArg (fun (h : M) => (op (op (op x1 h) (op (op x0 (op x1 x3)) x1)) (op x1 x2))) (s6_15 x0 x1 x3).symm) : (op (op (op x1 (i1 x0 x1)) (op (op x0 (op x1 x3)) x1)) (op x1 x2)) = (op (op (op x1 (op (op x0 (op x1 x3)) x1)) (op (op x0 (op x1 x3)) x1)) (op x1 x2)))).trans ((s6_53 x1 (op x0 (op x1 x3)) x2) : (op (op (op x1 (op (op x0 (op x1 x3)) x1)) (op (op x0 (op x1 x3)) x1)) (op x1 x2)) = (op x0 (op x1 x3))))
    have s6_73 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (i1 x2 x1)) x3)) = (op x0 x2) := fun x0 x1 x2 x3 => (((s6_59 x0 (op x1 (i1 x2 x1)) (i1 x2 x1) x3).symm : (op x0 (op (op x1 (i1 x2 x1)) x3)) = (op x0 (op (op x1 (i1 x2 x1)) (i1 x2 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (s6_8 x1 x2)) : (op x0 (op (op x1 (i1 x2 x1)) (i1 x2 x1))) = (op x0 x2)))
    have s6_95 : ∀ (x0 x1 x2 : M), (op (op x0 (i1 x1 x0)) x2) = x1 := fun x0 x1 x2 => (((((s6_9 x0 (op (op x0 (i1 x1 x0)) x2)).symm : (op (op x0 (i1 x1 x0)) x2) = (i1 (op (op x0 (op (op x0 (i1 x1 x0)) x2)) (op (op x0 (i1 x1 x0)) x2)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (s6_73 (op x0 (op (op x0 (i1 x1 x0)) x2)) x0 x1 x2)) : (i1 (op (op x0 (op (op x0 (i1 x1 x0)) x2)) (op (op x0 (i1 x1 x0)) x2)) x0) = (i1 (op (op x0 (op (op x0 (i1 x1 x0)) x2)) x1) x0))).trans ((congrArg (fun (h : M) => (i1 (op h x1) x0)) (s6_73 x0 x0 x1 x2)) : (i1 (op (op x0 (op (op x0 (i1 x1 x0)) x2)) x1) x0) = (i1 (op (op x0 x1) x1) x0))).trans ((s6_9 x0 x1) : (i1 (op (op x0 x1) x1) x0) = x1))
    have s6_119 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s6_95 x0 x0 (i1 x2 (op x0 (i1 x0 x0)))).symm) : (op x0 x1) = (op (op (op x0 (i1 x0 x0)) (i1 x2 (op x0 (i1 x0 x0)))) x1)).trans ((s6_95 (op x0 (i1 x0 x0)) x2 x1) : (op (op (op x0 (i1 x0 x0)) (i1 x2 (op x0 (i1 x0 x0)))) x1) = x2))
    exact (((s6_119 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_119 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x2 x1) x1) (op x2 (i3 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x2 x1) x1) (op x2 x0))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x2 x1) x1) (op x2 x0))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have j12 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s12_13 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1)
    have s12_14 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
    have s12_15 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) x1) x0) = x1)
    have s12_18 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op x0 (i3 x2 x1 x0))) = x2 := fun x0 x1 x2 => ((e6 x1 x0 x2) : (op (op (op x0 x1) x1) (op x0 (i3 x2 x1 x0))) = x2)
    have s12_29 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s12_14 x1 x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x1)).trans ((s12_13 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x1) = (i1 x0 x1)))
    have s12_68 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x1)) (s12_18 x1 x2 x0).symm) : (op x0 x1) = (op (op (op (op x1 x2) x2) (op x1 (i3 x0 x2 x1))) x1)).trans ((s12_29 (op (op x1 x2) x2) x1 (i3 x0 x2 x1)) : (op (op (op (op x1 x2) x2) (op x1 (i3 x0 x2 x1))) x1) = (i1 (op (op x1 x2) x2) x1))).trans ((s12_15 x1 x2) : (i1 (op (op x1 x2) x2) x1) = x2))
    exact (((s12_68 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s12_68 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i6, e12⟩ : ∃ i6 : M → M, ∀ (x1 : M), (op (op (i6 x1) (i6 x1)) (i6 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j12 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j12 a b h) x1)⟩
  have e13 : ∀ (x0 : M), (i6 (op (op x0 x0) x0)) = x0 := fun x0 => j12 (i6 (op (op x0 x0) x0)) x0 (e12 (op (op x0 x0) x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) x1) (op x0 x2)) x0) = x1)
  have e15 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
  have e16 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) x1) x0) = x1)
  have e26 : ∀ (x0 : M), (i6 (op (op x0 x0) x0)) = x0 := fun x0 => ((e13 x0) : (i6 (op (op x0 x0) x0)) = x0)
  have e27 : ∀ (x1 : M), (op (op (i6 x1) (i6 x1)) (i6 x1)) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i6 h)) (fun (h : M) => ⟨(op (op h h) h), (e26 h)⟩) (op (op (i6 x1) (i6 x1)) (i6 x1)) x1 (e26 (i6 x1))
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e29 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e28 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e30 : ∀ (x0 : M), (i6 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i6 h)) (e28 x0)) : (i6 (d1 x0)) = (i6 (op (op x0 x0) x0))).trans ((e26 x0) : (i6 (op (op x0 x0) x0)) = x0))
  have e31 : ∀ (x0 : M), (d1 (i6 x0)) = x0 := fun x0 => (((e28 (i6 x0)) : (d1 (i6 x0)) = (op (op (i6 x0) (i6 x0)) (i6 x0))).trans ((e27 x0) : (op (op (i6 x0) (i6 x0)) (i6 x0)) = x0))
  have e40 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x3 x0)) (op x3 x0)) (op x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 h) h) (op x0 x2)), (e14 x0 h x2)⟩) (op (op (op x0 (op x3 x0)) (op x3 x0)) (op x0 x2)) x3 (e14 x0 (op x3 x0) x2)
  obtain ⟨d2, e41⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e42 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e41 x1 x0).symm : (op (op (op x0 x1) x1) (op x0 x1)) = (d2 x1 x0))
  have e43 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e41 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (op x1 x0) x0) (op x1 x0)) x1)).trans ((e14 x1 x0 x0) : (op (op (op (op x1 x0) x0) (op x1 x0)) x1) = x0))
  have e44 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e41 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x1 (op x0 x1)) (op x0 x1)) (op x1 (op x0 x1)))).trans ((e40 x1 (op x0 x1) x0) : (op (op (op x1 (op x0 x1)) (op x0 x1)) (op x1 (op x0 x1))) = x0))
  have e45 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x0)) (op x1 x0)) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e40 x0 x2 x1) : (op (op (op x0 (op x1 x0)) (op x1 x0)) (op x0 x2)) = x1)
  have e48 : ∀ (x0 x1 : M), (op (op (d1 x0) (op x0 x1)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op x0 x1)) x0)) (e29 x0).symm) : (op (op (d1 x0) (op x0 x1)) x0) = (op (op (op (op x0 x0) x0) (op x0 x1)) x0)).trans ((e14 x0 x0 x1) : (op (op (op (op x0 x0) x0) (op x0 x1)) x0) = x0))
  have e52 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = (i1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e15 x1 x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x1)).trans ((e14 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) x1) = (i1 x0 x1)))
  have e58 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op h x1) (d2 x0 x1))) (e43 x0 x1).symm) : (i1 (op x0 x1) (d2 x0 x1)) = (i1 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1))).trans ((e16 (d2 x0 x1) x1) : (i1 (op (op (d2 x0 x1) x1) x1) (d2 x0 x1)) = x1))
  have e73 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d2 x1 (d2 x0 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e43 x0 x1).symm) : (op (op x0 x1) x0) = (op (op x0 x1) (op (d2 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (op (d2 x0 x1) x1))) (e43 x0 x1).symm) : (op (op x0 x1) (op (d2 x0 x1) x1)) = (op (op (op (d2 x0 x1) x1) x1) (op (d2 x0 x1) x1)))).trans ((e42 (d2 x0 x1) x1) : (op (op (op (d2 x0 x1) x1) x1) (op (d2 x0 x1) x1)) = (d2 x1 (d2 x0 x1))))
  have e78 : ∀ (x0 x1 : M), (i1 x0 (d2 (d2 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d2 (d2 x0 x1) x1))) (e43 x0 x1).symm) : (i1 x0 (d2 (d2 x0 x1) x1)) = (i1 (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x1))).trans ((e58 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1) (d2 (d2 x0 x1) x1)) = x1))
  have e80 : ∀ (x0 x2 : M), (d2 (d2 x0 (i1 x0 x2)) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d2 (d2 x0 h) h), (e78 x0 h)⟩) (d2 (d2 x0 (i1 x0 x2)) (i1 x0 x2)) x2 (e78 x0 (i1 x0 x2))
  have e81 : ∀ (x0 x1 : M), (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => ((e80 x0 x1) : (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)) = x1)
  have e92 : ∀ (x0 x1 : M), (op (d1 x0) (op x0 x1)) = (d2 x0 x0) := fun x0 x1 => (((e44 (op (d1 x0) (op x0 x1)) x0).symm : (op (d1 x0) (op x0 x1)) = (d2 (op (op (d1 x0) (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e48 x0 x1)) : (d2 (op (op (d1 x0) (op x0 x1)) x0) x0) = (d2 x0 x0)))
  have e116 : ∀ (x0 x1 : M), (d2 (d2 x0 x0) (op x0 x1)) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e92 x0 x1).symm) : (d2 (d2 x0 x0) (op x0 x1)) = (d2 (op (d1 x0) (op x0 x1)) (op x0 x1))).trans ((e44 (d1 x0) (op x0 x1)) : (d2 (op (d1 x0) (op x0 x1)) (op x0 x1)) = (d1 x0)))
  have e183 : ∀ (x0 : M), (d2 x0 (d2 x0 x0)) = (d1 x0) := fun x0 => (((e73 x0 x0).symm : (d2 x0 (d2 x0 x0)) = (op (op x0 x0) x0)).trans ((e29 x0) : (op (op x0 x0) x0) = (d1 x0)))
  have e208 : ∀ (x0 : M), (op (d1 x0) (d2 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h (d2 x0 x0))) (e183 x0).symm) : (op (d1 x0) (d2 x0 x0)) = (op (d2 x0 (d2 x0 x0)) (d2 x0 x0))).trans ((e43 x0 (d2 x0 x0)) : (op (d2 x0 (d2 x0 x0)) (d2 x0 x0)) = x0))
  have e212 : ∀ (x0 : M), (op x0 (d2 (i6 x0) (i6 x0))) = (i6 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (d2 (i6 x0) (i6 x0)))) (e31 x0).symm) : (op x0 (d2 (i6 x0) (i6 x0))) = (op (d1 (i6 x0)) (d2 (i6 x0) (i6 x0)))).trans ((e208 (i6 x0)) : (op (d1 (i6 x0)) (d2 (i6 x0) (i6 x0))) = (i6 x0)))
  have e222 : ∀ (x0 : M), (d2 (d2 x0 x0) (i6 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (d2 (d2 x0 x0) h)) (e212 x0).symm) : (d2 (d2 x0 x0) (i6 x0)) = (d2 (d2 x0 x0) (op x0 (d2 (i6 x0) (i6 x0))))).trans ((e116 x0 (d2 (i6 x0) (i6 x0))) : (d2 (d2 x0 x0) (op x0 (d2 (i6 x0) (i6 x0)))) = (d1 x0)))
  have e225 : ∀ (x0 x1 : M), (op (op x0 (i6 x1)) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x1)) (e212 x1).symm) : (op (op x0 (i6 x1)) x1) = (op (op x0 (op x1 (d2 (i6 x1) (i6 x1)))) x1)).trans ((e52 x0 x1 (d2 (i6 x1) (i6 x1))) : (op (op x0 (op x1 (d2 (i6 x1) (i6 x1)))) x1) = (i1 x0 x1)))
  have e235 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = (op x0 (i6 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e225 x0 x1).symm) : (d2 (i1 x0 x1) x1) = (d2 (op (op x0 (i6 x1)) x1) x1)).trans ((e44 (op x0 (i6 x1)) x1) : (d2 (op (op x0 (i6 x1)) x1) x1) = (op x0 (i6 x1))))
  have e241 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (op x0 (i6 x1)) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op h (op x1 x2))) (e15 x1 x0).symm) : (op x0 (op x1 x2)) = (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2))).trans ((congrArg (fun (h : M) => (op (op (op x1 (i1 x0 x1)) h) (op x1 x2))) (e225 x0 x1).symm) : (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (op x1 x2)) = (op (op (op x1 (i1 x0 x1)) (op (op x0 (i6 x1)) x1)) (op x1 x2)))).trans ((congrArg (fun (h : M) => (op (op (op x1 h) (op (op x0 (i6 x1)) x1)) (op x1 x2))) (e225 x0 x1).symm) : (op (op (op x1 (i1 x0 x1)) (op (op x0 (i6 x1)) x1)) (op x1 x2)) = (op (op (op x1 (op (op x0 (i6 x1)) x1)) (op (op x0 (i6 x1)) x1)) (op x1 x2)))).trans ((e45 x1 (op x0 (i6 x1)) x2) : (op (op (op x1 (op (op x0 (i6 x1)) x1)) (op (op x0 (i6 x1)) x1)) (op x1 x2)) = (op x0 (i6 x1))))
  have e264 : ∀ (x0 x1 : M), (op x0 x1) = (i6 x0) := fun x0 x1 => (((((e16 x0 (op x0 x1)).symm : (op x0 x1) = (i1 (op (op x0 (op x0 x1)) (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e241 (op x0 (op x0 x1)) x0 x1)) : (i1 (op (op x0 (op x0 x1)) (op x0 x1)) x0) = (i1 (op (op x0 (op x0 x1)) (i6 x0)) x0))).trans ((congrArg (fun (h : M) => (i1 (op h (i6 x0)) x0)) (e241 x0 x0 x1)) : (i1 (op (op x0 (op x0 x1)) (i6 x0)) x0) = (i1 (op (op x0 (i6 x0)) (i6 x0)) x0))).trans ((e16 x0 (i6 x0)) : (i1 (op (op x0 (i6 x0)) (i6 x0)) x0) = (i6 x0)))
  have e279 : ∀ (x0 x1 : M), (i6 (d2 x0 x1)) = x0 := fun x0 x1 => (((e264 (d2 x0 x1) x1).symm : (i6 (d2 x0 x1)) = (op (d2 x0 x1) x1)).trans ((e43 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e285 : ∀ (x0 x1 : M), (d2 x0 (i1 x0 x1)) = (i6 x1) := fun x0 x1 => (((e279 (d2 x0 (i1 x0 x1)) (i1 x0 x1)).symm : (d2 x0 (i1 x0 x1)) = (i6 (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1)))).trans ((congrArg (fun (h : M) => (i6 h)) (e81 x0 x1)) : (i6 (d2 (d2 x0 (i1 x0 x1)) (i1 x0 x1))) = (i6 x1)))
  have e288 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => ((((e279 (d2 x0 x0) (i6 x0)).symm : (d2 x0 x0) = (i6 (d2 (d2 x0 x0) (i6 x0)))).trans ((congrArg (fun (h : M) => (i6 h)) (e222 x0)) : (i6 (d2 (d2 x0 x0) (i6 x0))) = (i6 (d1 x0)))).trans ((e30 x0) : (i6 (d1 x0)) = x0))
  have e290 : ∀ (x0 x1 : M), (i1 x0 x1) = (i6 (i6 x0)) := fun x0 x1 => ((((e279 (i1 x0 x1) x1).symm : (i1 x0 x1) = (i6 (d2 (i1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i6 h)) (e235 x0 x1)) : (i6 (d2 (i1 x0 x1) x1)) = (i6 (op x0 (i6 x1))))).trans ((congrArg (fun (h : M) => (i6 h)) (e264 x0 (i6 x1))) : (i6 (op x0 (i6 x1))) = (i6 (i6 x0))))
  have e299 : ∀ (x0 : M), (i6 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i6 h)) (e288 x0).symm) : (i6 x0) = (i6 (d2 x0 x0))).trans ((e279 x0 x0) : (i6 (d2 x0 x0)) = x0))
  have e301 : ∀ (x0 x1 : M), (d2 x0 x1) = x0 := fun x0 x1 => (((e299 (d2 x0 x1)).symm : (d2 x0 x1) = (i6 (d2 x0 x1))).trans ((e279 x0 x1) : (i6 (d2 x0 x1)) = x0))
  have e302 : ∀ (x0 x1 : M), (i1 x0 x1) = x0 := fun x0 x1 => ((((e290 x0 x1) : (i1 x0 x1) = (i6 (i6 x0))).trans ((congrArg (fun (h : M) => (i6 h)) (e299 x0)) : (i6 (i6 x0)) = (i6 x0))).trans ((e299 x0) : (i6 x0) = x0))
  have e303 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e301 x0 x0).symm : x0 = (d2 x0 x0)).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e302 x0 x1).symm) : (d2 x0 x0) = (d2 x0 (i1 x0 x1)))).trans ((e285 x0 x1) : (d2 x0 (i1 x0 x1)) = (i6 x1))).trans ((e299 x1) : (i6 x1) = x1))
  intro ua ub
  exact (e303 ua ua).symm.trans (e303 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) x0) (op x1 x2)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
