import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x0 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x0 x0)) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x2 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x2 x2)) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op c900 (op c900 c900)) c900) (op c900 c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 (op c900 c900)) c900) h) c900)) s2_4) : (op (op (op (op c900 (op c900 c900)) c900) (op c900 c900)) c900) = (op (op (op (op c900 (op c900 c900)) c900) (op c901 c901)) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op (op c900 (op c900 c900)) c900) (op c901 c901)) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 (op c910 c911)) c910) (op c900 c900)) = (op (op (op c910 (op c910 c911)) c910) (op c901 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x2 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x2 x2)) x0) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_7 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s4_8 : (op (op (op c910 (op c910 c911)) c910) (op c900 c900)) = (op (op (op c910 (op c910 c911)) c910) (op c901 c901)) := (hyp : (op (op (op c910 (op c910 c911)) c910) (op c900 c900)) = (op (op (op c910 (op c910 c911)) c910) (op c901 c901)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 x1)) x0) h) x0)) (s4_6 x2).symm) : (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = (op (op (op (op x0 (op x0 x1)) x0) (op (i1 x2) (i1 x2))) x0)).trans ((s4_5 x0 x1 (i1 x2)) : (op (op (op (op x0 (op x0 x1)) x0) (op (i1 x2) (i1 x2))) x0) = (i1 x2)))
    have s4_14 : c900 = c901 := ((((((s4_7 c900).symm : c900 = (i1 (op c900 c900))).trans ((s4_10 c910 c911 (op c900 c900)).symm : (i1 (op c900 c900)) = (op (op (op (op c910 (op c910 c911)) c910) (op c900 c900)) c910))).trans ((congrArg (fun (h : M) => (op h c910)) s4_8) : (op (op (op (op c910 (op c910 c911)) c910) (op c900 c900)) c910) = (op (op (op (op c910 (op c910 c911)) c910) (op c901 c901)) c910))).trans ((s4_10 c910 c911 (op c901 c901)) : (op (op (op (op c910 (op c910 c911)) c910) (op c901 c901)) c910) = (i1 (op c901 c901)))).trans ((s4_7 c901) : (i1 (op c901 c901)) = c901))
    exact (s4_14 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 (op x1 x2)) x1) (op (i2 x3 x1 x2) (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 (op x1 x2)) x1) (op x0 x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 (op x1 x2)) x1) (op x0 x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x2 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x2 x2)) x0) = x2)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_9 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s6_10 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) (op (i2 x2 x0 x1) (i2 x2 x0 x1))) = x2 := fun x0 x1 x2 => ((e4 x0 x1 x2) : (op (op (op x0 (op x0 x1)) x0) (op (i2 x2 x0 x1) (i2 x2 x0 x1))) = x2)
    have s6_12 : (op (op c900 c900) c910) = (op (op c901 c901) c910) := (hyp : (op (op c900 c900) c910) = (op (op c901 c901) c910))
    have s6_14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 x1)) x0) h) x0)) (s6_8 x2).symm) : (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = (op (op (op (op x0 (op x0 x1)) x0) (op (i1 x2) (i1 x2))) x0)).trans ((s6_7 x0 x1 (i1 x2)) : (op (op (op (op x0 (op x0 x1)) x0) (op (i1 x2) (i1 x2))) x0) = (i1 x2)))
    have s6_31 : ∀ (x0 x1 x2 : M), (i2 x0 x1 x2) = (op x0 x1) := fun x0 x1 x2 => ((((s6_9 (i2 x0 x1 x2)).symm : (i2 x0 x1 x2) = (i1 (op (i2 x0 x1 x2) (i2 x0 x1 x2)))).trans ((s6_14 x1 x2 (op (i2 x0 x1 x2) (i2 x0 x1 x2))).symm : (i1 (op (i2 x0 x1 x2) (i2 x0 x1 x2))) = (op (op (op (op x1 (op x1 x2)) x1) (op (i2 x0 x1 x2) (i2 x0 x1 x2))) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (s6_10 x1 x2 x0)) : (op (op (op (op x1 (op x1 x2)) x1) (op (i2 x0 x1 x2) (i2 x0 x1 x2))) x1) = (op x0 x1)))
    have s6_34 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) (op (op x2 x0) (op x2 x0))) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) x0) (op (op x2 x0) h))) (s6_31 x2 x0 x1).symm) : (op (op (op x0 (op x0 x1)) x0) (op (op x2 x0) (op x2 x0))) = (op (op (op x0 (op x0 x1)) x0) (op (op x2 x0) (i2 x2 x0 x1)))).trans ((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) x0) (op h (i2 x2 x0 x1)))) (s6_31 x2 x0 x1).symm) : (op (op (op x0 (op x0 x1)) x0) (op (op x2 x0) (i2 x2 x0 x1))) = (op (op (op x0 (op x0 x1)) x0) (op (i2 x2 x0 x1) (i2 x2 x0 x1))))).trans ((s6_10 x0 x1 x2) : (op (op (op x0 (op x0 x1)) x0) (op (i2 x2 x0 x1) (i2 x2 x0 x1))) = x2))
    have s6_38 : (op c900 c900) = (op c901 c901) := (((((s6_34 c910 c900 (op c900 c900)).symm : (op c900 c900) = (op (op (op c910 (op c910 c900)) c910) (op (op (op c900 c900) c910) (op (op c900 c900) c910)))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 c900)) c910) (op h (op (op c900 c900) c910)))) s6_12) : (op (op (op c910 (op c910 c900)) c910) (op (op (op c900 c900) c910) (op (op c900 c900) c910))) = (op (op (op c910 (op c910 c900)) c910) (op (op (op c901 c901) c910) (op (op c900 c900) c910))))).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 c900)) c910) (op (op (op c901 c901) c910) h))) s6_12) : (op (op (op c910 (op c910 c900)) c910) (op (op (op c901 c901) c910) (op (op c900 c900) c910))) = (op (op (op c910 (op c910 c900)) c910) (op (op (op c901 c901) c910) (op (op c901 c901) c910))))).trans ((s6_34 c910 c900 (op c901 c901)) : (op (op (op c910 (op c910 c900)) c910) (op (op (op c901 c901) c910) (op (op c901 c901) c910))) = (op c901 c901)))
    have s6_45 : c900 = c901 := ((((s6_9 c900).symm : c900 = (i1 (op c900 c900))).trans ((congrArg (fun (h : M) => (i1 h)) s6_38) : (i1 (op c900 c900)) = (i1 (op c901 c901)))).trans ((s6_9 c901) : (i1 (op c901 c901)) = c901))
    exact (s6_45 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e7 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => j6 x1 (i3 (op (op x0 x0) x1) x1) x0 (e6 x1 (op (op x0 x0) x1))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) (op x2 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 x1)) x0) (op x2 x2)) x0) = x2)
  have e9 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e10 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e14 : ∀ (x0 x1 : M), (i3 (op (op x0 x0) x1) x1) = x0 := fun x0 x1 => ((e7 x0 x1) : (i3 (op (op x0 x0) x1) x1) = x0)
  have e19 : ∀ (x0 x1 : M), (i3 (op x0 x1) x1) = (i1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (i3 (op h x1) x1)) (e9 x0).symm) : (i3 (op x0 x1) x1) = (i3 (op (op (i1 x0) (i1 x0)) x1) x1)).trans ((e14 (i1 x0) x1) : (i3 (op (op (i1 x0) (i1 x0)) x1) x1) = (i1 x0)))
  have e21 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 x1)) x0) (op (op x3 x0) (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) x0) (op h h)), (e8 x0 x1 h)⟩) (op (op (op x0 (op x0 x1)) x0) (op (op x3 x0) (op x3 x0))) x3 (e8 x0 x1 (op x3 x0))
  obtain ⟨d1, e22⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 x0)) x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e22 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x1 x0)) x1) (op x0 x0)) x1)).trans ((e8 x1 x0 x0) : (op (op (op (op x1 (op x1 x0)) x1) (op x0 x0)) x1) = x0))
  have e25 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e22 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op x1 (op x0 x1))) x1) (op (op x0 x1) (op x0 x1)))).trans ((e21 x1 (op x0 x1) x0) : (op (op (op x1 (op x1 (op x0 x1))) x1) (op (op x0 x1) (op x0 x1))) = x0))
  have e30 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 x1)) x0) h) x0)) (e9 x2).symm) : (op (op (op (op x0 (op x0 x1)) x0) x2) x0) = (op (op (op (op x0 (op x0 x1)) x0) (op (i1 x2) (i1 x2))) x0)).trans ((e8 x0 x1 (i1 x2)) : (op (op (op (op x0 (op x0 x1)) x0) (op (i1 x2) (i1 x2))) x0) = (i1 x2)))
  have e34 : ∀ (x0 x1 : M), (i1 (d1 x0 x1)) = (i3 x0 x1) := fun x0 x1 => (((e19 (d1 x0 x1) x1).symm : (i1 (d1 x0 x1)) = (i3 (op (d1 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (i3 h x1)) (e24 x0 x1)) : (i3 (op (d1 x0 x1) x1) x1) = (i3 x0 x1)))
  have e73 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x0) x2) = (d1 (i1 x2) x0) := fun x0 x1 x2 => (((e25 (op (op (op x0 (op x0 x1)) x0) x2) x0).symm : (op (op (op x0 (op x0 x1)) x0) x2) = (d1 (op (op (op (op x0 (op x0 x1)) x0) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e30 x0 x1 x2)) : (d1 (op (op (op (op x0 (op x0 x1)) x0) x2) x0) x0) = (d1 (i1 x2) x0)))
  have e85 : ∀ (x0 x1 x2 : M), (d1 (d1 (i1 x0) x1) x0) = (op (op x1 (op x1 x2)) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e73 x1 x2 x0).symm) : (d1 (d1 (i1 x0) x1) x0) = (d1 (op (op (op x1 (op x1 x2)) x1) x0) x0)).trans ((e25 (op (op x1 (op x1 x2)) x1) x0) : (d1 (op (op (op x1 (op x1 x2)) x1) x0) x0) = (op (op x1 (op x1 x2)) x1)))
  have e92 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d1 (d1 (d1 (i1 x2) x0) x2) x0) := fun x0 x1 x2 => (((e25 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e85 x2 x0 x1).symm) : (d1 (op (op x0 (op x0 x1)) x0) x0) = (d1 (d1 (d1 (i1 x2) x0) x2) x0)))
  have e134 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e25 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e85 x0 x0 x1).symm) : (d1 (op (op x0 (op x0 x1)) x0) x0) = (d1 (d1 (d1 (i1 x0) x0) x0) x0))).trans ((e92 x0 x2 x0).symm : (d1 (d1 (d1 (i1 x0) x0) x0) x0) = (op x0 (op x0 x2))))
  have e143 : ∀ (x0 x1 x2 : M), (d1 (i3 (i1 x0) x1) x1) = (d1 (i3 (i1 x2) x1) x1) := fun x0 x1 x2 => ((((((((congrArg (fun (h : M) => (d1 h x1)) (e34 (i1 x0) x1).symm) : (d1 (i3 (i1 x0) x1) x1) = (d1 (i1 (d1 (i1 x0) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 (i1 h) x1)) (e73 x1 x0 x0).symm) : (d1 (i1 (d1 (i1 x0) x1)) x1) = (d1 (i1 (op (op (op x1 (op x1 x0)) x1) x0)) x1))).trans ((e73 x1 x0 (op (op (op x1 (op x1 x0)) x1) x0)).symm : (d1 (i1 (op (op (op x1 (op x1 x0)) x1) x0)) x1) = (op (op (op x1 (op x1 x0)) x1) (op (op (op x1 (op x1 x0)) x1) x0)))).trans ((e134 (op (op x1 (op x1 x0)) x1) x0 x2) : (op (op (op x1 (op x1 x0)) x1) (op (op (op x1 (op x1 x0)) x1) x0)) = (op (op (op x1 (op x1 x0)) x1) (op (op (op x1 (op x1 x0)) x1) x2)))).trans ((congrArg (fun (h : M) => (op (op (op x1 (op x1 x0)) x1) h)) (e73 x1 x0 x2)) : (op (op (op x1 (op x1 x0)) x1) (op (op (op x1 (op x1 x0)) x1) x2)) = (op (op (op x1 (op x1 x0)) x1) (d1 (i1 x2) x1)))).trans ((e73 x1 x0 (d1 (i1 x2) x1)) : (op (op (op x1 (op x1 x0)) x1) (d1 (i1 x2) x1)) = (d1 (i1 (d1 (i1 x2) x1)) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e34 (i1 x2) x1)) : (d1 (i1 (d1 (i1 x2) x1)) x1) = (d1 (i3 (i1 x2) x1) x1)))
  have e190 : ∀ (x0 x1 x2 : M), (i3 (i1 x0) x1) = (i3 (i1 x2) x1) := fun x0 x1 x2 => ((((e24 (i3 (i1 x0) x1) x1).symm : (i3 (i1 x0) x1) = (op (d1 (i3 (i1 x0) x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e143 x2 x1 x0).symm) : (op (d1 (i3 (i1 x0) x1) x1) x1) = (op (d1 (i3 (i1 x2) x1) x1) x1))).trans ((e24 (i3 (i1 x2) x1) x1) : (op (d1 (i3 (i1 x2) x1) x1) x1) = (i3 (i1 x2) x1)))
  have e195 : ∀ (x0 x1 x2 : M), (i3 x0 x1) = (i3 (i1 x2) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1)) (e10 x0).symm) : (i3 x0 x1) = (i3 (i1 (op x0 x0)) x1)).trans ((e190 (op x0 x0) x1 x2) : (i3 (i1 (op x0 x0)) x1) = (i3 (i1 x2) x1)))
  have e202 : ∀ (x0 x1 x2 : M), (i3 x0 x1) = (i3 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i3 h x1)) (e10 x0).symm) : (i3 x0 x1) = (i3 (i1 (op x0 x0)) x1)).trans ((e195 x2 x1 (op x0 x0)).symm : (i3 (i1 (op x0 x0)) x1) = (i3 x2 x1)))
  have e218 : ∀ (x0 x1 x2 : M), (i1 x0) = (i3 x1 x2) := fun x0 x1 x2 => (((e19 x0 x2).symm : (i1 x0) = (i3 (op x0 x2) x2)).trans ((e202 (op x0 x2) x2 x1) : (i3 (op x0 x2) x2) = (i3 x1 x2)))
  have e227 : ∀ (x0 x1 x2 : M), (i3 x0 x1) = x2 := fun x0 x1 x2 => (((e218 (op x2 x2) x0 x1).symm : (i3 x0 x1) = (i1 (op x2 x2))).trans ((e10 x2) : (i1 (op x2 x2)) = x2))
  intro ua ub
  exact (e227 ua ua ua).symm.trans (e227 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x2)) x1) (op x0 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
