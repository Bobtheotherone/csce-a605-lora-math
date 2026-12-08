import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x0) (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x0) (op x2 x0)) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := (((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op (op c900 c900) (op c900 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op c900 c900) h) c900)))) s2_4) : (op c900 (op c900 (op (op (op c900 c900) (op c900 c900)) c900))) = (op c900 (op c900 (op (op (op c900 c900) (op c901 c901)) c900))))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op h (op c901 c901)) c900)))) s2_4) : (op c900 (op c900 (op (op (op c900 c900) (op c901 c901)) c900))) = (op c900 (op c900 (op (op (op c901 c901) (op c901 c901)) c900))))).trans ((s2_3 c900 c901 c901) : (op c900 (op c900 (op (op (op c901 c901) (op c901 c901)) c900))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_10 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op x1 x1) x0))) = (i1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x0 (op (op h x1) x0)))) (s4_6 x1).symm) : (op x0 (op x0 (op (op x1 x1) x0))) = (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) h) x0)))) (s4_6 x1).symm) : (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) x1) x0))) = (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1))) x0))))).trans ((s4_5 x0 (i1 x1) (i1 x1)) : (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1))) x0))) = (i1 x1)))
    have s4_11 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (s4_6 x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (op (i1 x1) (i1 x1)) x0)))).trans ((s4_10 x0 (i1 x1)) : (op x0 (op x0 (op (op (i1 x1) (i1 x1)) x0))) = (i1 (i1 x1))))
    have s4_16 : (i1 (i1 c900)) = (i1 (i1 c901)) := ((((s4_11 c910 c900).symm : (i1 (i1 c900)) = (op c910 (op c910 (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s4_8) : (op c910 (op c910 (op c900 c910))) = (op c910 (op c910 (op c901 c910))))).trans ((s4_11 c910 c901) : (op c910 (op c910 (op c901 c910))) = (i1 (i1 c901))))
    have s4_18 : (i1 c900) = (i1 c901) := (((((s4_6 (i1 c900)).symm : (i1 c900) = (op (i1 (i1 c900)) (i1 (i1 c900)))).trans ((congrArg (fun (h : M) => (op h (i1 (i1 c900)))) s4_16) : (op (i1 (i1 c900)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c900))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 c901)) h)) s4_16) : (op (i1 (i1 c901)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c901))))).trans ((s4_6 (i1 c901)) : (op (i1 (i1 c901)) (i1 (i1 c901))) = (i1 c901)))
    have s4_19 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_18) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_18) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_19 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_12 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s6_16 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op x1 x1) x0))) = (i1 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x0 (op (op h x1) x0)))) (s6_8 x1).symm) : (op x0 (op x0 (op (op x1 x1) x0))) = (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) h) x0)))) (s6_8 x1).symm) : (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) x1) x0))) = (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1))) x0))))).trans ((s6_7 x0 (i1 x1) (i1 x1)) : (op x0 (op x0 (op (op (op (i1 x1) (i1 x1)) (op (i1 x1) (i1 x1))) x0))) = (i1 x1)))
    have s6_20 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (s6_8 x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (op (i1 x1) (i1 x1)) x0)))).trans ((s6_16 x0 (i1 x1)) : (op x0 (op x0 (op (op (i1 x1) (i1 x1)) x0))) = (i1 (i1 x1))))
    have s6_26 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (i1 (i1 (i2 x1 x0))) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (s6_10 x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (i2 x1 x0) x0)))).trans ((s6_20 x0 (i2 x1 x0)) : (op x0 (op x0 (op (i2 x1 x0) x0))) = (i1 (i1 (i2 x1 x0)))))
    have s6_33 : (i1 (i1 (i2 c900 c910))) = (i1 (i1 (i2 c901 c910))) := ((((s6_26 c910 c900).symm : (i1 (i1 (i2 c900 c910))) = (op c910 (op c910 c900))).trans ((congrArg (fun (h : M) => (op c910 h)) s6_12) : (op c910 (op c910 c900)) = (op c910 (op c910 c901)))).trans ((s6_26 c910 c901) : (op c910 (op c910 c901)) = (i1 (i1 (i2 c901 c910)))))
    have s6_44 : (i1 (i2 c900 c910)) = (i1 (i2 c901 c910)) := (((((s6_8 (i1 (i2 c900 c910))).symm : (i1 (i2 c900 c910)) = (op (i1 (i1 (i2 c900 c910))) (i1 (i1 (i2 c900 c910))))).trans ((congrArg (fun (h : M) => (op h (i1 (i1 (i2 c900 c910))))) s6_33) : (op (i1 (i1 (i2 c900 c910))) (i1 (i1 (i2 c900 c910)))) = (op (i1 (i1 (i2 c901 c910))) (i1 (i1 (i2 c900 c910)))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 (i2 c901 c910))) h)) s6_33) : (op (i1 (i1 (i2 c901 c910))) (i1 (i1 (i2 c900 c910)))) = (op (i1 (i1 (i2 c901 c910))) (i1 (i1 (i2 c901 c910)))))).trans ((s6_8 (i1 (i2 c901 c910))) : (op (i1 (i1 (i2 c901 c910))) (i1 (i1 (i2 c901 c910)))) = (i1 (i2 c901 c910))))
    have s6_48 : (i2 c900 c910) = (i2 c901 c910) := (((((s6_8 (i2 c900 c910)).symm : (i2 c900 c910) = (op (i1 (i2 c900 c910)) (i1 (i2 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (i1 (i2 c900 c910)))) s6_44) : (op (i1 (i2 c900 c910)) (i1 (i2 c900 c910))) = (op (i1 (i2 c901 c910)) (i1 (i2 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 (i2 c901 c910)) h)) s6_44) : (op (i1 (i2 c901 c910)) (i1 (i2 c900 c910))) = (op (i1 (i2 c901 c910)) (i1 (i2 c901 c910))))).trans ((s6_8 (i2 c901 c910)) : (op (i1 (i2 c901 c910)) (i1 (i2 c901 c910))) = (i2 c901 c910)))
    have s6_50 : c900 = c901 := ((((s6_10 c900 c910).symm : c900 = (op (i2 c900 c910) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s6_48) : (op (i2 c900 c910) c910) = (op (i2 c901 c910) c910))).trans ((s6_10 c901 c910) : (op (i2 c901 c910) c910) = c901))
    exact (s6_50 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))) = x1)
  have e17 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e19 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e39 x0 x1).symm : (op (op x0 x0) (op x1 x0)) = (d1 x0 x1))
  have e52 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x0 (i2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e17 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op (i2 x1 x0) x0))).trans ((e40 x0 (i2 x1 x0)) : (op (op x0 x0) (op (i2 x1 x0) x0)) = (d1 x0 (i2 x1 x0))))
  have e72 : ∀ (x0 x1 : M), (d1 x0 (i2 (i3 x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => (((e52 x0 (i3 x1 (op x0 x0))).symm : (d1 x0 (i2 (i3 x1 (op x0 x0)) x0)) = (op (op x0 x0) (i3 x1 (op x0 x0)))).trans ((e19 (op x0 x0) x1) : (op (op x0 x0) (i3 x1 (op x0 x0))) = x1))
  obtain ⟨d2, e90⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (i3 x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (i2 (i3 x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e92 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e90 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d1 x0 (i2 (i3 x1 (op x0 x0)) x0))).trans ((e72 x0 x1) : (d1 x0 (i2 (i3 x1 (op x0 x0)) x0)) = x1))
  have e131 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x2) x0))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x0 (op (d1 x1 h) x0)))) (e18 x2 x1).symm) : (op x0 (op x0 (op (d1 x1 x2) x0))) = (op x0 (op x0 (op (d1 x1 (i2 (op x2 x1) x1)) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e52 x1 (op x2 x1)).symm) : (op x0 (op x0 (op (d1 x1 (i2 (op x2 x1) x1)) x0))) = (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))))).trans ((e14 x0 x1 x2) : (op x0 (op x0 (op (op (op x1 x1) (op x2 x1)) x0))) = x1))
  have e152 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e92 x2 x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (d1 x2 (d2 x1 x2)) x0)))).trans ((e131 x0 x2 (d2 x1 x2)) : (op x0 (op x0 (op (d1 x2 (d2 x1 x2)) x0))) = x2))
  intro ua ub
  exact (e152 ua ua ua).symm.trans (e152 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x0) (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
