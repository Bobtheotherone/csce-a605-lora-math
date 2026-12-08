import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op (op x1 (op (op x0 x0) x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op (op x1 (op (op x0 x0) x0)) x1)) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op x0 (op (op x3 x3) x3)) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op (op x0 (op (op x3 x3) x3)) x0)) x0) = x3)
    have s2_4 : (op (op c900 c900) c900) = (op (op c901 c901) c901) := (hyp : (op (op c900 c900) c900) = (op (op c901 c901) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op c900 c900)) (op (op c900 (op (op c900 c900) c900)) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op c900 c900)) (op (op c900 h) c900)) c900)) s2_4) : (op (op (op c900 (op c900 c900)) (op (op c900 (op (op c900 c900) c900)) c900)) c900) = (op (op (op c900 (op c900 c900)) (op (op c900 (op (op c901 c901) c901)) c900)) c900))).trans ((s2_3 c900 c900 c900 c901) : (op (op (op c900 (op c900 c900)) (op (op c900 (op (op c901 c901) c901)) c900)) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (op (i1 x1) (i1 x1)) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c911 c900 c901 : M), (op c910 (op c911 c900)) = (op c910 (op c911 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op x0 (op (op x3 x3) x3)) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op (op x0 (op (op x3 x3) x3)) x0)) x0) = x3)
    have s4_6 : ∀ (x0 : M), (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (op (i1 x0) (i1 x0)) (i1 x0)) = x0)
    have s4_8 : (op c910 (op c911 c900)) = (op c910 (op c911 c901)) := (hyp : (op c910 (op c911 c900)) = (op c910 (op c911 c901)))
    have s4_10 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) x0) = (i1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x2)) (op (op x0 h) x0)) x0)) (s4_6 x3).symm) : (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) x0) = (op (op (op x0 (op x1 x2)) (op (op x0 (op (op (i1 x3) (i1 x3)) (i1 x3))) x0)) x0)).trans ((s4_5 x0 x1 x2 (i1 x3)) : (op (op (op x0 (op x1 x2)) (op (op x0 (op (op (i1 x3) (i1 x3)) (i1 x3))) x0)) x0) = (i1 x3)))
    have s4_14 : (i1 (op c911 c900)) = (i1 (op c911 c901)) := ((((s4_10 c910 c900 c900 (op c911 c900)).symm : (i1 (op c911 c900)) = (op (op (op c910 (op c900 c900)) (op (op c910 (op c911 c900)) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c900 c900)) (op h c910)) c910)) s4_8) : (op (op (op c910 (op c900 c900)) (op (op c910 (op c911 c900)) c910)) c910) = (op (op (op c910 (op c900 c900)) (op (op c910 (op c911 c901)) c910)) c910))).trans ((s4_10 c910 c900 c900 (op c911 c901)) : (op (op (op c910 (op c900 c900)) (op (op c910 (op c911 c901)) c910)) c910) = (i1 (op c911 c901))))
    have s4_16 : (op c911 c900) = (op c911 c901) := ((((((s4_6 (op c911 c900)).symm : (op c911 c900) = (op (op (i1 (op c911 c900)) (i1 (op c911 c900))) (i1 (op c911 c900)))).trans ((congrArg (fun (h : M) => (op (op h (i1 (op c911 c900))) (i1 (op c911 c900)))) s4_14) : (op (op (i1 (op c911 c900)) (i1 (op c911 c900))) (i1 (op c911 c900))) = (op (op (i1 (op c911 c901)) (i1 (op c911 c900))) (i1 (op c911 c900))))).trans ((congrArg (fun (h : M) => (op (op (i1 (op c911 c901)) h) (i1 (op c911 c900)))) s4_14) : (op (op (i1 (op c911 c901)) (i1 (op c911 c900))) (i1 (op c911 c900))) = (op (op (i1 (op c911 c901)) (i1 (op c911 c901))) (i1 (op c911 c900))))).trans ((congrArg (fun (h : M) => (op (op (i1 (op c911 c901)) (i1 (op c911 c901))) h)) s4_14) : (op (op (i1 (op c911 c901)) (i1 (op c911 c901))) (i1 (op c911 c900))) = (op (op (i1 (op c911 c901)) (i1 (op c911 c901))) (i1 (op c911 c901))))).trans ((s4_6 (op c911 c901)) : (op (op (i1 (op c911 c901)) (i1 (op c911 c901))) (i1 (op c911 c901))) = (op c911 c901)))
    have s4_17 : (i1 c900) = (i1 c901) := ((((s4_10 c911 c900 c900 c900).symm : (i1 c900) = (op (op (op c911 (op c900 c900)) (op (op c911 c900) c911)) c911)).trans ((congrArg (fun (h : M) => (op (op (op c911 (op c900 c900)) (op h c911)) c911)) s4_16) : (op (op (op c911 (op c900 c900)) (op (op c911 c900) c911)) c911) = (op (op (op c911 (op c900 c900)) (op (op c911 c901) c911)) c911))).trans ((s4_10 c911 c900 c900 c901) : (op (op (op c911 (op c900 c900)) (op (op c911 c901) c911)) c911) = (i1 c901)))
    have s4_18 : c900 = c901 := ((((((s4_6 c900).symm : c900 = (op (op (i1 c900) (i1 c900)) (i1 c900))).trans ((congrArg (fun (h : M) => (op (op h (i1 c900)) (i1 c900))) s4_17) : (op (op (i1 c900) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c900)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) h) (i1 c900))) s4_17) : (op (op (i1 c901) (i1 c900)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (op (i1 c901) (i1 c901)) h)) s4_17) : (op (op (i1 c901) (i1 c901)) (i1 c900)) = (op (op (i1 c901) (i1 c901)) (i1 c901)))).trans ((s4_6 c901) : (op (op (i1 c901) (i1 c901)) (i1 c901)) = c901))
    exact (s4_18 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op x1 (op x2 (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x2 x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x2 x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op x0 (op (op x3 x3) x3)) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op (op x0 (op (op x3 x3) x3)) x0)) x0) = x3)
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (i2 x2 x0 x1))) = x2 := fun x0 x1 x2 => ((e4 x0 x1 x2) : (op x0 (op x1 (i2 x2 x0 x1))) = x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (i2 x0 x1 x0)) := ⟨fun x0 x1 => (op x0 (i2 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x1 (i2 x1 x0 x1)))).trans ((e9 x0 x1 x1) : (op x0 (op x1 (i2 x1 x0 x1))) = x1))
  have e54 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op x0 (d1 x3)) x0)) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x2)) (op (op x0 h) x0)) x0)) (e13 x3).symm) : (op (op (op x0 (op x1 x2)) (op (op x0 (d1 x3)) x0)) x0) = (op (op (op x0 (op x1 x2)) (op (op x0 (op (op x3 x3) x3)) x0)) x0)).trans ((e6 x0 x1 x2 x3) : (op (op (op x0 (op x1 x2)) (op (op x0 (op (op x3 x3) x3)) x0)) x0) = x3))
  have e61 : ∀ (x0 x1 x2 x4 : M), (d1 (op (op (op x0 (op x1 x2)) (op (op x0 x4) x0)) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op x0 (op x1 x2)) (op (op x0 h) x0)) x0)) (fun (h : M) => ⟨(d1 h), (e54 x0 x1 x2 h)⟩) (d1 (op (op (op x0 (op x1 x2)) (op (op x0 x4) x0)) x0)) x4 (e54 x0 x1 x2 (op (op (op x0 (op x1 x2)) (op (op x0 x4) x0)) x0))
  have e62 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) x0)) = x3 := fun x0 x1 x2 x3 => ((e61 x0 x1 x2 x3) : (d1 (op (op (op x0 (op x1 x2)) (op (op x0 x3) x0)) x0)) = x3)
  have e116 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 (op x1 x2)) (d1 x0)) x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op (op (op x0 (op x1 x2)) h) x0))) (e13 x0).symm) : (d1 (op (op (op x0 (op x1 x2)) (d1 x0)) x0)) = (d1 (op (op (op x0 (op x1 x2)) (op (op x0 x0) x0)) x0))).trans ((e62 x0 x1 x2 x0) : (d1 (op (op (op x0 (op x1 x2)) (op (op x0 x0) x0)) x0)) = x0))
  have e136 : ∀ (x0 x1 : M), (d1 (op (op (op x0 x1) (d1 x0)) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op (op (op x0 h) (d1 x0)) x0))) (e21 x0 x1).symm) : (d1 (op (op (op x0 x1) (d1 x0)) x0)) = (d1 (op (op (op x0 (op x0 (d2 x1 x0))) (d1 x0)) x0))).trans ((e116 x0 x0 (d2 x1 x0)) : (d1 (op (op (op x0 (op x0 (d2 x1 x0))) (d1 x0)) x0)) = x0))
  have e169 : ∀ (x0 x1 : M), (d1 (op (op x0 (d1 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op (op h (d1 x1)) x1))) (e21 x1 x0).symm) : (d1 (op (op x0 (d1 x1)) x1)) = (d1 (op (op (op x1 (d2 x0 x1)) (d1 x1)) x1))).trans ((e136 x1 (d2 x0 x1)) : (d1 (op (op (op x1 (d2 x0 x1)) (d1 x1)) x1)) = x1))
  have e195 : ∀ (x0 x1 : M), (d1 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h x1))) (e54 (d1 x1) x0 x0 x0).symm) : (d1 (op x0 x1)) = (d1 (op (op (op (op (d1 x1) (op x0 x0)) (op (op (d1 x1) (d1 x0)) (d1 x1))) (d1 x1)) x1))).trans ((e169 (op (op (d1 x1) (op x0 x0)) (op (op (d1 x1) (d1 x0)) (d1 x1))) x1) : (d1 (op (op (op (op (d1 x1) (op x0 x0)) (op (op (d1 x1) (d1 x0)) (d1 x1))) (d1 x1)) x1)) = x1))
  have e213 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h)) (e54 x1 x0 x0 x0).symm) : (d1 x0) = (d1 (op (op (op x1 (op x0 x0)) (op (op x1 (d1 x0)) x1)) x1))).trans ((e195 (op (op x1 (op x0 x0)) (op (op x1 (d1 x0)) x1)) x1) : (d1 (op (op (op x1 (op x0 x0)) (op (op x1 (d1 x0)) x1)) x1)) = x1))
  intro ua ub
  exact (e213 ua ua).symm.trans (e213 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op (op x1 (op (op x0 x0) x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
