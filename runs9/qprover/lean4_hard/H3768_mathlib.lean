import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x2 (op x1 x3)) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x2 (op x1 x3)) (op x0 x0)) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op x1 (op x0 x2)) (op x3 x3)) x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op x0 (op (op (op x1 (op x0 x2)) (op x3 x3)) x0))) = x3)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op (op c900 (op c900 c900)) (op c900 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op c900 (op c900 c900)) h) c900)))) s2_4) : (op c900 (op c900 (op (op (op c900 (op c900 c900)) (op c900 c900)) c900))) = (op c900 (op c900 (op (op (op c900 (op c900 c900)) (op c901 c901)) c900))))).trans ((s2_3 c900 c900 c900 c901) : (op c900 (op c900 (op (op (op c900 (op c900 c900)) (op c901 c901)) c900))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op x1 (op x0 x2)) (op x3 x3)) x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op x0 (op (op (op x1 (op x0 x2)) (op x3 x3)) x0))) = x3)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_12 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op h (op x2 x2)) x0)))) (s4_5 x0 x0 x0 x1).symm) : (op x0 (op x0 (op (op x1 (op x2 x2)) x0))) = (op x0 (op x0 (op (op (op x0 (op x0 (op (op (op x0 (op x0 x0)) (op x1 x1)) x0))) (op x2 x2)) x0)))).trans ((s4_5 x0 x0 (op (op (op x0 (op x0 x0)) (op x1 x1)) x0) x2) : (op x0 (op x0 (op (op (op x0 (op x0 (op (op (op x0 (op x0 x0)) (op x1 x1)) x0))) (op x2 x2)) x0))) = x2))
    have s4_14 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 x2) x0))) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 h) x0)))) (s4_6 x2).symm) : (op x0 (op x0 (op (op x1 x2) x0))) = (op x0 (op x0 (op (op x1 (op (i1 x2) (i1 x2))) x0)))).trans ((s4_12 x0 x1 (i1 x2)) : (op x0 (op x0 (op (op x1 (op (i1 x2) (i1 x2))) x0))) = (i1 x2)))
    have s4_16 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (s4_6 x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (op (i1 x1) (i1 x1)) x0)))).trans ((s4_14 x0 (i1 x1) (i1 x1)) : (op x0 (op x0 (op (op (i1 x1) (i1 x1)) x0))) = (i1 (i1 x1))))
    have s4_20 : (i1 (i1 c900)) = (i1 (i1 c901)) := ((((s4_16 c910 c900).symm : (i1 (i1 c900)) = (op c910 (op c910 (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s4_8) : (op c910 (op c910 (op c900 c910))) = (op c910 (op c910 (op c901 c910))))).trans ((s4_16 c910 c901) : (op c910 (op c910 (op c901 c910))) = (i1 (i1 c901))))
    have s4_22 : (i1 c900) = (i1 c901) := (((((s4_6 (i1 c900)).symm : (i1 c900) = (op (i1 (i1 c900)) (i1 (i1 c900)))).trans ((congrArg (fun (h : M) => (op h (i1 (i1 c900)))) s4_20) : (op (i1 (i1 c900)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c900))))).trans ((congrArg (fun (h : M) => (op (i1 (i1 c901)) h)) s4_20) : (op (i1 (i1 c901)) (i1 (i1 c900))) = (op (i1 (i1 c901)) (i1 (i1 c901))))).trans ((s4_6 (i1 c901)) : (op (i1 (i1 c901)) (i1 (i1 c901))) = (i1 c901)))
    have s4_23 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_22) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_22) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_23 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e14 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op x1 (op x0 x2)) (op x3 x3)) x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op x0 (op (op (op x1 (op x0 x2)) (op x3 x3)) x0))) = x3)
  have e17 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e38 : ∀ (x0 x1 x2 x4 : M), (op x0 (op (op (op x1 (op x0 x2)) (op (op x0 x4) (op x0 x4))) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op x1 (op x0 x2)) (op h h)) x0)), (e14 x0 x1 x2 h)⟩) (op x0 (op (op (op x1 (op x0 x2)) (op (op x0 x4) (op x0 x4))) x0)) x4 (e14 x0 x1 x2 (op x0 x4))
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x0 (op x1 x0)) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op x0 (op x1 x0)) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e39 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op x1 (op x0 x1)) (op x1 x1)) x0)))).trans ((e14 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op x1 (op x0 x1)) (op x1 x1)) x0))) = x1))
  have e42 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e39 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x1) (op x0 x1))) x0))).trans ((e38 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e60 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op h (op x2 x2)) x0)))) (e17 x1 (op x0 x0)).symm) : (op x0 (op x0 (op (op x1 (op x2 x2)) x0))) = (op x0 (op x0 (op (op (op (i2 x1 (op x0 x0)) (op x0 x0)) (op x2 x2)) x0)))).trans ((e14 x0 (i2 x1 (op x0 x0)) x0 x2) : (op x0 (op x0 (op (op (op (i2 x1 (op x0 x0)) (op x0 x0)) (op x2 x2)) x0))) = x2))
  obtain ⟨d4, e97⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e98 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d4 x1 x0) := fun x0 x1 => ((e97 x1 x0).symm : (op x0 (op x0 (op x1 x0))) = (d4 x1 x0))
  have e122 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e42 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (op x0 (op x0 (op x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e98 x0 x1)) : (d1 (op x0 (op x0 (op x1 x0))) x0) = (d1 (d4 x1 x0) x0)))
  have e300 : ∀ (x0 x1 x2 : M), (d4 (op x0 (op x1 x1)) x2) = x1 := fun x0 x1 x2 => ((((e41 x2 (d4 (op x0 (op x1 x1)) x2)).symm : (d4 (op x0 (op x1 x1)) x2) = (op x2 (d1 (d4 (op x0 (op x1 x1)) x2) x2))).trans ((congrArg (fun (h : M) => (op x2 h)) (e122 x2 (op x0 (op x1 x1))).symm) : (op x2 (d1 (d4 (op x0 (op x1 x1)) x2) x2)) = (op x2 (op x2 (op (op x0 (op x1 x1)) x2))))).trans ((e60 x2 x0 x1) : (op x2 (op x2 (op (op x0 (op x1 x1)) x2))) = x1))
  have e310 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h x1)) (e17 x0 (op x2 x2)).symm) : (d4 x0 x1) = (d4 (op (i2 x0 (op x2 x2)) (op x2 x2)) x1)).trans ((e300 (i2 x0 (op x2 x2)) x2 x1) : (d4 (op (i2 x0 (op x2 x2)) (op x2 x2)) x1) = x2))
  intro ua ub
  exact (e310 ua ua ua).symm.trans (e310 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x2 (op x1 x3)) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
