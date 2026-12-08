import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 x0)) (op (op (op (op x1 x2) x1) (op x2 x3)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 x0)) (op (op (op (op x1 x2) x1) (op x2 x3)) x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op c900 (op c900 c900)) (op (op (op (op c900 c900) c900) (op c900 c900)) c900))).trans ((congrArg (fun (h : M) => (op (op c900 h) (op (op (op (op c900 c900) c900) (op c900 c900)) c900))) s2_4) : (op (op c900 (op c900 c900)) (op (op (op (op c900 c900) c900) (op c900 c900)) c900)) = (op (op c900 (op c901 c901)) (op (op (op (op c900 c900) c900) (op c900 c900)) c900)))).trans ((s2_3 c900 c901 c900 c900) : (op (op c900 (op c901 c901)) (op (op (op (op c900 c900) c900) (op c900 c900)) c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = (i1 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op (op (op x0 x2) x0) (op x2 x3)) x0))) (s4_6 x1).symm) : (op (op x0 x1) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = (op (op x0 (op (i1 x1) (i1 x1))) (op (op (op (op x0 x2) x0) (op x2 x3)) x0))).trans ((s4_5 x0 (i1 x1) x2 x3) : (op (op x0 (op (i1 x1) (i1 x1))) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = (i1 x1)))
    have s4_18 : (i1 c900) = (i1 c901) := ((((s4_9 c910 c900 c900 c900).symm : (i1 c900) = (op (op c910 c900) (op (op (op (op c910 c900) c910) (op c900 c900)) c910))).trans ((congrArg (fun (h : M) => (op h (op (op (op (op c910 c900) c910) (op c900 c900)) c910))) s4_8) : (op (op c910 c900) (op (op (op (op c910 c900) c910) (op c900 c900)) c910)) = (op (op c910 c901) (op (op (op (op c910 c900) c910) (op c900 c900)) c910)))).trans ((s4_9 c910 c901 c900 c900) : (op (op c910 c901) (op (op (op (op c910 c900) c910) (op c900 c900)) c910)) = (i1 c901)))
    have s4_23 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_18) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_18) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_23 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have j8 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = x1)
    have s8_10 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s8_11 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s8_31 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) x3) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) h) x0))) (s8_12 x2 x3).symm) : (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) x3) x0)) = (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 (i2 x3 x2))) x0))).trans ((s8_9 x0 x1 x2 (i2 x3 x2)) : (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 (i2 x3 x2))) x0)) = x1))
    have s8_45 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op h x0))) (s8_12 (op (op x0 x0) x0) x2).symm) : (op (op x0 (op x1 x1)) (op x2 x0)) = (op (op x0 (op x1 x1)) (op (op (op (op x0 x0) x0) (i2 x2 (op (op x0 x0) x0))) x0))).trans ((s8_31 x0 x1 x0 (i2 x2 (op (op x0 x0) x0))) : (op (op x0 (op x1 x1)) (op (op (op (op x0 x0) x0) (i2 x2 (op (op x0 x0) x0))) x0)) = x1))
    have s8_55 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (i1 x0) := fun x0 => (((s8_11 (op (op x0 x0) (op x0 x0))).symm : (op (op x0 x0) (op x0 x0)) = (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (i1 h)) (s8_45 (op x0 x0) x0 (op x0 x0))) : (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))) = (i1 x0)))
    have s8_56 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 x0))) (s8_10 x1).symm) : (op (op x0 x1) (op x2 x0)) = (op (op x0 (op (i1 x1) (i1 x1))) (op x2 x0))).trans ((s8_45 x0 (i1 x1) x2) : (op (op x0 (op (i1 x1) (i1 x1))) (op x2 x0)) = (i1 x1)))
    have s8_57 : ∀ (x0 x1 : M), (op (op (i1 x0) (op x1 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0) (op x1 x1)) h)) (s8_10 x0).symm) : (op (op (i1 x0) (op x1 x1)) x0) = (op (op (i1 x0) (op x1 x1)) (op (i1 x0) (i1 x0)))).trans ((s8_45 (i1 x0) x1 (i1 x0)) : (op (op (i1 x0) (op x1 x1)) (op (i1 x0) (i1 x0))) = x1))
    have s8_67 : ∀ (x0 : M), (op x0 x0) = (i1 (i1 x0)) := fun x0 => (((s8_11 (op x0 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (s8_55 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (i1 (i1 x0))))
    have s8_91 : ∀ (x0 x1 : M), (op (op (i1 x0) (i1 (i1 x1))) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (i1 x0) h) x0)) (s8_67 x1).symm) : (op (op (i1 x0) (i1 (i1 x1))) x0) = (op (op (i1 x0) (op x1 x1)) x0)).trans ((s8_57 x0 x1) : (op (op (i1 x0) (op x1 x1)) x0) = x1))
    have s8_99 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (s8_91 x0 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (op (i1 x0) (i1 (i1 x2))) x0))).trans ((s8_56 x0 x1 (op (i1 x0) (i1 (i1 x2)))) : (op (op x0 x1) (op (op (i1 x0) (i1 (i1 x2))) x0)) = (i1 x1)))
    have s8_100 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((s8_99 x0 x0 (i2 x1 (op x0 x0))).symm : (i1 x0) = (op (op x0 x0) (i2 x1 (op x0 x0)))).trans ((s8_12 (op x0 x0) x1) : (op (op x0 x0) (i2 x1 (op x0 x0))) = x1))
    exact (((s8_100 c900 c900).symm : c900 = (i1 c900)).trans ((s8_100 c900 c901) : (i1 c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i4 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j8 x1 a b h) x2)⟩
  have e10 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 x3)) x0)) = x1)
  have e13 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e17 : ∀ (x0 x1 : M), (op (op x0 (i4 x1 x0)) x0) = x1 := fun x0 x1 => ((e8 x0 x1) : (op (op x0 (i4 x1 x0)) x0) = x1)
  have e102 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) x3) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) h) x0))) (e13 x2 x3).symm) : (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) x3) x0)) = (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 (i2 x3 x2))) x0))).trans ((e10 x0 x1 x2 (i2 x3 x2)) : (op (op x0 (op x1 x1)) (op (op (op (op x0 x2) x0) (op x2 (i2 x3 x2))) x0)) = x1))
  have e133 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op h x0))) (e13 (op (op x0 x0) x0) x2).symm) : (op (op x0 (op x1 x1)) (op x2 x0)) = (op (op x0 (op x1 x1)) (op (op (op (op x0 x0) x0) (i2 x2 (op (op x0 x0) x0))) x0))).trans ((e102 x0 x1 x0 (i2 x2 (op (op x0 x0) x0))) : (op (op x0 (op x1 x1)) (op (op (op (op x0 x0) x0) (i2 x2 (op (op x0 x0) x0))) x0)) = x1))
  have e162 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) h)) (e17 x0 x2).symm) : (op (op x0 (op x1 x1)) x2) = (op (op x0 (op x1 x1)) (op (op x0 (i4 x2 x0)) x0))).trans ((e133 x0 x1 (op x0 (i4 x2 x0))) : (op (op x0 (op x1 x1)) (op (op x0 (i4 x2 x0)) x0)) = x1))
  have e185 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e13 (op x0 (op x1 x1)) x0).symm : x0 = (op (op x0 (op x1 x1)) (i2 x0 (op x0 (op x1 x1))))).trans ((e162 x0 x1 (i2 x0 (op x0 (op x1 x1)))) : (op (op x0 (op x1 x1)) (i2 x0 (op x0 (op x1 x1)))) = x1))
  intro ua ub
  exact (e185 ua ua).symm.trans (e185 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 x0)) (op (op (op (op x1 x2) x1) (op x2 x3)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
