import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op x0 x0) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op x0 x0) x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 (op c900 c900)) (op (op c900 c900) c900))).trans ((congrArg (fun (h : M) => (op (op c900 (op c900 c900)) (op h c900))) s2_4) : (op (op c900 (op c900 c900)) (op (op c900 c900) c900)) = (op (op c900 (op c900 c900)) (op (op c901 c901) c900)))).trans ((s2_3 c900 c900 c901) : (op (op c900 (op c900 c900)) (op (op c901 c901) c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op x2 x0)) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) (op h x0))) (s4_6 x2).symm) : (op (op x0 (op x1 x0)) (op x2 x0)) = (op (op x0 (op x1 x0)) (op (op (i1 x2) (i1 x2)) x0))).trans ((s4_5 x0 x1 (i1 x2)) : (op (op x0 (op x1 x0)) (op (op (i1 x2) (i1 x2)) x0)) = (i1 x2)))
    have s4_14 : (i1 c900) = (i1 c901) := ((((s4_10 c910 c900 c900).symm : (i1 c900) = (op (op c910 (op c900 c910)) (op c900 c910))).trans ((congrArg (fun (h : M) => (op (op c910 (op c900 c910)) h)) s4_8) : (op (op c910 (op c900 c910)) (op c900 c910)) = (op (op c910 (op c900 c910)) (op c901 c910)))).trans ((s4_10 c910 c900 c901) : (op (op c910 (op c900 c910)) (op c901 c910)) = (i1 c901)))
    have s4_17 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_14) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_14) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_17 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_9 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_17 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op x2 x2) x0))) (s6_10 x1 x0).symm) : (op (op x0 x1) (op (op x2 x2) x0)) = (op (op x0 (op (i2 x1 x0) x0)) (op (op x2 x2) x0))).trans ((s6_7 x0 (i2 x1 x0) x2) : (op (op x0 (op (i2 x1 x0) x0)) (op (op x2 x2) x0)) = x2))
    have s6_21 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (i1 x0) := fun x0 => (((s6_9 (op (op x0 x0) (op x0 x0))).symm : (op (op x0 x0) (op x0 x0)) = (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (i1 h)) (s6_17 (op x0 x0) (op x0 x0) x0)) : (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))) = (i1 x0)))
    have s6_22 : ∀ (x0 x1 : M), (op x0 (op (op x1 x1) (i1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op x1 x1) (i1 x0)))) (s6_8 x0).symm) : (op x0 (op (op x1 x1) (i1 x0))) = (op (op (i1 x0) (i1 x0)) (op (op x1 x1) (i1 x0)))).trans ((s6_17 (i1 x0) (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (op (op x1 x1) (i1 x0))) = x1))
    have s6_23 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) (op h x0))) (s6_8 x2).symm) : (op (op x0 x1) (op x2 x0)) = (op (op x0 x1) (op (op (i1 x2) (i1 x2)) x0))).trans ((s6_17 x0 x1 (i1 x2)) : (op (op x0 x1) (op (op (i1 x2) (i1 x2)) x0)) = (i1 x2)))
    have s6_29 : ∀ (x0 : M), (op x0 x0) = (i1 (i1 x0)) := fun x0 => (((s6_9 (op x0 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (s6_21 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (i1 (i1 x0))))
    have s6_35 : ∀ (x0 : M), (i1 (i1 (i1 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (s6_29 x0).symm) : (i1 (i1 (i1 x0))) = (i1 (op x0 x0))).trans ((s6_9 x0) : (i1 (op x0 x0)) = x0))
    have s6_36 : ∀ (x0 x1 : M), (op x0 (op (i1 (i1 x1)) (i1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (i1 x0)))) (s6_29 x1).symm) : (op x0 (op (i1 (i1 x1)) (i1 x0))) = (op x0 (op (op x1 x1) (i1 x0)))).trans ((s6_22 x0 x1) : (op x0 (op (op x1 x1) (i1 x0))) = x1))
    have s6_38 : ∀ (x0 x1 : M), (op x0 (op x1 (i1 x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (i1 x0)))) (s6_35 x1).symm) : (op x0 (op x1 (i1 x0))) = (op x0 (op (i1 (i1 (i1 x1))) (i1 x0)))).trans ((s6_36 x0 (i1 x1)) : (op x0 (op (i1 (i1 (i1 x1))) (i1 x0))) = (i1 x1)))
    have s6_58 : ∀ (x0 x1 x2 : M), (op (i1 x0) (op x1 x2)) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (s6_38 x2 x0).symm) : (op (i1 x0) (op x1 x2)) = (op (op x2 (op x0 (i1 x2))) (op x1 x2))).trans ((s6_23 x2 (op x0 (i1 x2)) x1) : (op (op x2 (op x0 (i1 x2))) (op x1 x2)) = (i1 x1)))
    have s6_65 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (s6_35 x0).symm) : (op x0 (op x1 x2)) = (op (i1 (i1 (i1 x0))) (op x1 x2))).trans ((s6_58 (i1 (i1 x0)) x1 x2) : (op (i1 (i1 (i1 x0))) (op x1 x2)) = (i1 x1)))
    have s6_71 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((s6_65 (i2 x1 (op x0 x0)) x0 x0).symm : (i1 x0) = (op (i2 x1 (op x0 x0)) (op x0 x0))).trans ((s6_10 x1 (op x0 x0)) : (op (i2 x1 (op x0 x0)) (op x0 x0)) = x1))
    exact (((s6_71 c900 c900).symm : c900 = (i1 c900)).trans ((s6_71 c900 c901) : (i1 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e12 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op x2 x2) x0)) = x2)
  have e15 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e17 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  obtain ⟨d1, e35⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e36 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e35 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e85 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (d1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) h)) (e36 x0).symm) : (op (op x0 (op x1 x0)) (d1 x0)) = (op (op x0 (op x1 x0)) (op (op x0 x0) x0))).trans ((e12 x0 x1 x0) : (op (op x0 (op x1 x0)) (op (op x0 x0) x0)) = x0))
  have e95 : ∀ (x0 x1 : M), (op (op x0 x1) (d1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) (d1 x0))) (e15 x1 x0).symm) : (op (op x0 x1) (d1 x0)) = (op (op x0 (op (i2 x1 x0) x0)) (d1 x0))).trans ((e85 x0 (i2 x1 x0)) : (op (op x0 (op (i2 x1 x0) x0)) (d1 x0)) = x0))
  have e113 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1))) (e17 x1 x0).symm) : (op x0 (d1 x1)) = (op (op x1 (i3 x0 x1)) (d1 x1))).trans ((e95 x1 (i3 x0 x1)) : (op (op x1 (i3 x0 x1)) (d1 x1)) = x1))
  have e129 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e15 x0 (d1 x1)).symm : x0 = (op (i2 x0 (d1 x1)) (d1 x1))).trans ((e113 (i2 x0 (d1 x1)) x1) : (op (i2 x0 (d1 x1)) (d1 x1)) = x1))
  intro ua ub
  exact (e129 ua ua).symm.trans (e129 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x2 x1)) (op (op x0 x0) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
