import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x2 x3) x1)) (op (op x1 (op x0 x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x2 x3) x1)) (op (op x1 (op x0 x0)) x1)) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x0)) (op (op x0 (op x3 x3)) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op (op x1 x2) x0)) (op (op x0 (op x3 x3)) x0)) x0) = x3)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 c900) c900)) (op (op c900 (op c900 c900)) c900)) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op (op c900 c900) c900)) (op (op c900 h) c900)) c900)) s2_4) : (op (op (op c900 (op (op c900 c900) c900)) (op (op c900 (op c900 c900)) c900)) c900) = (op (op (op c900 (op (op c900 c900) c900)) (op (op c900 (op c901 c901)) c900)) c900))).trans ((s2_3 c900 c900 c900 c901) : (op (op (op c900 (op (op c900 c900) c900)) (op (op c900 (op c901 c901)) c900)) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x0)) (op (op x0 (op x3 x3)) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op (op x1 x2) x0)) (op (op x0 (op x3 x3)) x0)) x0) = x3)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (op x2 x2)) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x0 (op x2 x2)) x0)) x0)) (s4_5 x0 x0 x0 x1).symm) : (op (op (op x0 x1) (op (op x0 (op x2 x2)) x0)) x0) = (op (op (op x0 (op (op (op x0 (op (op x0 x0) x0)) (op (op x0 (op x1 x1)) x0)) x0)) (op (op x0 (op x2 x2)) x0)) x0)).trans ((s4_5 x0 (op x0 (op (op x0 x0) x0)) (op (op x0 (op x1 x1)) x0) x2) : (op (op (op x0 (op (op (op x0 (op (op x0 x0) x0)) (op (op x0 (op x1 x1)) x0)) x0)) (op (op x0 (op x2 x2)) x0)) x0) = x2))
    have s4_13 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op (op x0 h) x0)) x0)) (s4_6 x2).symm) : (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = (op (op (op x0 x1) (op (op x0 (op (i1 x2) (i1 x2))) x0)) x0)).trans ((s4_11 x0 x1 (i1 x2)) : (op (op (op x0 x1) (op (op x0 (op (i1 x2) (i1 x2))) x0)) x0) = (i1 x2)))
    have s4_17 : (i1 c900) = (i1 c901) := ((((s4_13 c910 c900 c900).symm : (i1 c900) = (op (op (op c910 c900) (op (op c910 c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) (op h c910)) c910)) s4_8) : (op (op (op c910 c900) (op (op c910 c900) c910)) c910) = (op (op (op c910 c900) (op (op c910 c901) c910)) c910))).trans ((s4_13 c910 c900 c901) : (op (op (op c910 c900) (op (op c910 c901) c910)) c910) = (i1 c901)))
    have s4_20 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_17) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_17) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_20 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) c910) = (op (op c901 c911) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x0)) (op (op x0 (op x3 x3)) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op (op x1 x2) x0)) (op (op x0 (op x3 x3)) x0)) x0) = x3)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_19 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (op x2 x2)) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x0 (op x2 x2)) x0)) x0)) (s6_7 x0 x0 x0 x1).symm) : (op (op (op x0 x1) (op (op x0 (op x2 x2)) x0)) x0) = (op (op (op x0 (op (op (op x0 (op (op x0 x0) x0)) (op (op x0 (op x1 x1)) x0)) x0)) (op (op x0 (op x2 x2)) x0)) x0)).trans ((s6_7 x0 (op x0 (op (op x0 x0) x0)) (op (op x0 (op x1 x1)) x0) x2) : (op (op (op x0 (op (op (op x0 (op (op x0 x0) x0)) (op (op x0 (op x1 x1)) x0)) x0)) (op (op x0 (op x2 x2)) x0)) x0) = x2))
    have s6_22 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 (op x2 x2)) x1)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (op x1 (op x2 x2)) x1)) x1)) (s6_10 x1 x0).symm) : (op (op x0 (op (op x1 (op x2 x2)) x1)) x1) = (op (op (op x1 (i2 x0 x1)) (op (op x1 (op x2 x2)) x1)) x1)).trans ((s6_19 x1 (i2 x0 x1) x2) : (op (op (op x1 (i2 x0 x1)) (op (op x1 (op x2 x2)) x1)) x1) = x2))
    have s6_28 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s6_22 x0 (op (op x1 (op x2 x2)) x1) x0).symm) : (op x0 x1) = (op (op (op x0 (op (op (op (op x1 (op x2 x2)) x1) (op x0 x0)) (op (op x1 (op x2 x2)) x1))) (op (op x1 (op x2 x2)) x1)) x1)).trans ((s6_22 (op x0 (op (op (op (op x1 (op x2 x2)) x1) (op x0 x0)) (op (op x1 (op x2 x2)) x1))) x1 x2) : (op (op (op x0 (op (op (op (op x1 (op x2 x2)) x1) (op x0 x0)) (op (op x1 (op x2 x2)) x1))) (op (op x1 (op x2 x2)) x1)) x1) = x2))
    exact (((s6_28 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_28 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x2) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) x1)) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) x1)) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x0)) (op (op x0 (op x3 x3)) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op (op x1 x2) x0)) (op (op x0 (op x3 x3)) x0)) x0) = x3)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e13 : ∀ (x0 x1 x2 : M), (op (op (i3 x0 x1 x2) x2) x1) = x0 := fun x0 x1 x2 => ((e6 x1 x2 x0) : (op (op (i3 x0 x1 x2) x2) x1) = x0)
  have e26 : ∀ (x0 x1 x2 : M), (i2 x0 (op (i3 x0 x1 x2) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (op (i3 x0 x1 x2) x2))) (e13 x0 x1 x2).symm) : (i2 x0 (op (i3 x0 x1 x2) x2)) = (i2 (op (op (i3 x0 x1 x2) x2) x1) (op (i3 x0 x1 x2) x2))).trans ((e12 (op (i3 x0 x1 x2) x2) x1) : (i2 (op (op (i3 x0 x1 x2) x2) x1) (op (i3 x0 x1 x2) x2)) = x1))
  obtain ⟨d2, e51⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i3 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i3 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e53 : ∀ (x0 x1 : M), (i2 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e51 x1 x0)) : (i2 x0 (d2 x1 x0)) = (i2 x0 (op (i3 x0 x1 x1) x1))).trans ((e26 x0 x1 x1) : (i2 x0 (op (i3 x0 x1 x1) x1)) = x1))
  have e57 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e53 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i2 x1 (d2 x0 x1)))).trans ((e11 (d2 x0 x1) x1) : (op (d2 x0 x1) (i2 x1 (d2 x0 x1))) = x1))
  have e184 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (op x2 x2)) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x0 (op x2 x2)) x0)) x0)) (e8 x0 x0 x0 x1).symm) : (op (op (op x0 x1) (op (op x0 (op x2 x2)) x0)) x0) = (op (op (op x0 (op (op (op x0 (op (op x0 x0) x0)) (op (op x0 (op x1 x1)) x0)) x0)) (op (op x0 (op x2 x2)) x0)) x0)).trans ((e8 x0 (op x0 (op (op x0 x0) x0)) (op (op x0 (op x1 x1)) x0) x2) : (op (op (op x0 (op (op (op x0 (op (op x0 x0) x0)) (op (op x0 (op x1 x1)) x0)) x0)) (op (op x0 (op x2 x2)) x0)) x0) = x2))
  obtain ⟨d3, e188⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x0 x0)) x1) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e190 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d3 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e188 x2 x0)) : (op (op (op x0 x1) (d3 x2 x0)) x0) = (op (op (op x0 x1) (op (op x0 (op x2 x2)) x0)) x0)).trans ((e184 x0 x1 x2) : (op (op (op x0 x1) (op (op x0 (op x2 x2)) x0)) x0) = x2))
  have e212 : ∀ (x0 x1 x2 : M), (op (op x0 (d3 x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d3 x1 x2)) x2)) (e11 x2 x0).symm) : (op (op x0 (d3 x1 x2)) x2) = (op (op (op x2 (i2 x0 x2)) (d3 x1 x2)) x2)).trans ((e190 x2 (i2 x0 x2) x1) : (op (op (op x2 (i2 x0 x2)) (d3 x1 x2)) x2) = x1))
  have e290 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e57 (d3 x2 x1) x0).symm) : (op x0 x1) = (op (op (d2 (d3 x2 x1) x0) (d3 x2 x1)) x1)).trans ((e212 (d2 (d3 x2 x1) x0) x2 x1) : (op (op (d2 (d3 x2 x1) x0) (d3 x2 x1)) x1) = x2))
  intro ua ub
  exact (e290 ua ua ua).symm.trans (e290 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x2 x3) x1)) (op (op x1 (op x0 x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
