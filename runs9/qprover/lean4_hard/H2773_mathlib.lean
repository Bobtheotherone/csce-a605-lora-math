import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x3) (op x1 (op x0 x0))) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x2) x3) (op x1 (op x0 x0))) x1) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) (op x0 (op x3 x3))) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op (op x0 x1) x2) (op x0 (op x3 x3))) x0) x0) x0) = x3)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op (op (op (op c900 c900) c900) (op c900 (op c900 c900))) c900) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op (op c900 c900) c900) (op c900 h)) c900) c900) c900)) s2_4) : (op (op (op (op (op (op c900 c900) c900) (op c900 (op c900 c900))) c900) c900) c900) = (op (op (op (op (op (op c900 c900) c900) (op c900 (op c901 c901))) c900) c900) c900))).trans ((s2_3 c900 c900 c900 c901) : (op (op (op (op (op (op c900 c900) c900) (op c900 (op c901 c901))) c900) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) (op x0 (op x3 x3))) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op (op x0 x1) x2) (op x0 (op x3 x3))) x0) x0) x0) = x3)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_10 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) (op x0 x3)) x0) x0) x0) = (i1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op (op x0 x1) x2) (op x0 h)) x0) x0) x0)) (s4_6 x3).symm) : (op (op (op (op (op (op x0 x1) x2) (op x0 x3)) x0) x0) x0) = (op (op (op (op (op (op x0 x1) x2) (op x0 (op (i1 x3) (i1 x3)))) x0) x0) x0)).trans ((s4_5 x0 x1 x2 (i1 x3)) : (op (op (op (op (op (op x0 x1) x2) (op x0 (op (i1 x3) (i1 x3)))) x0) x0) x0) = (i1 x3)))
    have s4_13 : (i1 c900) = (i1 c901) := ((((s4_10 c910 c900 c900 c900).symm : (i1 c900) = (op (op (op (op (op (op c910 c900) c900) (op c910 c900)) c910) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op (op c910 c900) c900) h) c910) c910) c910)) s4_8) : (op (op (op (op (op (op c910 c900) c900) (op c910 c900)) c910) c910) c910) = (op (op (op (op (op (op c910 c900) c900) (op c910 c901)) c910) c910) c910))).trans ((s4_10 c910 c900 c900 c901) : (op (op (op (op (op (op c910 c900) c900) (op c910 c901)) c910) c910) c910) = (i1 c901)))
    have s4_14 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_13) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_13) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_14 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c910) c911) = (op (op c901 c910) c911) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) (op x0 (op x3 x3))) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op (op x0 x1) x2) (op x0 (op x3 x3))) x0) x0) x0) = x3)
    have s6_10 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
    have s6_17 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 (op x2 x2))) x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h (op x1 (op x2 x2))) x1) x1) x1)) (s6_10 (op x1 x0) x0).symm) : (op (op (op (op x0 (op x1 (op x2 x2))) x1) x1) x1) = (op (op (op (op (op (op x1 x0) (i2 x0 (op x1 x0))) (op x1 (op x2 x2))) x1) x1) x1)).trans ((s6_7 x1 x0 (i2 x0 (op x1 x0)) x2) : (op (op (op (op (op (op x1 x0) (i2 x0 (op x1 x0))) (op x1 (op x2 x2))) x1) x1) x1) = x2))
    have s6_24 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (s6_17 x0 (op x1 (op x2 x2)) x0).symm) : (op (op (op x0 x1) x1) x1) = (op (op (op (op (op (op (op x0 (op (op x1 (op x2 x2)) (op x0 x0))) (op x1 (op x2 x2))) (op x1 (op x2 x2))) (op x1 (op x2 x2))) x1) x1) x1)).trans ((s6_17 (op (op (op x0 (op (op x1 (op x2 x2)) (op x0 x0))) (op x1 (op x2 x2))) (op x1 (op x2 x2))) x1 x2) : (op (op (op (op (op (op (op x0 (op (op x1 (op x2 x2)) (op x0 x0))) (op x1 (op x2 x2))) (op x1 (op x2 x2))) (op x1 (op x2 x2))) x1) x1) x1) = x2))
    exact (((s6_24 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s6_24 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i3 x3 x1 x2) x1) x2) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x2)) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) x2) (op x0 (op x3 x3))) x0) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op (op x0 x1) x2) (op x0 (op x3 x3))) x0) x0) x0) = x3)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e13 : ∀ (x0 x1 x2 : M), (op (op (i3 x0 x1 x2) x1) x2) = x0 := fun x0 x1 x2 => ((e6 x1 x2 x0) : (op (op (i3 x0 x1 x2) x1) x2) = x0)
  have e26 : ∀ (x0 x1 x2 : M), (i2 x0 (op (i3 x0 x1 x2) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 h (op (i3 x0 x1 x2) x1))) (e13 x0 x1 x2).symm) : (i2 x0 (op (i3 x0 x1 x2) x1)) = (i2 (op (op (i3 x0 x1 x2) x1) x2) (op (i3 x0 x1 x2) x1))).trans ((e12 (op (i3 x0 x1 x2) x1) x2) : (i2 (op (op (i3 x0 x1 x2) x1) x2) (op (i3 x0 x1 x2) x1)) = x2))
  obtain ⟨d2, e51⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i3 x1 x0 x0) x0) := ⟨fun x0 x1 => (op (i3 x1 x0 x0) x0), fun x0 x1 => rfl⟩
  have e53 : ∀ (x0 x1 : M), (i2 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 x0 h)) (e51 x1 x0)) : (i2 x0 (d2 x1 x0)) = (i2 x0 (op (i3 x0 x1 x1) x1))).trans ((e26 x0 x1 x1) : (i2 x0 (op (i3 x0 x1 x1) x1)) = x1))
  have e57 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e53 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d2 x0 x1) (i2 x1 (d2 x0 x1)))).trans ((e11 (d2 x0 x1) x1) : (op (d2 x0 x1) (i2 x1 (d2 x0 x1))) = x1))
  have e187 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 (op x2 x2))) x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h (op x1 (op x2 x2))) x1) x1) x1)) (e11 (op x1 x0) x0).symm) : (op (op (op (op x0 (op x1 (op x2 x2))) x1) x1) x1) = (op (op (op (op (op (op x1 x0) (i2 x0 (op x1 x0))) (op x1 (op x2 x2))) x1) x1) x1)).trans ((e8 x1 x0 (i2 x0 (op x1 x0)) x2) : (op (op (op (op (op (op x1 x0) (i2 x0 (op x1 x0))) (op x1 (op x2 x2))) x1) x1) x1) = x2))
  obtain ⟨d5, e225⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (op (op x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e226 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x1) = (d5 x0 x1) := fun x0 x1 => ((e225 x0 x1).symm : (op (op (op x0 x1) x1) x1) = (d5 x0 x1))
  have e254 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d5 (d2 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e57 x1 x0).symm) : (op (op x0 x1) x1) = (op (op (op (d2 x1 x0) x1) x1) x1)).trans ((e226 (d2 x1 x0) x1) : (op (op (op (d2 x1 x0) x1) x1) x1) = (d5 (d2 x1 x0) x1)))
  have e264 : ∀ (x0 x1 : M), (op (d5 x0 x1) x1) = (d5 (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e226 x0 x1).symm) : (op (d5 x0 x1) x1) = (op (op (op (op x0 x1) x1) x1) x1)).trans ((e226 (op x0 x1) x1) : (op (op (op (op x0 x1) x1) x1) x1) = (d5 (op x0 x1) x1)))
  have e4279 : ∀ (x0 x1 x2 : M), (d5 (op x0 (op x1 (op x2 x2))) x1) = x2 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d5 h x1)) (e57 x1 (op x0 (op x1 (op x2 x2)))).symm) : (d5 (op x0 (op x1 (op x2 x2))) x1) = (d5 (op (d2 x1 (op x0 (op x1 (op x2 x2)))) x1) x1)).trans ((e264 (d2 x1 (op x0 (op x1 (op x2 x2)))) x1).symm : (d5 (op (d2 x1 (op x0 (op x1 (op x2 x2)))) x1) x1) = (op (d5 (d2 x1 (op x0 (op x1 (op x2 x2)))) x1) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e254 (op x0 (op x1 (op x2 x2))) x1).symm) : (op (d5 (d2 x1 (op x0 (op x1 (op x2 x2)))) x1) x1) = (op (op (op (op x0 (op x1 (op x2 x2))) x1) x1) x1))).trans ((e187 x0 x1 x2) : (op (op (op (op x0 (op x1 (op x2 x2))) x1) x1) x1) = x2))
  have e4287 : ∀ (x0 x1 x2 : M), (d5 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d5 h x1)) (e57 (op x1 (op x2 x2)) x0).symm) : (d5 x0 x1) = (d5 (op (d2 (op x1 (op x2 x2)) x0) (op x1 (op x2 x2))) x1)).trans ((e4279 (d2 (op x1 (op x2 x2)) x0) x1 x2) : (d5 (op (d2 (op x1 (op x2 x2)) x0) (op x1 (op x2 x2))) x1) = x2))
  intro ua ub
  exact (e4287 ua ua ua).symm.trans (e4287 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x0) x1) (op x2 (op x3 x1))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op (op x0 x0) x1) (op x2 (op x3 x1))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
