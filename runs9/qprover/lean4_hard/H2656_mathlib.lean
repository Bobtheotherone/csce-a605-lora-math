import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2))) (s2_3 x2 x3 x0).symm) : (op (op (op (op x0 x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) = (op (op (op (op (op (op (op (op (op x2 x3) x0) x2) x2) x2) x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2))).trans ((s2_3 (op (op (op (op x2 x3) x0) x2) x2) x2 x1) : (op (op (op (op (op (op (op (op (op x2 x3) x0) x2) x2) x2) x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) = x1))
    have s2_8 : c900 = c901 := ((((s2_6 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op h (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900))) s2_4) : (op (op (op (op c910 c900) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) = (op (op (op (op c910 c901) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)))).trans ((s2_6 c910 c901 c900 c900) : (op (op (op (op c910 c901) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c900 c911) c910) = (op (op c901 c911) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) x2) x2) x2)) (s4_6 x2 x0).symm) : (op (op (op (op x0 x1) x2) x2) x2) = (op (op (op (op (op x2 (i1 x0 x2)) x1) x2) x2) x2)).trans ((s4_5 x2 (i1 x0 x2) x1) : (op (op (op (op (op x2 (i1 x0 x2)) x1) x2) x2) x2) = x1))
    have s4_22 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (s4_11 x0 x0 x2).symm) : (op (op (op x0 x1) x1) x1) = (op (op (op (op (op (op (op x0 x0) x2) x2) x2) x1) x1) x1)).trans ((s4_11 (op (op (op x0 x0) x2) x2) x2 x1) : (op (op (op (op (op (op (op x0 x0) x2) x2) x2) x1) x1) x1) = x2))
    exact (((s4_22 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s4_22 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i2 x3 x1 x2) x2) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x2) x1)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x2) x1)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x2) x1) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op x0 x2) x1) x1 x2) x0 (e4 x1 x2 (op (op x0 x2) x1))
  have j6 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c900) c910) = (op (op c911 c901) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_9 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
    have s6_11 : ∀ (x0 x1 x2 : M), (i2 (op (op x0 x1) x2) x2 x1) = x0 := fun x0 x1 x2 => ((e5 x0 x2 x1) : (i2 (op (op x0 x1) x2) x2 x1) = x0)
    have s6_12 : (op (op c911 c900) c910) = (op (op c911 c901) c910) := (hyp : (op (op c911 c900) c910) = (op (op c911 c901) c910))
    have s6_22 : (op c911 c900) = (op c911 c901) := ((((s6_11 (op c911 c900) c910 c900).symm : (op c911 c900) = (i2 (op (op (op c911 c900) c910) c900) c900 c910)).trans ((congrArg (fun (h : M) => (i2 (op h c900) c900 c910)) s6_12) : (i2 (op (op (op c911 c900) c910) c900) c900 c910) = (i2 (op (op (op c911 c901) c910) c900) c900 c910))).trans ((s6_11 (op c911 c901) c910 c900) : (i2 (op (op (op c911 c901) c910) c900) c900 c910) = (op c911 c901)))
    have s6_24 : c900 = c901 := ((((s6_9 c911 c900).symm : c900 = (i1 (op c911 c900) c911)).trans ((congrArg (fun (h : M) => (i1 h c911)) s6_22) : (i1 (op c911 c900) c911) = (i1 (op c911 c901) c911))).trans ((s6_9 c911 c901) : (i1 (op c911 c901) c911) = c901))
    exact (s6_24 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (i3 x3 x1 x2)) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x0) x1)) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x0) x1)) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have j12 : ∀ (c910 c911 c900 c901 : M), (op (op (op c911 c900) c910) c911) = (op (op (op c911 c901) c910) c911) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s12_13 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2)
    have s12_18 : ∀ (x0 x1 x2 : M), (op (op x0 (i3 x1 x2 x0)) x2) = x1 := fun x0 x1 x2 => ((e6 x2 x0 x1) : (op (op x0 (i3 x1 x2 x0)) x2) = x1)
    have s12_171 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (s12_18 x1 x0 x2).symm) : (op (op (op x0 x1) x1) x1) = (op (op (op (op (op x1 (i3 x0 x2 x1)) x2) x1) x1) x1)).trans ((s12_13 x1 (i3 x0 x2 x1) x2) : (op (op (op (op (op x1 (i3 x0 x2 x1)) x2) x1) x1) x1) = x2))
    exact (((s12_171 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s12_171 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i6, e12⟩ : ∃ i6 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x2 (i6 x3 x1 x2)) x1) x2) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x2 x0) x1) x2)) (fun a b h => j12 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x2 x0) x1) x2)) (fun a b h => j12 x1 x2 a b h) x3)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2)
  have e25 : ∀ (x0 x1 x2 : M), (op (op (op x0 (i6 x1 x2 x0)) x2) x0) = x1 := fun x0 x1 x2 => ((e12 x2 x0 x1) : (op (op (op x0 (i6 x1 x2 x0)) x2) x0) = x1)
  obtain ⟨d3, e216⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op (op x0 x1) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 x1) x2) x0), fun x0 x1 x2 => rfl⟩
  have e217 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e216 x0 x1 x2).symm : (op (op (op x0 x1) x2) x0) = (d3 x0 x1 x2))
  have e248 : ∀ (x0 x1 x2 : M), (d3 x0 (i6 x1 x2 x0) x2) = x1 := fun x0 x1 x2 => (((e217 x0 (i6 x1 x2 x0) x2).symm : (d3 x0 (i6 x1 x2 x0) x2) = (op (op (op x0 (i6 x1 x2 x0)) x2) x0)).trans ((e25 x0 x1 x2) : (op (op (op x0 (i6 x1 x2 x0)) x2) x0) = x1))
  have e498 : ∀ (x0 x1 x2 : M), (op (op (d3 x0 x1 x2) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x0) x0)) (e217 x0 x1 x2).symm) : (op (op (d3 x0 x1 x2) x0) x0) = (op (op (op (op (op x0 x1) x2) x0) x0) x0)).trans ((e14 x0 x1 x2) : (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2))
  have e511 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e248 x1 x0 x2).symm) : (op (op x0 x1) x1) = (op (op (d3 x1 (i6 x0 x2 x1) x2) x1) x1)).trans ((e498 x1 (i6 x0 x2 x1) x2) : (op (op (d3 x1 (i6 x0 x2 x1) x2) x1) x1) = x2))
  intro ua ub
  exact (e511 ua ua ua).symm.trans (e511 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
