import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) x1) (op (op x1 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) x1) (op (op x1 x1) (op x2 x1)))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op (op (op c900 c900) c900) (op (op c900 c900) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op c900 (op (op h c900) (op (op c900 c900) (op c900 c900))))) s2_4) : (op c900 (op (op (op c900 c900) c900) (op (op c900 c900) (op c900 c900)))) = (op c900 (op (op (op c901 c901) c900) (op (op c900 c900) (op c900 c900)))))).trans ((s2_3 c900 c901 c900) : (op c900 (op (op (op c901 c901) c900) (op (op c900 c900) (op c900 c900)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 x0) (op x2 x0)))) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) (op (op x0 x0) (op x2 x0))))) (s4_6 x1).symm) : (op x0 (op (op x1 x0) (op (op x0 x0) (op x2 x0)))) = (op x0 (op (op (op (i1 x1) (i1 x1)) x0) (op (op x0 x0) (op x2 x0))))).trans ((s4_5 x0 (i1 x1) x2) : (op x0 (op (op (op (i1 x1) (i1 x1)) x0) (op (op x0 x0) (op x2 x0)))) = (i1 x1)))
    have s4_24 : (i1 c900) = (i1 c901) := ((((s4_9 c910 c900 c900).symm : (i1 c900) = (op c910 (op (op c900 c910) (op (op c910 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c910 c910) (op c900 c910))))) s4_8) : (op c910 (op (op c900 c910) (op (op c910 c910) (op c900 c910)))) = (op c910 (op (op c901 c910) (op (op c910 c910) (op c900 c910)))))).trans ((s4_9 c910 c901 c900) : (op c910 (op (op c901 c910) (op (op c910 c910) (op c900 c910)))) = (i1 c901)))
    have s4_31 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_24) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_24) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_31 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 x1) x1) x0 (e4 x1 (op x0 x1))
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))) = x1)
    have s6_10 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
    have s6_18 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) h)))) (s6_10 x2 x0).symm) : (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) x2))) = (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op (i2 x2 x0) x0))))).trans ((s6_7 x0 x1 (i2 x2 x0)) : (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op (i2 x2 x0) x0)))) = x1))
    have s6_106 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x1) x0) h))) (s6_18 (op x0 x0) x2 x0).symm) : (op x0 (op (op (op x1 x1) x0) x2)) = (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op (op (op x2 x2) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) x0)))))).trans ((s6_18 x0 x1 (op (op (op x2 x2) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) x0))) : (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op (op (op x2 x2) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) x0))))) = x1))
    have s6_113 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s6_106 (op (op x2 x2) x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op (op x2 x2) x0) (op (op (op x1 x1) (op (op x2 x2) x0)) x0)))).trans ((s6_106 x0 x2 (op (op (op x1 x1) (op (op x2 x2) x0)) x0)) : (op x0 (op (op (op x2 x2) x0) (op (op (op x1 x1) (op (op x2 x2) x0)) x0))) = x2))
    exact (((s6_113 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_113 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))) = x1)
  have e17 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 x1) x1) = x0)
  have e19 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  obtain ⟨d1, e39⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e39 x0 x1).symm : (op (op x0 x0) (op x1 x0)) = (d1 x0 x1))
  have e52 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x0 (i2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e17 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op (i2 x1 x0) x0))).trans ((e40 x0 (i2 x1 x0)) : (op (op x0 x0) (op (i2 x1 x0) x0)) = (d1 x0 (i2 x1 x0))))
  have e72 : ∀ (x0 x1 : M), (d1 x0 (i2 (i3 x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => (((e52 x0 (i3 x1 (op x0 x0))).symm : (d1 x0 (i2 (i3 x1 (op x0 x0)) x0)) = (op (op x0 x0) (i3 x1 (op x0 x0)))).trans ((e19 (op x0 x0) x1) : (op (op x0 x0) (i3 x1 (op x0 x0))) = x1))
  obtain ⟨d2, e90⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (i2 (i3 x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (i2 (i3 x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e92 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e90 x1 x0)) : (d1 x0 (d2 x1 x0)) = (d1 x0 (i2 (i3 x1 (op x0 x0)) x0))).trans ((e72 x0 x1) : (d1 x0 (i2 (i3 x1 (op x0 x0)) x0)) = x1))
  have e262 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 (i2 x0 x1)) (d1 x0 x2))) = x1 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (op x0 (op (d1 x1 (i2 x0 x1)) (d1 x0 h)))) (e18 x2 x0).symm) : (op x0 (op (d1 x1 (i2 x0 x1)) (d1 x0 x2))) = (op x0 (op (d1 x1 (i2 x0 x1)) (d1 x0 (i2 (op x2 x0) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (d1 x1 (i2 x0 x1)) h))) (e52 x0 (op x2 x0)).symm) : (op x0 (op (d1 x1 (i2 x0 x1)) (d1 x0 (i2 (op x2 x0) x0)))) = (op x0 (op (d1 x1 (i2 x0 x1)) (op (op x0 x0) (op x2 x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op (op x0 x0) (op x2 x0))))) (e52 x1 x0).symm) : (op x0 (op (d1 x1 (i2 x0 x1)) (op (op x0 x0) (op x2 x0)))) = (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))))).trans ((e14 x0 x1 x2) : (op x0 (op (op (op x1 x1) x0) (op (op x0 x0) (op x2 x0)))) = x1))
  obtain ⟨d3, e264⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 (i2 x1 x0)) (d1 x1 x0)) := ⟨fun x0 x1 => (op (d1 x0 (i2 x1 x0)) (d1 x1 x0)), fun x0 x1 => rfl⟩
  have e266 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e264 x1 x0)) : (op x0 (d3 x1 x0)) = (op x0 (op (d1 x1 (i2 x0 x1)) (d1 x0 x1)))).trans ((e262 x0 x1 x1) : (op x0 (op (d1 x1 (i2 x0 x1)) (d1 x0 x1))) = x1))
  have e285 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 (i2 x0 x1)) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (d1 x1 (i2 x0 x1)) h))) (e92 x0 x2).symm) : (op x0 (op (d1 x1 (i2 x0 x1)) x2)) = (op x0 (op (d1 x1 (i2 x0 x1)) (d1 x0 (d2 x2 x0))))).trans ((e262 x0 x1 (d2 x2 x0)) : (op x0 (op (d1 x1 (i2 x0 x1)) (d1 x0 (d2 x2 x0)))) = x1))
  have e429 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e266 (d1 x2 (i2 x0 x2)) x1).symm) : (op x0 x1) = (op x0 (op (d1 x2 (i2 x0 x2)) (d3 x1 (d1 x2 (i2 x0 x2)))))).trans ((e285 x0 x2 (d3 x1 (d1 x2 (i2 x0 x2)))) : (op x0 (op (d1 x2 (i2 x0 x2)) (d3 x1 (d1 x2 (i2 x0 x2))))) = x2))
  intro ua ub
  exact (e429 ua ua ua).symm.trans (e429 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) x1) (op (op x1 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
