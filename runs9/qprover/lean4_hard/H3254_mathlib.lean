import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x0) x3)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x0) x3)) x0)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c900 (op (op c910 c900) c911)) c900) = (op (op c901 (op (op c910 c901) c911)) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) x0) x0) = x1)
    have s2_4 : (op (op c900 (op (op c910 c900) c911)) c900) = (op (op c901 (op (op c910 c901) c911)) c901) := (hyp : (op (op c900 (op (op c910 c900) c911)) c900) = (op (op c901 (op (op c910 c901) c911)) c901))
    have s2_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 h) x1)) x0) x0)) (s2_3 x1 x2 x0 x0).symm) : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op (op x0 x2) x0)) x2)) x1) x1)) x1)) x0) x0)).trans ((s2_3 x0 x1 (op x1 (op (op x2 (op (op x0 x2) x0)) x2)) x1) : (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op (op x0 x2) x0)) x2)) x1) x1)) x1)) x0) x0) = x1))
    have s2_9 : c900 = c901 := ((((s2_5 c900 c900 (op (op c910 c900) c911)).symm : c900 = (op (op (op c900 (op (op c900 (op (op c910 c900) c911)) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 h) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 (op (op c910 c900) c911)) c900)) c900) c900) = (op (op (op c900 (op (op c901 (op (op c910 c901) c911)) c901)) c900) c900))).trans ((s2_5 c900 c901 (op (op c910 c901) c911)) : (op (op (op c900 (op (op c901 (op (op c910 c901) c911)) c901)) c900) c900) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (i1 x3 x1 x2) (op (op x1 (i1 x3 x1 x2)) x2)) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op (op x1 x0) x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op (op x1 x0) x2)) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op (op c900 c910) c911)) c910) = (op (op c910 (op (op c901 c910) c911)) c910) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 x2 : M), (op (op (i1 x0 x1 x2) (op (op x1 (i1 x0 x1 x2)) x2)) (i1 x0 x1 x2)) = x0 := fun x0 x1 x2 => ((e2 x1 x2 x0) : (op (op (i1 x0 x1 x2) (op (op x1 (i1 x0 x1 x2)) x2)) (i1 x0 x1 x2)) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op x1 h) x1)) x0) x0)) (s4_5 x1 x2 x0 x0).symm) : (op (op (op x0 (op (op x1 x2) x1)) x0) x0) = (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op (op x0 x2) x0)) x2)) x1) x1)) x1)) x0) x0)).trans ((s4_5 x0 x1 (op x1 (op (op x2 (op (op x0 x2) x0)) x2)) x1) : (op (op (op x0 (op (op x1 (op (op (op x1 (op (op x2 (op (op x0 x2) x0)) x2)) x1) x1)) x1)) x0) x0) = x1))
    have s4_26 : ∀ (x0 x1 : M), (op x0 (i1 x0 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (i1 x0 x1 x1))) (s4_6 x0 x1 x1).symm) : (op x0 (i1 x0 x1 x1)) = (op (op (op (i1 x0 x1 x1) (op (op x1 (i1 x0 x1 x1)) x1)) (i1 x0 x1 x1)) (i1 x0 x1 x1))).trans ((s4_11 (i1 x0 x1 x1) x1 (i1 x0 x1 x1)) : (op (op (op (i1 x0 x1 x1) (op (op x1 (i1 x0 x1 x1)) x1)) (i1 x0 x1 x1)) (i1 x0 x1 x1)) = x1))
    have s4_34 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (s4_26 x2 x1).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op (op x2 (i1 x2 x1 x1)) x2)) x0) x0)).trans ((s4_11 x0 x2 (i1 x2 x1 x1)) : (op (op (op x0 (op (op x2 (i1 x2 x1 x1)) x2)) x0) x0) = x2))
    have s4_44 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s4_34 x2 x0 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (op (op x2 (op x0 x1)) x2) x2)) x0) x0)).trans ((s4_34 x0 (op (op x2 (op x0 x1)) x2) x2) : (op (op (op x0 (op (op (op x2 (op x0 x1)) x2) x2)) x0) x0) = x2))
    exact (((s4_44 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s4_44 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op (op (i2 x3 x1 x2) x1) x2)) x1) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op (op x0 x1) x2)) x1)) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op (op x0 x1) x2)) x1)) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) x0) x0) = x1)
  have e17 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (i2 x1 x0 x2) x0) x2)) x0) = x1 := fun x0 x1 x2 => ((e4 x0 x2 x1) : (op (op x0 (op (op (i2 x1 x0 x2) x0) x2)) x0) = x1)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op (op x1 x0) x2)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op (op x1 x0) x2)) x0), fun x0 x1 x2 => rfl⟩
  have e29 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e28 x0 x1 x2).symm : (op (op x0 (op (op x1 x0) x2)) x0) = (d1 x0 x1 x2))
  have e36 : ∀ (x0 x1 x2 : M), (d1 x0 (i2 x1 x0 x2) x2) = x1 := fun x0 x1 x2 => (((e29 x0 (i2 x1 x0 x2) x2).symm : (d1 x0 (i2 x1 x0 x2) x2) = (op (op x0 (op (op (i2 x1 x0 x2) x0) x2)) x0)).trans ((e17 x0 x1 x2) : (op (op x0 (op (op (i2 x1 x0 x2) x0) x2)) x0) = x1))
  have e56 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (d1 x1 x2 x3)) x0) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e29 x1 x2 x3).symm) : (op (op (op x0 (d1 x1 x2 x3)) x0) x0) = (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) x0) x0)).trans ((e14 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 (op (op x2 x1) x3)) x1)) x0) x0) = x1))
  have e75 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e36 x2 x1 x0).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (d1 x2 (i2 x1 x2 x0) x0)) x0) x0)).trans ((e56 x0 x2 (i2 x1 x2 x0) x0) : (op (op (op x0 (d1 x2 (i2 x1 x2 x0) x0)) x0) x0) = x2))
  intro ua ub
  exact (e75 ua ua ua).symm.trans (e75 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op (op x2 x0) x3)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
