import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) x1) (op (op x2 x0) x2)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) x1) (op (op x2 x0) x2)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : ∀ (x0 : M), (op (op (op (op c910 c901) c910) (op (op x0 c900) x0)) c910) = c900 := fun x0 => (((congrArg (fun (h : M) => (op (op (op h c910) (op (op x0 c900) x0)) c910)) s2_4.symm) : (op (op (op (op c910 c901) c910) (op (op x0 c900) x0)) c910) = (op (op (op (op c910 c900) c910) (op (op x0 c900) x0)) c910)).trans ((s2_3 c910 c900 x0) : (op (op (op (op c910 c900) c910) (op (op x0 c900) x0)) c910) = c900))
    have s2_9 : c900 = c901 := ((((s2_5 c910).symm : c900 = (op (op (op (op c910 c901) c910) (op (op c910 c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c901) c910) (op h c910)) c910)) s2_4) : (op (op (op (op c910 c901) c910) (op (op c910 c900) c910)) c910) = (op (op (op (op c910 c901) c910) (op (op c910 c901) c910)) c910))).trans ((s2_3 c910 c901 c910) : (op (op (op (op c910 c901) c910) (op (op c910 c901) c910)) c910) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x0) = x1)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
    have s4_8 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s4_12 : ∀ (x0 x1 x2 : M), (i1 x0 (op (op (op x1 x0) x1) (op (op x2 x0) x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h (op (op (op x1 x0) x1) (op (op x2 x0) x2)))) (s4_5 x1 x0 x2).symm) : (i1 x0 (op (op (op x1 x0) x1) (op (op x2 x0) x2))) = (i1 (op (op (op (op x1 x0) x1) (op (op x2 x0) x2)) x1) (op (op (op x1 x0) x1) (op (op x2 x0) x2)))).trans ((s4_7 (op (op (op x1 x0) x1) (op (op x2 x0) x2)) x1) : (i1 (op (op (op (op x1 x0) x1) (op (op x2 x0) x2)) x1) (op (op (op x1 x0) x1) (op (op x2 x0) x2))) = x1))
    have s4_20 : c900 = c901 := ((((s4_12 c910 c900 c900).symm : c900 = (i1 c910 (op (op (op c900 c910) c900) (op (op c900 c910) c900)))).trans ((congrArg (fun (h : M) => (i1 c910 (op h (op (op c900 c910) c900)))) s4_8) : (i1 c910 (op (op (op c900 c910) c900) (op (op c900 c910) c900))) = (i1 c910 (op (op (op c901 c910) c901) (op (op c900 c910) c900))))).trans ((s4_12 c910 c901 c900) : (i1 c910 (op (op (op c901 c910) c901) (op (op c900 c910) c900))) = c901))
    exact (s4_20 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e11 : ∀ (x0 x1 : M), (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (op (i2 x0 x1) x1) (i2 x0 x1)) = x0)
  have e64 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x2) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) h) x0)) (e11 x2 x1).symm) : (op (op (op (op x0 x1) x0) x2) x0) = (op (op (op (op x0 x1) x0) (op (op (i2 x2 x1) x1) (i2 x2 x1))) x0)).trans ((e8 x0 x1 (i2 x2 x1)) : (op (op (op (op x0 x1) x0) (op (op (i2 x2 x1) x1) (i2 x2 x1))) x0) = x1))
  have e123 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e9 (op (op x1 x2) x1) x0).symm) : (op x0 x1) = (op (op (op (op x1 x2) x1) (i1 x0 (op (op x1 x2) x1))) x1)).trans ((e64 x1 x2 (i1 x0 (op (op x1 x2) x1))) : (op (op (op (op x1 x2) x1) (i1 x0 (op (op x1 x2) x1))) x1) = x2))
  intro ua ub
  exact (e123 ua ua ua).symm.trans (e123 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x0) x1) (op (op x2 x0) x2)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
