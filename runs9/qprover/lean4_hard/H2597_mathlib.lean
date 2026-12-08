import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x1 (op (op (op x1 x0) x0) x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x1 (op (op (op x1 x0) x0) x0)) x1)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c910 c900) c900) c900) = (op (op (op c910 c901) c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (op (op (op x0 x2) x2) x2)) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x0 (op (op (op x0 x2) x2) x2)) x0)) x0) = x2)
    have s2_4 : (op (op (op c910 c900) c900) c900) = (op (op (op c910 c901) c901) c901) := (hyp : (op (op (op c910 c900) c900) c900) = (op (op (op c910 c901) c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 c900) (op (op c910 (op (op (op c910 c900) c900) c900)) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) (op (op c910 h) c910)) c910)) s2_4) : (op (op (op c910 c900) (op (op c910 (op (op (op c910 c900) c900) c900)) c910)) c910) = (op (op (op c910 c900) (op (op c910 (op (op (op c910 c901) c901) c901)) c910)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 c900) (op (op c910 (op (op (op c910 c901) c901) c901)) c910)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op x1 (i1 x2 x1)) (i1 x2 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x0) x0) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x0) x0) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op x1 x0) x0) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op x1 x0) x0) x0) x1) x0 (e2 x1 (op (op (op x1 x0) x0) x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 (op (op (op c910 c900) c900) c900)) = (op c910 (op (op (op c910 c901) c901) c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (op (op (op x0 x2) x2) x2)) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x0 (op (op (op x0 x2) x2) x2)) x0)) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op (op (op x0 (i1 x1 x0)) (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op (op x0 (i1 x1 x0)) (i1 x1 x0)) (i1 x1 x0)) = x1)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x1) x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op (op x0 x1) x1) x1) x0) = x1)
    have s4_8 : (op c910 (op (op (op c910 c900) c900) c900)) = (op c910 (op (op (op c910 c901) c901) c901)) := (hyp : (op c910 (op (op (op c910 c900) c900) c900)) = (op c910 (op (op (op c910 c901) c901) c901)))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op (op x0 h) x0)) x0)) (s4_6 x0 x2).symm) : (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = (op (op (op x0 x1) (op (op x0 (op (op (op x0 (i1 x2 x0)) (i1 x2 x0)) (i1 x2 x0))) x0)) x0)).trans ((s4_5 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) (op (op x0 (op (op (op x0 (i1 x2 x0)) (i1 x2 x0)) (i1 x2 x0))) x0)) x0) = (i1 x2 x0)))
    have s4_16 : c900 = c901 := ((((((s4_7 c910 c900).symm : c900 = (i1 (op (op (op c910 c900) c900) c900) c910)).trans ((s4_12 c910 c900 (op (op (op c910 c900) c900) c900)).symm : (i1 (op (op (op c910 c900) c900) c900) c910) = (op (op (op c910 c900) (op (op c910 (op (op (op c910 c900) c900) c900)) c910)) c910))).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) (op h c910)) c910)) s4_8) : (op (op (op c910 c900) (op (op c910 (op (op (op c910 c900) c900) c900)) c910)) c910) = (op (op (op c910 c900) (op (op c910 (op (op (op c910 c901) c901) c901)) c910)) c910))).trans ((s4_12 c910 c900 (op (op (op c910 c901) c901) c901)) : (op (op (op c910 c900) (op (op c910 (op (op (op c910 c901) c901) c901)) c910)) c910) = (i1 (op (op (op c910 c901) c901) c901) c910))).trans ((s4_7 c910 c901) : (i1 (op (op (op c910 c901) c901) c901) c910) = c901))
    exact (s4_16 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (op (op (op x1 (i2 x2 x1)) (i2 x2 x1)) (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op (op (op x1 x0) x0) x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op (op (op x1 x0) x0) x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 (op (op (op x1 x0) x0) x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 (op (op (op x1 x0) x0) x0)) x1) x0 (e4 x1 (op x1 (op (op (op x1 x0) x0) x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (op (op (op x0 x2) x2) x2)) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x0 (op (op (op x0 x2) x2) x2)) x0)) x0) = x2)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op (op (op x0 x1) x1) x1)) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 (op (op (op x0 x1) x1) x1)) x0) = x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x1) = (d1 x1 x0) := fun x0 x1 => ((e12 x1 x0).symm : (op (op (op x0 x1) x1) x1) = (d1 x1 x0))
  have e21 : ∀ (x0 x1 : M), (i2 (op x0 (d1 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) x0)) (e13 x0 x1).symm) : (i2 (op x0 (d1 x1 x0)) x0) = (i2 (op x0 (op (op (op x0 x1) x1) x1)) x0)).trans ((e10 x0 x1) : (i2 (op x0 (op (op (op x0 x1) x1) x1)) x0) = x1))
  have e22 : ∀ (x0 x2 : M), (op x0 (d1 (i2 x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0)), (e21 x0 h)⟩) (op x0 (d1 (i2 x2 x0) x0)) x2 (e21 x0 (i2 x2 x0))
  have e23 : ∀ (x0 x1 : M), (op x0 (d1 (i2 x1 x0) x0)) = x1 := fun x0 x1 => ((e22 x0 x1) : (op x0 (d1 (i2 x1 x0) x0)) = x1)
  have e53 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 (d1 x2 x0)) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op (op x0 h) x0)) x0)) (e13 x0 x2).symm) : (op (op (op x0 x1) (op (op x0 (d1 x2 x0)) x0)) x0) = (op (op (op x0 x1) (op (op x0 (op (op (op x0 x2) x2) x2)) x0)) x0)).trans ((e6 x0 x1 x2) : (op (op (op x0 x1) (op (op x0 (op (op (op x0 x2) x2) x2)) x0)) x0) = x2))
  obtain ⟨d2, e55⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x0) (op (op x1 (d1 x0 x1)) x1)) := ⟨fun x0 x1 => (op (op x1 x0) (op (op x1 (d1 x0 x1)) x1)), fun x0 x1 => rfl⟩
  have e57 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e55 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 x0) (op (op x1 (d1 x0 x1)) x1)) x1)).trans ((e53 x1 x0 x0) : (op (op (op x1 x0) (op (op x1 (d1 x0 x1)) x1)) x1) = x0))
  obtain ⟨d3, e61⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (d1 x0 x1)) x1) := ⟨fun x0 x1 => (op (op x1 (d1 x0 x1)) x1), fun x0 x1 => rfl⟩
  have e63 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d3 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e61 x2 x0)) : (op (op (op x0 x1) (d3 x2 x0)) x0) = (op (op (op x0 x1) (op (op x0 (d1 x2 x0)) x0)) x0)).trans ((e53 x0 x1 x2) : (op (op (op x0 x1) (op (op x0 (d1 x2 x0)) x0)) x0) = x2))
  have e97 : ∀ (x0 x1 x2 : M), (op (op x0 (d3 x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d3 x1 x2)) x2)) (e23 x2 x0).symm) : (op (op x0 (d3 x1 x2)) x2) = (op (op (op x2 (d1 (i2 x0 x2) x2)) (d3 x1 x2)) x2)).trans ((e63 x2 (d1 (i2 x0 x2) x2) x1) : (op (op (op x2 (d1 (i2 x0 x2) x2)) (d3 x1 x2)) x2) = x1))
  have e224 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e57 x0 (d3 x2 x1)).symm) : (op x0 x1) = (op (op (d2 x0 (d3 x2 x1)) (d3 x2 x1)) x1)).trans ((e97 (d2 x0 (d3 x2 x1)) x2 x1) : (op (op (d2 x0 (d3 x2 x1)) (d3 x2 x1)) x1) = x2))
  intro ua ub
  exact (e224 ua ua ua).symm.trans (e224 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x1 (op (op (op x1 x0) x0) x0)) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
