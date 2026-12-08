import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x0 x1) x0)) (op (op (op x1 x1) x2) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x0 x1) x0)) (op (op (op x1 x1) x2) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x1)) (op (op (op x0 x0) x2) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x1 x0) x1)) (op (op (op x0 x0) x2) x0)) = x1)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op c900 c910) c900)) (op (op (op c910 c910) c900) c910))).trans ((congrArg (fun (h : M) => (op (op c910 h) (op (op (op c910 c910) c900) c910))) s2_4) : (op (op c910 (op (op c900 c910) c900)) (op (op (op c910 c910) c900) c910)) = (op (op c910 (op (op c901 c910) c901)) (op (op (op c910 c910) c900) c910)))).trans ((s2_3 c910 c901 c900) : (op (op c910 (op (op c901 c910) c901)) (op (op (op c910 c910) c900) c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c910) c900) = (op (op c910 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x1)) (op (op (op x0 x0) x2) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x1 x0) x1)) (op (op (op x0 x0) x2) x0)) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
    have s4_8 : (op (op c910 c910) c900) = (op (op c910 c910) c901) := (hyp : (op (op c910 c910) c900) = (op (op c910 c910) c901))
    have s4_12 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op (op x0 x0) x2) x0)) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op (op x0 x0) x2) x0))) (s4_6 x1 x0).symm) : (op (op x0 x1) (op (op (op x0 x0) x2) x0)) = (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) (op (op (op x0 x0) x2) x0))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 (op (op (i1 x1 x0) x0) (i1 x1 x0))) (op (op (op x0 x0) x2) x0)) = (i1 x1 x0)))
    have s4_17 : (i1 c900 (op c910 c910)) = (i1 c901 (op c910 c910)) := ((((s4_12 (op c910 c910) c900 c900).symm : (i1 c900 (op c910 c910)) = (op (op (op c910 c910) c900) (op (op (op (op c910 c910) (op c910 c910)) c900) (op c910 c910)))).trans ((congrArg (fun (h : M) => (op h (op (op (op (op c910 c910) (op c910 c910)) c900) (op c910 c910)))) s4_8) : (op (op (op c910 c910) c900) (op (op (op (op c910 c910) (op c910 c910)) c900) (op c910 c910))) = (op (op (op c910 c910) c901) (op (op (op (op c910 c910) (op c910 c910)) c900) (op c910 c910))))).trans ((s4_12 (op c910 c910) c901 c900) : (op (op (op c910 c910) c901) (op (op (op (op c910 c910) (op c910 c910)) c900) (op c910 c910))) = (i1 c901 (op c910 c910))))
    have s4_20 : c900 = c901 := (((((s4_6 c900 (op c910 c910)).symm : c900 = (op (op (i1 c900 (op c910 c910)) (op c910 c910)) (i1 c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op (op h (op c910 c910)) (i1 c900 (op c910 c910)))) s4_17) : (op (op (i1 c900 (op c910 c910)) (op c910 c910)) (i1 c900 (op c910 c910))) = (op (op (i1 c901 (op c910 c910)) (op c910 c910)) (i1 c900 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op (op (i1 c901 (op c910 c910)) (op c910 c910)) h)) s4_17) : (op (op (i1 c901 (op c910 c910)) (op c910 c910)) (i1 c900 (op c910 c910))) = (op (op (i1 c901 (op c910 c910)) (op c910 c910)) (i1 c901 (op c910 c910))))).trans ((s4_6 c901 (op c910 c910)) : (op (op (i1 c901 (op c910 c910)) (op c910 c910)) (i1 c901 (op c910 c910))) = c901))
    exact (s4_20 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 x1) (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x1) x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x1)) (op (op (op x0 x0) x2) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x1 x0) x1)) (op (op (op x0 x0) x2) x0)) = x1)
  have e9 : ∀ (x0 x1 : M), (op (op x0 x0) (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op (op x0 x0) (i2 x1 x0)) = x1)
  have e22 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x1 x0) x1)) (op h x0))) (e9 x0 x2).symm) : (op (op x0 (op (op x1 x0) x1)) (op x2 x0)) = (op (op x0 (op (op x1 x0) x1)) (op (op (op x0 x0) (i2 x2 x0)) x0))).trans ((e6 x0 x1 (i2 x2 x0)) : (op (op x0 (op (op x1 x0) x1)) (op (op (op x0 x0) (i2 x2 x0)) x0)) = x1))
  obtain ⟨d1, e26⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x1)) = (d1 x1 x0) := fun x0 x1 => ((e26 x1 x0).symm : (op x0 (op (op x1 x0) x1)) = (d1 x1 x0))
  have e28 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x1))) (e26 x0 x1)) : (op (d1 x0 x1) (op x2 x1)) = (op (op x1 (op (op x0 x1) x0)) (op x2 x1))).trans ((e22 x1 x0 x2) : (op (op x1 (op (op x0 x1) x0)) (op x2 x1)) = x0))
  have e45 : ∀ (x0 x1 x2 : M), (op (d1 x0 (i2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 (i2 x1 x2)) h)) (e9 x2 x1).symm) : (op (d1 x0 (i2 x1 x2)) x1) = (op (d1 x0 (i2 x1 x2)) (op (op x2 x2) (i2 x1 x2)))).trans ((e28 x0 (i2 x1 x2) (op x2 x2)) : (op (d1 x0 (i2 x1 x2)) (op (op x2 x2) (i2 x1 x2))) = x0))
  have e61 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((e27 (d1 x1 x0) x0).symm : (d1 x0 (d1 x1 x0)) = (op (d1 x1 x0) (op (op x0 (d1 x1 x0)) x0))).trans ((e28 x1 x0 (op x0 (d1 x1 x0))) : (op (d1 x1 x0) (op (op x0 (d1 x1 x0)) x0)) = x1))
  have e74 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e45 x2 x1 x0).symm) : (op (d1 x0 x1) x2) = (op (d1 x0 x1) (op (d1 x2 (i2 x1 x0)) x1))).trans ((e28 x0 x1 (d1 x2 (i2 x1 x0))) : (op (d1 x0 x1) (op (d1 x2 (i2 x1 x0)) x1)) = x0))
  have e90 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e61 x2 x0).symm) : (op x0 x1) = (op (d1 x2 (d1 x0 x2)) x1)).trans ((e74 x2 (d1 x0 x2) x1) : (op (d1 x2 (d1 x0 x2)) x1) = x2))
  intro ua ub
  exact (e90 ua ua ua).symm.trans (e90 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x0 x1) x0)) (op (op (op x1 x1) x2) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
