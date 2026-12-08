import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x1) (op x2 x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x1) (op x2 x1)) (op x1 x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c910) c910) (op c900 c910)) (op c910 c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c910) c910) (op c900 c910)) h) c910)) s2_4) : (op (op (op (op (op c910 c910) c910) (op c900 c910)) (op c910 c900)) c910) = (op (op (op (op (op c910 c910) c910) (op c900 c910)) (op c910 c901)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op (op c910 c910) c910) (op c900 c910)) (op c910 c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c900 c901 : M), (op (op c900 c900) c900) = (op (op c901 c901) c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) x1) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x0) x0) h) (op x0 x2)) x0)) (s4_5 x0 x0 x1).symm) : (op (op (op (op (op x0 x0) x0) x1) (op x0 x2)) x0) = (op (op (op (op (op x0 x0) x0) (op (op (op (op (op x0 x0) x0) (op x0 x0)) (op x0 x1)) x0)) (op x0 x2)) x0)).trans ((s4_5 x0 (op (op (op (op x0 x0) x0) (op x0 x0)) (op x0 x1)) x2) : (op (op (op (op (op x0 x0) x0) (op (op (op (op (op x0 x0) x0) (op x0 x0)) (op x0 x1)) x0)) (op x0 x2)) x0) = x2))
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (s4_6 (op (op x1 x1) x1) x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (op (op (op x1 x1) x1) (i1 x0 (op (op x1 x1) x1))) (op x1 x2)) x1)).trans ((s4_16 x1 (i1 x0 (op (op x1 x1) x1)) x2) : (op (op (op (op (op x1 x1) x1) (i1 x0 (op (op x1 x1) x1))) (op x1 x2)) x1) = x2))
    have s4_25 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s4_17 x0 (op x1 x2) x0).symm) : (op x0 x1) = (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1)).trans ((s4_17 (op x0 (op (op x1 x2) x0)) x1 x2) : (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1) = x2))
    exact (((s4_25 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_25 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (op (i2 x1) (i2 x1)) (i2 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x0)) (fun a b h => j4 a b h) x1)⟩
  have j8 : ∀ (c910 c900 c901 : M), (op (op (op c910 c910) c910) (op c900 c910)) = (op (op (op c910 c910) c910) (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s8_12 : ∀ (x0 : M), (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0 := fun x0 => ((e4 x0) : (op (op (i2 x0) (i2 x0)) (i2 x0)) = x0)
    have s8_25 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op (i2 x0) x1)) (i2 x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op h x0) (op (i2 x0) x1)) (i2 x0))) (s8_12 x0).symm) : (op (op (op x0 x0) (op (i2 x0) x1)) (i2 x0)) = (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) x0) (op (i2 x0) x1)) (i2 x0))).trans ((congrArg (fun (h : M) => (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) h) (op (i2 x0) x1)) (i2 x0))) (s8_12 x0).symm) : (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) x0) (op (i2 x0) x1)) (i2 x0)) = (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) (op (op (i2 x0) (i2 x0)) (i2 x0))) (op (i2 x0) x1)) (i2 x0)))).trans ((s8_9 (i2 x0) (op (i2 x0) (i2 x0)) x1) : (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) (op (op (i2 x0) (i2 x0)) (i2 x0))) (op (i2 x0) x1)) (i2 x0)) = x1))
    have s8_33 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (i2 x0) x2)) (i2 x0)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op h x1) (op (i2 x0) x2)) (i2 x0))) (s8_12 x0).symm) : (op (op (op x0 x1) (op (i2 x0) x2)) (i2 x0)) = (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) x1) (op (i2 x0) x2)) (i2 x0))).trans ((congrArg (fun (h : M) => (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) h) (op (i2 x0) x2)) (i2 x0))) (s8_25 x0 x1).symm) : (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) x1) (op (i2 x0) x2)) (i2 x0)) = (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) (op (op (op x0 x0) (op (i2 x0) x1)) (i2 x0))) (op (i2 x0) x2)) (i2 x0)))).trans ((s8_9 (i2 x0) (op (op x0 x0) (op (i2 x0) x1)) x2) : (op (op (op (op (op (i2 x0) (i2 x0)) (i2 x0)) (op (op (op x0 x0) (op (i2 x0) x1)) (i2 x0))) (op (i2 x0) x2)) (i2 x0)) = x2))
    have s8_47 : ∀ (x0 x1 x2 : M), (op (op x0 (op (i2 x1) x2)) (i2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (i2 x1) x2)) (i2 x1))) (s8_10 x1 x0).symm) : (op (op x0 (op (i2 x1) x2)) (i2 x1)) = (op (op (op x1 (i1 x0 x1)) (op (i2 x1) x2)) (i2 x1))).trans ((s8_33 x1 (i1 x0 x1) x2) : (op (op (op x1 (i1 x0 x1)) (op (i2 x1) x2)) (i2 x1)) = x2))
    have s8_61 : ∀ (x0 x1 x2 : M), (op x0 (i2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (i2 x1))) (s8_9 (op (i2 x1) x2) x0 x0).symm) : (op x0 (i2 x1)) = (op (op (op (op (op (op (op (i2 x1) x2) (op (i2 x1) x2)) (op (i2 x1) x2)) (op x0 (op (i2 x1) x2))) (op (op (i2 x1) x2) x0)) (op (i2 x1) x2)) (i2 x1))).trans ((s8_47 (op (op (op (op (op (i2 x1) x2) (op (i2 x1) x2)) (op (i2 x1) x2)) (op x0 (op (i2 x1) x2))) (op (op (i2 x1) x2) x0)) x1 x2) : (op (op (op (op (op (op (op (i2 x1) x2) (op (i2 x1) x2)) (op (i2 x1) x2)) (op x0 (op (i2 x1) x2))) (op (op (i2 x1) x2) x0)) (op (i2 x1) x2)) (i2 x1)) = x2))
    exact (((s8_61 c900 c900 c900).symm : c900 = (op c900 (i2 c900))).trans ((s8_61 c900 c900 c901) : (op c900 (i2 c900)) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (op (op x1 x1) x1) (op (i4 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x1) x1) (op x0 x1))) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x1) x1) (op x0 x1))) (fun a b h => j8 x1 a b h) x2)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0) = x2)
  have e21 : ∀ (x0 x1 : M), (op (op (op x0 x0) x0) (op (i4 x1 x0) x0)) = x1 := fun x0 x1 => ((e8 x0 x1) : (op (op (op x0 x0) x0) (op (i4 x1 x0) x0)) = x1)
  obtain ⟨d1, e30⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e31 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e30 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  obtain ⟨d2, e40⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d1 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (op (d1 x0) (op x1 x0)) = (d2 x0 x1) := fun x0 x1 => ((e40 x0 x1).symm : (op (d1 x0) (op x1 x0)) = (d2 x0 x1))
  have e74 : ∀ (x0 x1 : M), (d2 x0 (i4 x1 x0)) = x1 := fun x0 x1 => ((((e41 x0 (i4 x1 x0)).symm : (d2 x0 (i4 x1 x0)) = (op (d1 x0) (op (i4 x1 x0) x0))).trans ((congrArg (fun (h : M) => (op h (op (i4 x1 x0) x0))) (e31 x0).symm) : (op (d1 x0) (op (i4 x1 x0) x0)) = (op (op (op x0 x0) x0) (op (i4 x1 x0) x0)))).trans ((e21 x0 x1) : (op (op (op x0 x0) x0) (op (i4 x1 x0) x0)) = x1))
  have e364 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 x1) (op x0 x2)) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op h (op x0 x2)) x0)) (e41 x0 x1).symm) : (op (op (d2 x0 x1) (op x0 x2)) x0) = (op (op (op (d1 x0) (op x1 x0)) (op x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op (op h (op x1 x0)) (op x0 x2)) x0)) (e31 x0).symm) : (op (op (op (d1 x0) (op x1 x0)) (op x0 x2)) x0) = (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0))).trans ((e14 x0 x1 x2) : (op (op (op (op (op x0 x0) x0) (op x1 x0)) (op x0 x2)) x0) = x2))
  obtain ⟨d4, e366⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (d2 x1 x0) (op x1 x0)) := ⟨fun x0 x1 => (op (d2 x1 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e368 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e366 x0 x1)) : (op (d4 x0 x1) x1) = (op (op (d2 x1 x0) (op x1 x0)) x1)).trans ((e364 x1 x0 x0) : (op (op (d2 x1 x0) (op x1 x0)) x1) = x0))
  have e388 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x2)) x1)) (e74 x1 x0).symm) : (op (op x0 (op x1 x2)) x1) = (op (op (d2 x1 (i4 x0 x1)) (op x1 x2)) x1)).trans ((e364 x1 (i4 x0 x1) x2) : (op (op (d2 x1 (i4 x0 x1)) (op x1 x2)) x1) = x2))
  have e574 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e368 x0 (op x1 x2)).symm) : (op x0 x1) = (op (op (d4 x0 (op x1 x2)) (op x1 x2)) x1)).trans ((e388 (d4 x0 (op x1 x2)) x1 x2) : (op (op (d4 x0 (op x1 x2)) (op x1 x2)) x1) = x2))
  intro ua ub
  exact (e574 ua ua ua).symm.trans (e574 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) x1) (op x2 x1)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
