import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) h) c910) c910)) s2_4) : (op (op (op (op c910 c900) (op c910 c900)) c910) c910) = (op (op (op (op c910 c900) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c900) (op c910 c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j8 : ∀ (c910 c911 c900 c901 : M), (op (op c911 c900) (op c911 c910)) = (op (op c911 c901) (op c911 c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x2)
    have s8_10 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s8_60 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x2)) x1) x1)) (s8_10 x1 x0).symm) : (op (op (op x0 (op x1 x2)) x1) x1) = (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) x1)).trans ((s8_9 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 x2)) x1) x1) = x2))
    have s8_90 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s8_60 x0 (op x1 x2) x0).symm) : (op (op x0 x1) x1) = (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1)).trans ((s8_60 (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) x1 x2) : (op (op (op (op (op x0 (op (op x1 x2) x0)) (op x1 x2)) (op x1 x2)) x1) x1) = x2))
    exact (((s8_90 c900 c900 c900).symm : c900 = (op (op c900 c900) c900)).trans ((s8_90 c900 c900 c901) : (op (op c900 c900) c900) = c901))
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x2 (i4 x3 x1 x2)) (op x2 x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x2 x0) (op x2 x1))) (fun a b h => j8 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x2 x0) (op x2 x1))) (fun a b h => j8 x1 x2 a b h) x3)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x2)
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 (i4 x1 x2 x0)) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e8 x2 x0 x1) : (op (op x0 (i4 x1 x2 x0)) (op x0 x2)) = x1)
  obtain ⟨d1, e30⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x0 x2)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x0 x2)), fun x0 x1 x2 => rfl⟩
  have e31 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e30 x0 x1 x2).symm : (op (op x0 x1) (op x0 x2)) = (d1 x0 x1 x2))
  have e51 : ∀ (x0 x1 x2 : M), (d1 x0 (i4 x1 x2 x0) x2) = x1 := fun x0 x1 x2 => (((e31 x0 (i4 x1 x2 x0) x2).symm : (d1 x0 (i4 x1 x2 x0) x2) = (op (op x0 (i4 x1 x2 x0)) (op x0 x2))).trans ((e21 x0 x1 x2) : (op (op x0 (i4 x1 x2 x0)) (op x0 x2)) = x1))
  have e461 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x0) x0)) (e31 x0 x1 x2).symm) : (op (op (d1 x0 x1 x2) x0) x0) = (op (op (op (op x0 x1) (op x0 x2)) x0) x0)).trans ((e14 x0 x1 x2) : (op (op (op (op x0 x1) (op x0 x2)) x0) x0) = x2))
  have e470 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e51 x1 x0 x2).symm) : (op (op x0 x1) x1) = (op (op (d1 x1 (i4 x0 x2 x1) x2) x1) x1)).trans ((e461 x1 (i4 x0 x2 x1) x2) : (op (op (d1 x1 (i4 x0 x2 x1) x2) x1) x1) = x2))
  intro ua ub
  exact (e470 ua ua ua).symm.trans (e470 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
