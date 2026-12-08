import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x0 x0) x1)) (op x2 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x0 x0) x1)) (op x2 x2)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x1) x0)) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x1 x1) x0)) (op x2 x2)) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 (op (op c900 c900) c900)) (op c900 c900))).trans ((congrArg (fun (h : M) => (op (op c900 (op h c900)) (op c900 c900))) s2_4) : (op (op c900 (op (op c900 c900) c900)) (op c900 c900)) = (op (op c900 (op (op c901 c901) c900)) (op c900 c900)))).trans ((s2_3 c900 c901 c900) : (op (op c900 (op (op c901 c901) c900)) (op c900 c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x1) x0)) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x1 x1) x0)) (op x2 x2)) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s6_16 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x1) x0)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op x1 x1) x0)) h)) (s6_8 x2).symm) : (op (op x0 (op (op x1 x1) x0)) x2) = (op (op x0 (op (op x1 x1) x0)) (op (i1 x2) (i1 x2)))).trans ((s6_7 x0 x1 (i1 x2)) : (op (op x0 (op (op x1 x1) x0)) (op (i1 x2) (i1 x2))) = x1))
    have s6_21 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s6_16 x0 x0 (op (op x2 x2) (op x0 (op (op x0 x0) x0)))).symm) : (op x0 x1) = (op (op (op x0 (op (op x0 x0) x0)) (op (op x2 x2) (op x0 (op (op x0 x0) x0)))) x1)).trans ((s6_16 (op x0 (op (op x0 x0) x0)) x2 x1) : (op (op (op x0 (op (op x0 x0) x0)) (op (op x2 x2) (op x0 (op (op x0 x0) x0)))) x1) = x2))
    exact (((s6_21 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_21 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op x1 (i3 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j6 x1 a b h) x2)⟩
  have e12 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x1) x0)) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op x1 x1) x0)) (op x2 x2)) = x1)
  have e13 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e17 : ∀ (x0 x1 : M), (op x0 (i3 x1 x0)) = x1 := fun x0 x1 => ((e6 x0 x1) : (op x0 (i3 x1 x0)) = x1)
  obtain ⟨d2, e74⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op x0 (op (op x0 x0) x0)) := ⟨fun x0 => (op x0 (op (op x0 x0) x0)), fun x0 => rfl⟩
  have e76 : ∀ (x0 x1 : M), (op (d2 x0) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e74 x0)) : (op (d2 x0) (op x1 x1)) = (op (op x0 (op (op x0 x0) x0)) (op x1 x1))).trans ((e12 x0 x0 x1) : (op (op x0 (op (op x0 x0) x0)) (op x1 x1)) = x0))
  have e95 : ∀ (x0 x1 : M), (op (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0) h)) (e13 x1).symm) : (op (d2 x0) x1) = (op (d2 x0) (op (i1 x1) (i1 x1)))).trans ((e76 x0 (i1 x1)) : (op (d2 x0) (op (i1 x1) (i1 x1))) = x0))
  have e133 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e17 (d2 x1) x0).symm : x0 = (op (d2 x1) (i3 x0 (d2 x1)))).trans ((e95 x1 (i3 x0 (d2 x1))) : (op (d2 x1) (i3 x0 (d2 x1))) = x1))
  intro ua ub
  exact (e133 ua ua).symm.trans (e133 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x0 x0) x1)) (op x2 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
