import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 x2) x0)) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 x2) x0)) x2) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) c900) = (op (op c901 c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x1) = x2)
    have s2_4 : (op (op c900 c910) c900) = (op (op c901 c910) c901) := (hyp : (op (op c900 c910) c900) = (op (op c901 c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op (op (op c900 c910) c900) (op (op c900 c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 c910) c900) h) c910)) s2_4) : (op (op (op (op c900 c910) c900) (op (op c900 c910) c900)) c910) = (op (op (op (op c900 c910) c900) (op (op c901 c910) c901)) c910))).trans ((s2_3 c900 c910 c901) : (op (op (op (op c900 c910) c900) (op (op c901 c910) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x1) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op (op x2 x1) x2)) x1) = x2)
  have e15 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (op (i1 x0 x1) x1) (i1 x0 x1)) = x0)
  obtain ⟨d1, e43⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) (op (op x0 x1) x0)) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) (op (op x0 x1) x0)), fun x0 x1 => rfl⟩
  have e45 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e43 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x0 x1) x0) (op (op x0 x1) x0)) x1)).trans ((e14 x0 x1 x0) : (op (op (op (op x0 x1) x0) (op (op x0 x1) x0)) x1) = x0))
  have e59 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x1)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op (op x1 x2) x1)) x2)) (e15 x0 x2).symm) : (op (op x0 (op (op x1 x2) x1)) x2) = (op (op (op (op (i1 x0 x2) x2) (i1 x0 x2)) (op (op x1 x2) x1)) x2)).trans ((e14 (i1 x0 x2) x2 x1) : (op (op (op (op (i1 x0 x2) x2) (i1 x0 x2)) (op (op x1 x2) x1)) x2) = x1))
  have e279 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e45 x0 (op (op x2 x1) x2)).symm) : (op x0 x1) = (op (op (d1 x0 (op (op x2 x1) x2)) (op (op x2 x1) x2)) x1)).trans ((e59 (d1 x0 (op (op x2 x1) x2)) x2 x1) : (op (op (d1 x0 (op (op x2 x1) x2)) (op (op x2 x1) x2)) x1) = x2))
  intro ua ub
  exact (e279 ua ua ua).symm.trans (e279 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x0 x2) x0)) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
