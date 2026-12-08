import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x0) (op (op x1 x2) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x0) (op (op x1 x2) x1)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 c900) (op (op c910 c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op h (op (op c910 c900) c910)) c910)) s2_4) : (op (op (op c910 c900) (op (op c910 c900) c910)) c910) = (op (op (op c910 c901) (op (op c910 c900) c910)) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op c910 c901) (op (op c910 c900) c910)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s6_21 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x2 x0)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op h x0)) x0)) (s6_8 x0 x2).symm) : (op (op (op x0 x1) (op x2 x0)) x0) = (op (op (op x0 x1) (op (op x0 (i1 x2 x0)) x0)) x0)).trans ((s6_7 x0 x1 (i1 x2 x0)) : (op (op (op x0 x1) (op (op x0 (i1 x2 x0)) x0)) x0) = x1))
    have s6_40 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (s6_21 x0 x2 x0).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 x1) (op (op (op x0 x2) (op x0 x0)) x0)) x0)).trans ((s6_21 x0 x1 (op (op x0 x2) (op x0 x0))) : (op (op (op x0 x1) (op (op (op x0 x2) (op x0 x0)) x0)) x0) = x1))
    have s6_41 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (s6_8 (op x1 x2) x0).symm) : (op x0 x1) = (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1)).trans ((s6_40 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) = x2))
    exact (((s6_41 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s6_41 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e13 : ∀ (x0 x1 : M), (op (op x0 (i3 x1 x0)) x0) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 (i3 x1 x0)) x0) = x1)
  have e59 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e13 x0 x2).symm) : (op (op (op x0 x1) x2) x0) = (op (op (op x0 x1) (op (op x0 (i3 x2 x0)) x0)) x0)).trans ((e8 x0 x1 (i3 x2 x0)) : (op (op (op x0 x1) (op (op x0 (i3 x2 x0)) x0)) x0) = x1))
  have e172 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e9 (op x1 x2) x0).symm) : (op x0 x1) = (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1)).trans ((e59 x1 x2 (i1 x0 (op x1 x2))) : (op (op (op x1 x2) (i1 x0 (op x1 x2))) x1) = x2))
  intro ua ub
  exact (e172 ua ua ua).symm.trans (e172 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x0) (op (op x1 x2) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
