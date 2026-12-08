import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x2 (op x1 x0))) (op (op x1 x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x2 (op x1 x0))) (op (op x1 x0) x1)) x1) := e0
  have j6 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c910) = (op (op c910 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x0 x2))) (op (op x0 x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x1 (op x0 x2))) (op (op x0 x2) x0)) x0) = x2)
    have s6_12 : (op (op c910 c900) c910) = (op (op c910 c901) c910) := (hyp : (op (op c910 c900) c910) = (op (op c910 c901) c910))
    have s6_28 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x0 x2) x0)) x0)) (s6_7 (op x0 x2) x0 x1).symm) : (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = (op (op (op x0 (op (op (op (op x0 x2) (op x0 (op (op x0 x2) x1))) (op (op (op x0 x2) x1) (op x0 x2))) (op x0 x2))) (op (op x0 x2) x0)) x0)).trans ((s6_7 x0 (op (op (op x0 x2) (op x0 (op (op x0 x2) x1))) (op (op (op x0 x2) x1) (op x0 x2))) x2) : (op (op (op x0 (op (op (op (op x0 x2) (op x0 (op (op x0 x2) x1))) (op (op (op x0 x2) x1) (op x0 x2))) (op x0 x2))) (op (op x0 x2) x0)) x0) = x2))
    have s6_38 : c900 = c901 := ((((s6_28 c910 c900 c900).symm : c900 = (op (op (op c910 c900) (op (op c910 c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 c900) h) c910)) s6_12) : (op (op (op c910 c900) (op (op c910 c900) c910)) c910) = (op (op (op c910 c900) (op (op c910 c901) c910)) c910))).trans ((s6_28 c910 c900 c901) : (op (op (op c910 c900) (op (op c910 c901) c910)) c910) = c901))
    exact (s6_38 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x0 x2))) (op (op x0 x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x1 (op x0 x2))) (op (op x0 x2) x0)) x0) = x2)
  have e13 : ∀ (x0 x1 : M), (op (op x0 (i3 x1 x0)) x0) = x1 := fun x0 x1 => ((e6 x0 x1) : (op (op x0 (i3 x1 x0)) x0) = x1)
  obtain ⟨d1, e47⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 (op x1 x0))) (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op (op x1 (op x0 (op x1 x0))) (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e47 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op x0 (op x1 x0))) (op (op x1 x0) x1)) x1)).trans ((e8 x1 x0 x0) : (op (op (op x1 (op x0 (op x1 x0))) (op (op x1 x0) x1)) x1) = x0))
  have e55 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x0 x2) x0)) x0)) (e13 (op x0 x2) x1).symm) : (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = (op (op (op x0 (op (op (op x0 x2) (i3 x1 (op x0 x2))) (op x0 x2))) (op (op x0 x2) x0)) x0)).trans ((e8 x0 (op (op x0 x2) (i3 x1 (op x0 x2))) x2) : (op (op (op x0 (op (op (op x0 x2) (i3 x1 (op x0 x2))) (op x0 x2))) (op (op x0 x2) x0)) x0) = x2))
  have e110 : ∀ (x0 x1 x3 : M), (op (op x0 (op (op (op x0 x1) x3) x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) h) x0)) (fun (h : M) => ⟨(op (op x0 h) x0), (e55 x0 x1 h)⟩) (op (op x0 (op (op (op x0 x1) x3) x0)) x0) x3 (e55 x0 x1 (op (op (op x0 x1) x3) x0))
  have e111 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x0 x1) x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e110 x0 x1 x2) : (op (op x0 (op (op (op x0 x1) x2) x0)) x0) = x2)
  have e112 : ∀ (x0 x1 x3 : M), (op x0 (op (op (op x0 x1) (op x3 x0)) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) (op h x0)) x0)) (fun (h : M) => ⟨(op x0 h), (e55 x0 x1 h)⟩) (op x0 (op (op (op x0 x1) (op x3 x0)) x0)) x3 (e55 x0 x1 (op (op (op x0 x1) (op x3 x0)) x0))
  have e113 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) (op x2 x0)) x0)) = x2 := fun x0 x1 x2 => ((e112 x0 x1 x2) : (op x0 (op (op (op x0 x1) (op x2 x0)) x0)) = x2)
  have e181 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op h x0)) x0)) (e111 x0 x0 x1).symm) : (op (op x0 (op x1 x0)) x0) = (op (op x0 (op (op (op x0 (op (op (op x0 x0) x1) x0)) x0) x0)) x0)).trans ((e111 x0 (op (op (op x0 x0) x1) x0) x0) : (op (op x0 (op (op (op x0 (op (op (op x0 x0) x1) x0)) x0) x0)) x0) = x0))
  have e225 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e113 x1 x0 x0).symm) : (op x0 x1) = (op (op x1 (op (op (op x1 x0) (op x0 x1)) x1)) x1)).trans ((e181 x1 (op (op x1 x0) (op x0 x1))) : (op (op x1 (op (op (op x1 x0) (op x0 x1)) x1)) x1) = x1))
  have e231 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e225 (d1 x1 x0) x0).symm : x0 = (op (d1 x1 x0) x0)).trans ((e49 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e231 ua ua).symm.trans (e231 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x2 (op x1 x0))) (op (op x1 x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
