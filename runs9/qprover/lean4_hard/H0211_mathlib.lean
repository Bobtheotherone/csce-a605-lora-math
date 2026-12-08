import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x2 x3) (op x2 x1))) (op (op x1 x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x2 x3) (op x2 x1))) (op (op x1 x0) x1)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) (op x1 x0))) (op (op x0 x3) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op (op x1 x2) (op x1 x0))) (op (op x0 x3) x0)) x0) = x3)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op c910 (op (op c900 c900) (op c900 c910))) (op (op c910 c900) c910)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op (op c900 c900) (op c900 c910))) (op h c910)) c910)) s2_4) : (op (op (op c910 (op (op c900 c900) (op c900 c910))) (op (op c910 c900) c910)) c910) = (op (op (op c910 (op (op c900 c900) (op c900 c910))) (op (op c910 c901) c910)) c910))).trans ((s2_3 c910 c900 c900 c901) : (op (op (op c910 (op (op c900 c900) (op c900 c910))) (op (op c910 c901) c910)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) (op x1 x0))) (op (op x0 x3) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op (op x1 x2) (op x1 x0))) (op (op x0 x3) x0)) x0) = x3)
  have e9 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  obtain ⟨d1, e72⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 x0) (op x0 x1))) (op (op x1 x0) x1)) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) (op x0 x1))) (op (op x1 x0) x1)), fun x0 x1 => rfl⟩
  have e74 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e72 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 x0) (op x0 x1))) (op (op x1 x0) x1)) x1)).trans ((e8 x1 x0 x0 x0) : (op (op (op x1 (op (op x0 x0) (op x0 x1))) (op (op x1 x0) x1)) x1) = x0))
  have e81 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x2 x0))) (op (op x0 x3) x0)) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op h (op x2 x0))) (op (op x0 x3) x0)) x0)) (e9 x2 x1).symm) : (op (op (op x0 (op x1 (op x2 x0))) (op (op x0 x3) x0)) x0) = (op (op (op x0 (op (op x2 (i1 x1 x2)) (op x2 x0))) (op (op x0 x3) x0)) x0)).trans ((e8 x0 x2 (i1 x1 x2) x3) : (op (op (op x0 (op (op x2 (i1 x1 x2)) (op x2 x0))) (op (op x0 x3) x0)) x0) = x3))
  have e283 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (op (op x0 x2) x0)) x0)) (e74 x1 (op x0 x0)).symm) : (op (op (op x0 x1) (op (op x0 x2) x0)) x0) = (op (op (op x0 (op (d1 x1 (op x0 x0)) (op x0 x0))) (op (op x0 x2) x0)) x0)).trans ((e81 x0 (d1 x1 (op x0 x0)) x0 x2) : (op (op (op x0 (op (d1 x1 (op x0 x0)) (op x0 x0))) (op (op x0 x2) x0)) x0) = x2))
  have e306 : ∀ (x0 x1 x3 : M), (op (op x0 (op (op (op x0 x1) x3) x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) h) x0)) (fun (h : M) => ⟨(op (op x0 h) x0), (e283 x0 x1 h)⟩) (op (op x0 (op (op (op x0 x1) x3) x0)) x0) x3 (e283 x0 x1 (op (op (op x0 x1) x3) x0))
  have e307 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x0 x1) x2) x0)) x0) = x2 := fun x0 x1 x2 => ((e306 x0 x1 x2) : (op (op x0 (op (op (op x0 x1) x2) x0)) x0) = x2)
  have e308 : ∀ (x0 x1 x3 : M), (op x0 (op (op (op x0 x1) (op x3 x0)) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) (op h x0)) x0)) (fun (h : M) => ⟨(op x0 h), (e283 x0 x1 h)⟩) (op x0 (op (op (op x0 x1) (op x3 x0)) x0)) x3 (e283 x0 x1 (op (op (op x0 x1) (op x3 x0)) x0))
  have e309 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) (op x2 x0)) x0)) = x2 := fun x0 x1 x2 => ((e308 x0 x1 x2) : (op x0 (op (op (op x0 x1) (op x2 x0)) x0)) = x2)
  have e407 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op h x0)) x0)) (e307 x0 x0 x1).symm) : (op (op x0 (op x1 x0)) x0) = (op (op x0 (op (op (op x0 (op (op (op x0 x0) x1) x0)) x0) x0)) x0)).trans ((e307 x0 (op (op (op x0 x0) x1) x0) x0) : (op (op x0 (op (op (op x0 (op (op (op x0 x0) x1) x0)) x0) x0)) x0) = x0))
  have e456 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e309 x1 x0 x0).symm) : (op x0 x1) = (op (op x1 (op (op (op x1 x0) (op x0 x1)) x1)) x1)).trans ((e407 x1 (op (op x1 x0) (op x0 x1))) : (op (op x1 (op (op (op x1 x0) (op x0 x1)) x1)) x1) = x1))
  have e462 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e456 (d1 x1 x0) x0).symm : x0 = (op (d1 x1 x0) x0)).trans ((e74 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e462 ua ua).symm.trans (e462 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x2 x3) (op x2 x1))) (op (op x1 x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
