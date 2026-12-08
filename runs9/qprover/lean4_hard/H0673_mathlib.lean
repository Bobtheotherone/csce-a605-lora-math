import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x1) x0)) (op x2 (op (op x1 x1) x2))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x1) x0)) (op x2 (op (op x1 x1) x2)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op (op c910 c910) c900)) = (op c901 (op (op c910 c910) c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 x0) x1)) (op x2 (op (op x0 x0) x2)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 x0) x1)) (op x2 (op (op x0 x0) x2)))) = x1)
    have s2_4 : (op c900 (op (op c910 c910) c900)) = (op c901 (op (op c910 c910) c901)) := (hyp : (op c900 (op (op c910 c910) c900)) = (op c901 (op (op c910 c910) c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op (op c910 c910) c900)) (op c900 (op (op c910 c910) c900))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 (op (op c910 c910) c900))))) s2_4) : (op c910 (op (op c900 (op (op c910 c910) c900)) (op c900 (op (op c910 c910) c900)))) = (op c910 (op (op c901 (op (op c910 c910) c901)) (op c900 (op (op c910 c910) c900)))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 (op (op c910 c910) c901)) (op c900 (op (op c910 c910) c900)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 x1) (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 x1) x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 x1) x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x1 x1) x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op (op x1 x1) x0)) x1) x0 (e2 x1 (op x0 (op (op x1 x1) x0)))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 x0) x1)) (op x2 (op (op x0 x0) x2)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 x0) x1)) (op x2 (op (op x0 x0) x2)))) = x1)
  have e16 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x1 x1) x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op (op x1 x1) x0)) x1) = x0)
  have e27 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 x1) (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op (op x1 x1) h)), (e16 h x1)⟩) (op (i1 x2 x1) (op (op x1 x1) (i1 x2 x1))) x2 (e16 (i1 x2 x1) x1)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op x0 (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op x0 (op (op x1 x1) x0)) = (d1 x0 x1) := fun x0 x1 => ((e28 x0 x1).symm : (op x0 (op (op x1 x1) x0)) = (d1 x0 x1))
  have e31 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e28 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op (op x1 x1) (i1 x0 x1)))).trans ((e27 x1 x0) : (op (i1 x0 x1) (op (op x1 x1) (i1 x0 x1))) = x0))
  have e43 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (d1 x2 x0))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) h))) (e29 x2 x0).symm) : (op x0 (op (d1 x1 x0) (d1 x2 x0))) = (op x0 (op (d1 x1 x0) (op x2 (op (op x0 x0) x2))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x2 (op (op x0 x0) x2))))) (e29 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op x2 (op (op x0 x0) x2)))) = (op x0 (op (op x1 (op (op x0 x0) x1)) (op x2 (op (op x0 x0) x2)))))).trans ((e14 x0 x1 x2) : (op x0 (op (op x1 (op (op x0 x0) x1)) (op x2 (op (op x0 x0) x2)))) = x1))
  obtain ⟨d2, e45⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (d1 x0 x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e47 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e45 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (d1 x1 x0)))).trans ((e43 x0 x1 x1) : (op x0 (op (d1 x1 x0) (d1 x1 x0))) = x1))
  have e53 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) h))) (e31 x2 x0).symm) : (op x0 (op (d1 x1 x0) x2)) = (op x0 (op (d1 x1 x0) (d1 (i1 x2 x0) x0)))).trans ((e43 x0 x1 (i1 x2 x0)) : (op x0 (op (d1 x1 x0) (d1 (i1 x2 x0) x0))) = x1))
  have e87 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e47 (d1 x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (d1 x2 x0) (d2 x1 (d1 x2 x0))))).trans ((e53 x0 x2 (d2 x1 (d1 x2 x0))) : (op x0 (op (d1 x2 x0) (d2 x1 (d1 x2 x0)))) = x2))
  intro ua ub
  exact (e87 ua ua ua).symm.trans (e87 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x1) x0)) (op x2 (op (op x1 x1) x2))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
