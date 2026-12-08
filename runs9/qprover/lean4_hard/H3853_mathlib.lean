import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x2 (op x1 x1))) (op x0 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x2 (op x1 x1))) (op x0 x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 (op x0 x0))) (op x2 x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x0 (op x1 (op x0 x0))) (op x2 x0))) = x2)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c910 (op c900 (op c910 c910))) (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 (op c900 (op c910 c910))) h))) s2_4) : (op c910 (op (op c910 (op c900 (op c910 c910))) (op c900 c910))) = (op c910 (op (op c910 (op c900 (op c910 c910))) (op c901 c910))))).trans ((s2_3 c910 c900 c901) : (op c910 (op (op c910 (op c900 (op c910 c910))) (op c901 c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 (op x0 x0))) (op x2 x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x0 (op x1 (op x0 x0))) (op x2 x0))) = x2)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  obtain ⟨d1, e113⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 (op x1 x1))) (op x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x0 (op x1 x1))) (op x0 x1)), fun x0 x1 => rfl⟩
  have e114 : ∀ (x0 x1 : M), (op (op x0 (op x1 (op x0 x0))) (op x1 x0)) = (d1 x1 x0) := fun x0 x1 => ((e113 x1 x0).symm : (op (op x0 (op x1 (op x0 x0))) (op x1 x0)) = (d1 x1 x0))
  have e141 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h (op x1 x0)))) (e8 x0 x0 x0).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op (op x0 (op (op x0 (op x0 (op x0 x0))) (op x0 x0))) (op x1 x0)))).trans ((e8 x0 (op x0 (op x0 (op x0 x0))) x1) : (op x0 (op (op x0 (op (op x0 (op x0 (op x0 x0))) (op x0 x0))) (op x1 x0))) = x1))
  have e191 : ∀ (x0 x2 : M), (op x0 (op (op x0 x2) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h x0)), (e141 x0 h)⟩) (op x0 (op (op x0 x2) x0)) x2 (e141 x0 (op x0 x2))
  have e192 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x0)) = x1 := fun x0 x1 => ((e191 x0 x1) : (op x0 (op (op x0 x1) x0)) = x1)
  have e195 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e9 x1 x0).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op (i1 x1 x0) x0)))).trans ((e141 x0 (i1 x1 x0)) : (op x0 (op x0 (op (i1 x1 x0) x0))) = (i1 x1 x0)))
  have e283 : ∀ (x0 : M), (i1 x0 x0) = (d1 x0 x0) := fun x0 => (((((e195 x0 x0).symm : (i1 x0 x0) = (op x0 (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e10 x0 x0).symm) : (op x0 (op x0 x0)) = (op (i1 (op x0 x0) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e195 x0 (op x0 x0)).symm) : (op (i1 (op x0 x0) x0) (op x0 x0)) = (op (op x0 (op x0 (op x0 x0))) (op x0 x0)))).trans ((e114 x0 x0) : (op (op x0 (op x0 (op x0 x0))) (op x0 x0)) = (d1 x0 x0)))
  have e288 : ∀ (x0 : M), (op (d1 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e283 x0).symm) : (op (d1 x0 x0) x0) = (op (i1 x0 x0) x0)).trans ((e9 x0 x0) : (op (i1 x0 x0) x0) = x0))
  have e301 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x1 x1) := fun x0 x1 => ((((e192 x1 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (op x1 (op (op x1 (op x0 (op x1 x1))) x1))).trans ((congrArg (fun (h : M) => (op x1 (op (op x1 (op x0 (op x1 x1))) h))) (e288 x1).symm) : (op x1 (op (op x1 (op x0 (op x1 x1))) x1)) = (op x1 (op (op x1 (op x0 (op x1 x1))) (op (d1 x1 x1) x1))))).trans ((e8 x1 x0 (d1 x1 x1)) : (op x1 (op (op x1 (op x0 (op x1 x1))) (op (d1 x1 x1) x1))) = (d1 x1 x1)))
  have e386 : ∀ (x0 x1 : M), (d1 x0 x0) = x1 := fun x0 x1 => (((e301 (i1 x1 (op x0 x0)) x0).symm : (d1 x0 x0) = (op (i1 x1 (op x0 x0)) (op x0 x0))).trans ((e9 x1 (op x0 x0)) : (op (i1 x1 (op x0 x0)) (op x0 x0)) = x1))
  intro ua ub
  exact (e386 ua ua).symm.trans (e386 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x2 (op x1 x1))) (op x0 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
