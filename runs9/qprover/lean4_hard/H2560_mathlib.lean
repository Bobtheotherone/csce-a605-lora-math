import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x0 (op x1 x0))) (op (op x0 x2) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x0 (op x1 x0))) (op (op x0 x2) x1))) := e0
  have j4 : ∀ (c910 c900 c901 : M), (op c910 (op c900 (op c910 c900))) = (op c910 (op c901 (op c910 c901))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 x2) x0))) = x1)
    have s4_8 : (op c910 (op c900 (op c910 c900))) = (op c910 (op c901 (op c910 c901))) := (hyp : (op c910 (op c900 (op c910 c900))) = (op c910 (op c901 (op c910 c901))))
    have s4_17 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 (op x0 x1))) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op x1 (op x0 x1))) (op h x0)))) (s4_5 x1 x2 x0).symm) : (op x0 (op (op x0 (op x1 (op x0 x1))) (op x2 x0))) = (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 (op (op x1 (op x2 (op x1 x2))) (op (op x2 x0) x1))) x0)))).trans ((s4_5 x0 x1 (op (op x1 (op x2 (op x1 x2))) (op (op x2 x0) x1))) : (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 (op (op x1 (op x2 (op x1 x2))) (op (op x2 x0) x1))) x0))) = x1))
    have s4_22 : c900 = c901 := ((((s4_17 c910 c900 c900).symm : c900 = (op c910 (op (op c910 (op c900 (op c910 c900))) (op c900 c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 c910)))) s4_8) : (op c910 (op (op c910 (op c900 (op c910 c900))) (op c900 c910))) = (op c910 (op (op c910 (op c901 (op c910 c901))) (op c900 c910))))).trans ((s4_17 c910 c901 c900) : (op c910 (op (op c910 (op c901 (op c910 c901))) (op c900 c910))) = c901))
    exact (s4_22 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (op (i2 x2 x1) (op x1 (i2 x2 x1)))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op x0 (op x1 x0)))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op x0 (op x1 x0)))) (fun a b h => j4 x1 a b h) x2)⟩
  have j8 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s8_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 x2) x0))) = x1)
    have s8_12 : ∀ (x0 x1 : M), (op x0 (op (i2 x1 x0) (op x0 (i2 x1 x0)))) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (op (i2 x1 x0) (op x0 (i2 x1 x0)))) = x1)
    have s8_16 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s8_49 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op (i2 x1 x0) x2) x0))) = (i2 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op (i2 x1 x0) x2) x0)))) (s8_12 x0 x1).symm) : (op x0 (op x1 (op (op (i2 x1 x0) x2) x0))) = (op x0 (op (op x0 (op (i2 x1 x0) (op x0 (i2 x1 x0)))) (op (op (i2 x1 x0) x2) x0)))).trans ((s8_9 x0 (i2 x1 x0) x2) : (op x0 (op (op x0 (op (i2 x1 x0) (op x0 (i2 x1 x0)))) (op (op (i2 x1 x0) x2) x0))) = (i2 x1 x0)))
    have s8_57 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (i2 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 (op h x0)))) (s8_12 (i2 x1 x0) x2).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op x1 (op (op (i2 x1 x0) (op (i2 x2 (i2 x1 x0)) (op (i2 x1 x0) (i2 x2 (i2 x1 x0))))) x0)))).trans ((s8_49 x0 x1 (op (i2 x2 (i2 x1 x0)) (op (i2 x1 x0) (i2 x2 (i2 x1 x0))))) : (op x0 (op x1 (op (op (i2 x1 x0) (op (i2 x2 (i2 x1 x0)) (op (i2 x1 x0) (i2 x2 (i2 x1 x0))))) x0))) = (i2 x1 x0)))
    have s8_71 : (i2 c900 c910) = (i2 c901 c910) := ((((s8_57 c910 c900 c910).symm : (i2 c900 c910) = (op c910 (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op c910 h)) s8_16) : (op c910 (op c900 (op c910 c910))) = (op c910 (op c901 (op c910 c910))))).trans ((s8_57 c910 c901 c910) : (op c910 (op c901 (op c910 c910))) = (i2 c901 c910)))
    have s8_77 : c900 = c901 := (((((s8_12 c910 c900).symm : c900 = (op c910 (op (i2 c900 c910) (op c910 (i2 c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c910 (i2 c900 c910))))) s8_71) : (op c910 (op (i2 c900 c910) (op c910 (i2 c900 c910)))) = (op c910 (op (i2 c901 c910) (op c910 (i2 c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op (i2 c901 c910) (op c910 h)))) s8_71) : (op c910 (op (i2 c901 c910) (op c910 (i2 c900 c910)))) = (op c910 (op (i2 c901 c910) (op c910 (i2 c901 c910)))))).trans ((s8_12 c910 c901) : (op c910 (op (i2 c901 c910) (op c910 (i2 c901 c910)))) = c901))
    exact (s8_77 : c900 = c901)
  obtain ⟨i4, e8⟩ : ∃ i4 : M → M → M, ∀ (x1 x2 : M), (op (i4 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j8 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j8 x1 a b h) x2)⟩
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 x2) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 x2) x0))) = x1)
  have e17 : ∀ (x0 x1 : M), (op (i4 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e8 x1 x0) : (op (i4 x0 x1) (op x1 x1)) = x0)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x0 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x0 (op x1 x0))), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x1))) = (d1 x1 x0) := fun x0 x1 => ((e28 x1 x0).symm : (op x0 (op x1 (op x0 x1))) = (d1 x1 x0))
  have e76 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op (op x1 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x1 x2) x0)))) (e29 x0 x1).symm) : (op x0 (op (d1 x1 x0) (op (op x1 x2) x0))) = (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 x2) x0)))).trans ((e10 x0 x1 x2) : (op x0 (op (op x0 (op x1 (op x0 x1))) (op (op x1 x2) x0))) = x1))
  have e77 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op (op (op x0 x3) x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op (op h x2) x0)), (e76 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op (op (op x0 x3) x2) x0)) x3 (e76 x0 (op x0 x3) x2)
  obtain ⟨d2, e78⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op (op x0 x0) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op (op x0 x0) x1)), fun x0 x1 => rfl⟩
  have e81 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e78 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op (op x0 x1) (op x0 x1)) x0))).trans ((e77 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op (op x0 x1) (op x0 x1)) x0)) = x1))
  have e98 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) (op h x0)))) (e76 x1 x2 x0).symm) : (op x0 (op (d1 x1 x0) (op x2 x0))) = (op x0 (op (d1 x1 x0) (op (op x1 (op (d1 x2 x1) (op (op x2 x0) x1))) x0)))).trans ((e76 x0 x1 (op (d1 x2 x1) (op (op x2 x0) x1))) : (op x0 (op (d1 x1 x0) (op (op x1 (op (d1 x2 x1) (op (op x2 x0) x1))) x0))) = x1))
  have e109 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 (i4 x1 x0)) := fun x0 x1 => (((e81 (i4 x1 x0) (op x0 x0)).symm : (op x0 x0) = (d2 (op (i4 x1 x0) (op x0 x0)) (i4 x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (i4 x1 x0))) (e17 x1 x0)) : (d2 (op (i4 x1 x0) (op x0 x0)) (i4 x1 x0)) = (d2 x1 (i4 x1 x0))))
  have e186 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op x2 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x2 x0)))) (fun (h : M) => ⟨(d1 h x0), (e98 x0 h x2)⟩) (d1 (op x0 (op x3 (op x2 x0))) x0) x3 (e98 x0 (op x0 (op x3 (op x2 x0))) x2)
  have e187 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op x2 x0))) x0) = x1 := fun x0 x1 x2 => ((e186 x0 x2 x1) : (d1 (op x0 (op x1 (op x2 x0))) x0) = x1)
  obtain ⟨d3, e211⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op x0 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e212 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d3 x1 x0) := fun x0 x1 => ((e211 x1 x0).symm : (op x0 (op x1 (op x1 x0))) = (d3 x1 x0))
  have e213 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e211 x0 x1)) : (d1 (d3 x0 x1) x1) = (d1 (op x1 (op x0 (op x0 x1))) x1)).trans ((e187 x1 x0 x0) : (d1 (op x1 (op x0 (op x0 x1))) x1) = x0))
  have e215 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = (i4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) x0)) (e17 x1 x0).symm) : (d1 (op x0 x1) x0) = (d1 (op x0 (op (i4 x1 x0) (op x0 x0))) x0)).trans ((e187 x0 (i4 x1 x0) x0) : (d1 (op x0 (op (i4 x1 x0) (op x0 x0))) x0) = (i4 x1 x0)))
  have e292 : ∀ (x0 x1 : M), (i4 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((((e215 x1 (op x0 (op x0 x1))).symm : (i4 (op x0 (op x0 x1)) x1) = (d1 (op x1 (op x0 (op x0 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e212 x1 x0)) : (d1 (op x1 (op x0 (op x0 x1))) x1) = (d1 (d3 x0 x1) x1))).trans ((e213 x0 x1) : (d1 (d3 x0 x1) x1) = x0))
  have e332 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e109 x0 (op x1 (op x1 x0))) : (op x0 x0) = (d2 (op x1 (op x1 x0)) (i4 (op x1 (op x1 x0)) x0))).trans ((congrArg (fun (h : M) => (d2 (op x1 (op x1 x0)) h)) (e292 x1 x0)) : (d2 (op x1 (op x1 x0)) (i4 (op x1 (op x1 x0)) x0)) = (d2 (op x1 (op x1 x0)) x1))).trans ((e81 x1 (op x1 x0)) : (d2 (op x1 (op x1 x0)) x1) = (op x1 x0)))
  have e347 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x0)) = x1 := fun x0 x1 => (((e332 (op x0 x0) (i4 x1 x0)) : (op (op x0 x0) (op x0 x0)) = (op (i4 x1 x0) (op x0 x0))).trans ((e17 x1 x0) : (op (i4 x1 x0) (op x0 x0)) = x1))
  intro ua ub
  exact (e347 ua ua).symm.trans (e347 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x0 (op x1 x0))) (op (op x0 x2) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
