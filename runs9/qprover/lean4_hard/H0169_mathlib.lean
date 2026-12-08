import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op x2 (op x0 x2))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op x2 (op x0 x2))) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x2))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x2))) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : ∀ (x0 : M), (op c910 (op c910 (op (op (op c901 c910) (op x0 (op c900 x0))) c910))) = c900 := fun x0 => (((congrArg (fun (h : M) => (op c910 (op c910 (op (op h (op x0 (op c900 x0))) c910)))) s2_4.symm) : (op c910 (op c910 (op (op (op c901 c910) (op x0 (op c900 x0))) c910))) = (op c910 (op c910 (op (op (op c900 c910) (op x0 (op c900 x0))) c910)))).trans ((s2_3 c910 c900 x0) : (op c910 (op c910 (op (op (op c900 c910) (op x0 (op c900 x0))) c910))) = c900))
    have s2_8 : c900 = c901 := ((((s2_5 c910).symm : c900 = (op c910 (op c910 (op (op (op c901 c910) (op c910 (op c900 c910))) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op (op (op c901 c910) (op c910 h)) c910)))) s2_4) : (op c910 (op c910 (op (op (op c901 c910) (op c910 (op c900 c910))) c910))) = (op c910 (op c910 (op (op (op c901 c910) (op c910 (op c901 c910))) c910))))).trans ((s2_3 c910 c901 c910) : (op c910 (op c910 (op (op (op c901 c910) (op c910 (op c901 c910))) c910))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x2))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x2))) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_8 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 (op (i1 x1 x0) x2))) x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op h (op x2 (op (i1 x1 x0) x2))) x0)))) (s4_6 x1 x0).symm) : (op x0 (op x0 (op (op x1 (op x2 (op (i1 x1 x0) x2))) x0))) = (op x0 (op x0 (op (op (op (i1 x1 x0) x0) (op x2 (op (i1 x1 x0) x2))) x0)))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op x0 (op x0 (op (op (op (i1 x1 x0) x0) (op x2 (op (i1 x1 x0) x2))) x0))) = (i1 x1 x0)))
    have s4_21 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op x1 (op x0 x1)) x0))) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op x1 (op x0 h)) x0)))) (s4_6 x1 x0).symm) : (op x0 (op x0 (op (op x1 (op x0 x1)) x0))) = (op x0 (op x0 (op (op x1 (op x0 (op (i1 x1 x0) x0))) x0)))).trans ((s4_10 x0 x1 x0) : (op x0 (op x0 (op (op x1 (op x0 (op (i1 x1 x0) x0))) x0))) = (i1 x1 x0)))
    have s4_28 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_21 c910 c900).symm : (i1 c900 c910) = (op c910 (op c910 (op (op c900 (op c910 c900)) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op h c910)))) s4_8) : (op c910 (op c910 (op (op c900 (op c910 c900)) c910))) = (op c910 (op c910 (op (op c901 (op c910 c901)) c910))))).trans ((s4_21 c910 c901) : (op c910 (op c910 (op (op c901 (op c910 c901)) c910))) = (i1 c901 c910)))
    have s4_37 : c900 = c901 := ((((s4_6 c900 c910).symm : c900 = (op (i1 c900 c910) c910)).trans ((congrArg (fun (h : M) => (op h c910)) s4_28) : (op (i1 c900 c910) c910) = (op (i1 c901 c910) c910))).trans ((s4_6 c901 c910) : (op (i1 c901 c910) c910) = c901))
    exact (s4_37 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x2))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op x2 (op x1 x2))) x0))) = x1)
  have e11 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0)
  have e46 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op x0 x3) x0) (op x2 (op (op x0 x3) x2))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op h x0) (op x2 (op h x2))) x0)), (e8 x0 h x2)⟩) (op x0 (op (op (op (op x0 x3) x0) (op x2 (op (op x0 x3) x2))) x0)) x3 (e8 x0 (op x0 x3) x2)
  obtain ⟨d1, e47⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x0 x1) (op x0 (op x0 x0))) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op x0 x1) (op x0 (op x0 x0))) x1)), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e47 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op x1 x0) (op x1 (op x1 x1))) x0)))).trans ((e8 x0 x1 x1) : (op x0 (op x0 (op (op (op x1 x0) (op x1 (op x1 x1))) x0))) = x1))
  have e50 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e47 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op x0 x1) x0) (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0))).trans ((e46 x0 (op x0 x1) x1) : (op x0 (op (op (op (op x0 x1) x0) (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0)) = x1))
  have e74 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op x1 x0) h) x0)))) (e11 x2 x1).symm) : (op x0 (op x0 (op (op (op x1 x0) x2) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (i2 x2 x1) (op x1 (i2 x2 x1)))) x0)))).trans ((e8 x0 x1 (i2 x2 x1)) : (op x0 (op x0 (op (op (op x1 x0) (op (i2 x2 x1) (op x1 (i2 x2 x1)))) x0))) = x1))
  obtain ⟨d4, e126⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e127 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d4 x1 x0) := fun x0 x1 => ((e126 x1 x0).symm : (op x0 (op x0 (op x1 x0))) = (d4 x1 x0))
  have e166 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e50 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (op x0 (op x0 (op x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e127 x0 x1)) : (d1 (op x0 (op x0 (op x1 x0))) x0) = (d1 (d4 x1 x0) x0)))
  have e438 : ∀ (x0 x1 x2 : M), (d4 (op (op x0 x1) x2) x1) = x0 := fun x0 x1 x2 => ((((e49 x1 (d4 (op (op x0 x1) x2) x1)).symm : (d4 (op (op x0 x1) x2) x1) = (op x1 (d1 (d4 (op (op x0 x1) x2) x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e166 x1 (op (op x0 x1) x2)).symm) : (op x1 (d1 (d4 (op (op x0 x1) x2) x1) x1)) = (op x1 (op x1 (op (op (op x0 x1) x2) x1))))).trans ((e74 x1 x0 x2) : (op x1 (op x1 (op (op (op x0 x1) x2) x1))) = x0))
  have e444 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h x1)) (e49 (op x2 x1) x0).symm) : (d4 x0 x1) = (d4 (op (op x2 x1) (d1 x0 (op x2 x1))) x1)).trans ((e438 x2 x1 (d1 x0 (op x2 x1))) : (d4 (op (op x2 x1) (d1 x0 (op x2 x1))) x1) = x2))
  intro ua ub
  exact (e444 ua ua ua).symm.trans (e444 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op x2 (op x0 x2))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
