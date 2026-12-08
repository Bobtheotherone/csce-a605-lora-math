import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 (op x1 x0))) x1) (op (op x1 x1) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 (op x1 x0))) x1) (op (op x1 x1) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op (op x0 x0) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op (op x0 x0) x0)) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op c910 (op c910 c900))) c910) (op (op c910 c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) (op c910 h)) c910) (op (op c910 c910) c910))) s2_4) : (op (op (op (op c910 c900) (op c910 (op c910 c900))) c910) (op (op c910 c910) c910)) = (op (op (op (op c910 c900) (op c910 (op c910 c901))) c910) (op (op c910 c910) c910)))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c900) (op c910 (op c910 c901))) c910) (op (op c910 c910) c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op (op x0 x0) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op (op x0 x0) x0)) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_8 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x1 x2))) x1) (op (op x1 x1) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h (op x1 (op x1 x2))) x1) (op (op x1 x1) x1))) (s4_6 x1 x0).symm) : (op (op (op x0 (op x1 (op x1 x2))) x1) (op (op x1 x1) x1)) = (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x1 x2))) x1) (op (op x1 x1) x1))).trans ((s4_5 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x1 x2))) x1) (op (op x1 x1) x1)) = x2))
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x1) (op (op x1 x1) x1)) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) x1) (op (op x1 x1) x1))) (s4_6 x1 x2).symm) : (op (op (op x0 (op x1 x2)) x1) (op (op x1 x1) x1)) = (op (op (op x0 (op x1 (op x1 (i1 x2 x1)))) x1) (op (op x1 x1) x1))).trans ((s4_10 x0 x1 (i1 x2 x1)) : (op (op (op x0 (op x1 (op x1 (i1 x2 x1)))) x1) (op (op x1 x1) x1)) = (i1 x2 x1)))
    have s4_20 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_15 c900 c910 c900).symm : (i1 c900 c910) = (op (op (op c900 (op c910 c900)) c910) (op (op c910 c910) c910))).trans ((congrArg (fun (h : M) => (op (op h c910) (op (op c910 c910) c910))) s4_8) : (op (op (op c900 (op c910 c900)) c910) (op (op c910 c910) c910)) = (op (op (op c901 (op c910 c901)) c910) (op (op c910 c910) c910)))).trans ((s4_15 c901 c910 c901) : (op (op (op c901 (op c910 c901)) c910) (op (op c910 c910) c910)) = (i1 c901 c910)))
    have s4_23 : c900 = c901 := ((((s4_6 c910 c900).symm : c900 = (op c910 (i1 c900 c910))).trans ((congrArg (fun (h : M) => (op c910 h)) s4_20) : (op c910 (i1 c900 c910)) = (op c910 (i1 c901 c910)))).trans ((s4_6 c910 c901) : (op c910 (i1 c901 c910)) = c901))
    exact (s4_23 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x0)) x1) x0 (e4 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op (op x0 x0) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) (op x0 (op x0 x2))) x0) (op (op x0 x0) x0)) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x0)) x1) = x0)
  have e15 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = (i1 x1 (i2 x1 x0)) := fun x0 x1 => (((e8 (i2 x1 x0) (op x0 (i2 x1 x0))).symm : (op x0 (i2 x1 x0)) = (i1 (op (i2 x1 x0) (op x0 (i2 x1 x0))) (i2 x1 x0))).trans ((congrArg (fun (h : M) => (i1 h (i2 x1 x0))) (e9 x1 x0)) : (i1 (op (i2 x1 x0) (op x0 (i2 x1 x0))) (i2 x1 x0)) = (i1 x1 (i2 x1 x0))))
  have e19 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (op x0 (op x0 (op x3 (op (op x0 x0) x0))))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op (op x0 x0) x0))) (fun (h : M) => ⟨(op (op (op x0 x1) (op x0 (op x0 h))) x0), (e6 x0 x1 h)⟩) (op (op (op x0 x1) (op x0 (op x0 (op x3 (op (op x0 x0) x0))))) x0) x3 (e6 x0 x1 (op x3 (op (op x0 x0) x0)))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (op x0 (op x2 (op (op x0 x0) x0))))) x0) = x2 := fun x0 x1 x2 => ((e19 x0 x1 x2) : (op (op (op x0 x1) (op x0 (op x0 (op x2 (op (op x0 x0) x0))))) x0) = x2)
  obtain ⟨d2, e45⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x1 x1) x1)) := ⟨fun x0 x1 => (op x0 (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e46 : ∀ (x0 x1 : M), (op x0 (op (op x1 x1) x1)) = (d2 x0 x1) := fun x0 x1 => ((e45 x0 x1).symm : (op x0 (op (op x1 x1) x1)) = (d2 x0 x1))
  have e52 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (i1 (d2 x1 x0) x1) := fun x0 x1 => (((e8 x1 (op (op x0 x0) x0)).symm : (op (op x0 x0) x0) = (i1 (op x1 (op (op x0 x0) x0)) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e46 x1 x0)) : (i1 (op x1 (op (op x0 x0) x0)) x1) = (i1 (d2 x1 x0) x1)))
  have e53 : ∀ (x0 : M), (i2 (d2 x0 x0) (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h (op x0 x0))) (e46 x0 x0).symm) : (i2 (d2 x0 x0) (op x0 x0)) = (i2 (op x0 (op (op x0 x0) x0)) (op x0 x0))).trans ((e10 x0 (op x0 x0)) : (i2 (op x0 (op (op x0 x0) x0)) (op x0 x0)) = x0))
  have e68 : ∀ (x0 : M), (op (op x0 x0) x0) = (i1 (d2 x0 x0) x0) := fun x0 => ((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e53 x0).symm) : (op (op x0 x0) x0) = (op (op x0 x0) (i2 (d2 x0 x0) (op x0 x0)))).trans ((e15 (op x0 x0) (d2 x0 x0)) : (op (op x0 x0) (i2 (d2 x0 x0) (op x0 x0))) = (i1 (d2 x0 x0) (i2 (d2 x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (i1 (d2 x0 x0) h)) (e53 x0)) : (i1 (d2 x0 x0) (i2 (d2 x0 x0) (op x0 x0))) = (i1 (d2 x0 x0) x0)))
  have e83 : ∀ (x0 x1 x2 : M), (op x0 (i1 (d2 x1 x2) x1)) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e52 x2 x1).symm) : (op x0 (i1 (d2 x1 x2) x1)) = (op x0 (op (op x2 x2) x2))).trans ((e46 x0 x2) : (op x0 (op (op x2 x2) x2)) = (d2 x0 x2)))
  have e182 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (op x0 (d2 x2 x0)))) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 (op x0 h))) x0)) (e83 x2 x0 x0).symm) : (op (op (op x0 x1) (op x0 (op x0 (d2 x2 x0)))) x0) = (op (op (op x0 x1) (op x0 (op x0 (op x2 (i1 (d2 x0 x0) x0))))) x0)).trans ((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 (op x0 (op x2 h)))) x0)) (e68 x0).symm) : (op (op (op x0 x1) (op x0 (op x0 (op x2 (i1 (d2 x0 x0) x0))))) x0) = (op (op (op x0 x1) (op x0 (op x0 (op x2 (op (op x0 x0) x0))))) x0))).trans ((e24 x0 x1 x2) : (op (op (op x0 x1) (op x0 (op x0 (op x2 (op (op x0 x0) x0))))) x0) = x2))
  obtain ⟨d3, e184⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x0) (op x1 (op x1 (d2 x0 x1)))) := ⟨fun x0 x1 => (op (op x1 x0) (op x1 (op x1 (d2 x0 x1)))), fun x0 x1 => rfl⟩
  have e186 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e184 x0 x1)) : (op (d3 x0 x1) x1) = (op (op (op x1 x0) (op x1 (op x1 (d2 x0 x1)))) x1)).trans ((e182 x1 x0 x0) : (op (op (op x1 x0) (op x1 (op x1 (d2 x0 x1)))) x1) = x0))
  obtain ⟨d4, e190⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (d2 x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e192 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d4 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e190 x2 x0)) : (op (op (op x0 x1) (d4 x2 x0)) x0) = (op (op (op x0 x1) (op x0 (op x0 (d2 x2 x0)))) x0)).trans ((e182 x0 x1 x2) : (op (op (op x0 x1) (op x0 (op x0 (d2 x2 x0)))) x0) = x2))
  have e237 : ∀ (x0 x1 x2 : M), (op (op x0 (d4 x1 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d4 x1 x2)) x2)) (e7 x2 x0).symm) : (op (op x0 (d4 x1 x2)) x2) = (op (op (op x2 (i1 x0 x2)) (d4 x1 x2)) x2)).trans ((e192 x2 (i1 x0 x2) x1) : (op (op (op x2 (i1 x0 x2)) (d4 x1 x2)) x2) = x1))
  have e527 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e186 x0 (d4 x2 x1)).symm) : (op x0 x1) = (op (op (d3 x0 (d4 x2 x1)) (d4 x2 x1)) x1)).trans ((e237 (d3 x0 (d4 x2 x1)) x2 x1) : (op (op (d3 x0 (d4 x2 x1)) (d4 x2 x1)) x1) = x2))
  intro ua ub
  exact (e527 ua ua ua).symm.trans (e527 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) (op x1 (op x1 x0))) x1) (op (op x1 x1) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
