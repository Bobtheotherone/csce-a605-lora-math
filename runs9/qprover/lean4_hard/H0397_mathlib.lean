import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op (op x0 x0) x0) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op (op x0 x0) x0) x1) (op x2 x1))))) := e0
  have j4 : ∀ (c910 c900 c901 : M), (op (op (op c900 c900) c900) c910) = (op (op (op c901 c901) c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op (op x1 x1) x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op (op x1 x1) x1) x0) (op x2 x0))))) = x1)
    have s4_8 : (op (op (op c900 c900) c900) c910) = (op (op (op c901 c901) c901) c910) := (hyp : (op (op (op c900 c900) c900) c910) = (op (op (op c901 c901) c901) c910))
    have s4_11 : c900 = c901 := ((((s4_5 c910 c900 c900).symm : c900 = (op c910 (op c910 (op c910 (op (op (op (op c900 c900) c900) c910) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op h (op c900 c910)))))) s4_8) : (op c910 (op c910 (op c910 (op (op (op (op c900 c900) c900) c910) (op c900 c910))))) = (op c910 (op c910 (op c910 (op (op (op (op c901 c901) c901) c910) (op c900 c910))))))).trans ((s4_5 c910 c901 c900) : (op c910 (op c910 (op c910 (op (op (op (op c901 c901) c901) c910) (op c900 c910))))) = c901))
    exact (s4_11 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i2 x2 x1) (i2 x2 x1)) (i2 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x0) x0) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x0) x0) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op (op x0 x0) x0) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op (op x0 x0) x0) x1) x1) x0 (e4 x1 (op (op (op x0 x0) x0) x1))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (op (op x1 x1) x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op (op (op x1 x1) x1) x0) (op x2 x0))))) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op (op x0 x0) x0) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op (op x0 x0) x0) x1) x1) = x0)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e18 : ∀ (x0 x1 : M), (i2 (op (d1 x0) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) x1)) (e13 x0).symm) : (i2 (op (d1 x0) x1) x1) = (i2 (op (op (op x0 x0) x0) x1) x1)).trans ((e10 x0 x1) : (i2 (op (op (op x0 x0) x0) x1) x1) = x0))
  have e19 : ∀ (x1 x2 : M), (op (d1 (i2 x2 x1)) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i2 h x1)) (fun (h : M) => ⟨(op (d1 h) x1), (e18 h x1)⟩) (op (d1 (i2 x2 x1)) x1) x2 (e18 (i2 x2 x1) x1)
  have e20 : ∀ (x0 x1 : M), (op (d1 (i2 x0 x1)) x1) = x0 := fun x0 x1 => ((e19 x1 x0) : (op (d1 (i2 x0 x1)) x1) = x0)
  have e32 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op (d1 x1) x0) (op x2 x0))))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op h x0) (op x2 x0)))))) (e13 x1).symm) : (op x0 (op x0 (op x0 (op (op (d1 x1) x0) (op x2 x0))))) = (op x0 (op x0 (op x0 (op (op (op (op x1 x1) x1) x0) (op x2 x0)))))).trans ((e6 x0 x1 x2) : (op x0 (op x0 (op x0 (op (op (op (op x1 x1) x1) x0) (op x2 x0))))) = x1))
  have e33 : ∀ (x0 x2 x3 : M), (op x0 (op x0 (op (op (d1 (op x0 x3)) x0) (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op x0 (op (op (d1 h) x0) (op x2 x0)))), (e32 x0 h x2)⟩) (op x0 (op x0 (op (op (d1 (op x0 x3)) x0) (op x2 x0)))) x3 (e32 x0 (op x0 x3) x2)
  obtain ⟨d2, e34⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op x1 (op (op (d1 x0) x1) (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x1 (op (op (d1 x0) x1) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e36 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e34 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op x0 (op (op (d1 x1) x0) (op x1 x0)))))).trans ((e32 x0 x1 x1) : (op x0 (op x0 (op x0 (op (op (d1 x1) x0) (op x1 x0))))) = x1))
  have e38 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (d1 (op x0 x1)) x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e33 x0 x2 x1) : (op x0 (op x0 (op (op (d1 (op x0 x1)) x0) (op x2 x0)))) = x1)
  obtain ⟨d5, e97⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x1 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e98 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d5 x1 x0) := fun x0 x1 => ((e97 x1 x0).symm : (op x0 (op x0 (op x0 x1))) = (d5 x1 x0))
  have e127 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d5 (d2 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e36 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op x0 (d2 x1 x0))))).trans ((e98 x0 (d2 x1 x0)) : (op x0 (op x0 (op x0 (d2 x1 x0)))) = (d5 (d2 x1 x0) x0)))
  have e135 : ∀ (x0 x1 : M), (op x0 (d5 x1 x0)) = (d5 (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e98 x0 x1).symm) : (op x0 (d5 x1 x0)) = (op x0 (op x0 (op x0 (op x0 x1))))).trans ((e98 x0 (op x0 x1)) : (op x0 (op x0 (op x0 (op x0 x1)))) = (d5 (op x0 x1) x0)))
  have e233 : ∀ (x0 x1 x2 : M), (d5 (d2 (op (op (d1 (op x0 x1)) x0) (op x2 x0)) x0) x0) = x1 := fun x0 x1 x2 => (((e127 x0 (op (op (d1 (op x0 x1)) x0) (op x2 x0))).symm : (d5 (d2 (op (op (d1 (op x0 x1)) x0) (op x2 x0)) x0) x0) = (op x0 (op x0 (op (op (d1 (op x0 x1)) x0) (op x2 x0))))).trans ((e38 x0 x1 x2) : (op x0 (op x0 (op (op (d1 (op x0 x1)) x0) (op x2 x0)))) = x1))
  have e240 : ∀ (x0 x2 x3 : M), (op (op (d1 (op x0 (d5 (d2 x3 x0) x0))) x0) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d5 (d2 h x0) x0)) (fun (h : M) => ⟨(op (op (d1 (op x0 h)) x0) (op x2 x0)), (e233 x0 h x2)⟩) (op (op (d1 (op x0 (d5 (d2 x3 x0) x0))) x0) (op x2 x0)) x3 (e233 x0 (d5 (d2 x3 x0) x0) x2)
  have e245 : ∀ (x0 x1 x2 : M), (op (op (d1 (d5 x0 x1)) x1) (op x2 x1)) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d1 (d5 h x1)) x1) (op x2 x1))) (e36 x1 x0).symm) : (op (op (d1 (d5 x0 x1)) x1) (op x2 x1)) = (op (op (d1 (d5 (op x1 (d2 x0 x1)) x1)) x1) (op x2 x1))).trans ((congrArg (fun (h : M) => (op (op (d1 h) x1) (op x2 x1))) (e135 x1 (d2 x0 x1)).symm) : (op (op (d1 (d5 (op x1 (d2 x0 x1)) x1)) x1) (op x2 x1)) = (op (op (d1 (op x1 (d5 (d2 x0 x1) x1))) x1) (op x2 x1)))).trans ((e240 x1 x2 x0) : (op (op (d1 (op x1 (d5 (d2 x0 x1) x1))) x1) (op x2 x1)) = x0))
  obtain ⟨d8, e328⟩ : ∃ d8 : M → M → M, ∀ (x0 x1 : M), (d8 x0 x1) = (op (d1 (d5 x0 x1)) x1) := ⟨fun x0 x1 => (op (d1 (d5 x0 x1)) x1), fun x0 x1 => rfl⟩
  have e330 : ∀ (x0 x1 x2 : M), (op (d8 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x1))) (e328 x0 x1)) : (op (d8 x0 x1) (op x2 x1)) = (op (op (d1 (d5 x0 x1)) x1) (op x2 x1))).trans ((e245 x0 x1 x2) : (op (op (d1 (d5 x0 x1)) x1) (op x2 x1)) = x0))
  have e360 : ∀ (x0 x1 x2 : M), (op (d8 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d8 x0 x1) h)) (e20 x2 x1).symm) : (op (d8 x0 x1) x2) = (op (d8 x0 x1) (op (d1 (i2 x2 x1)) x1))).trans ((e330 x0 x1 (d1 (i2 x2 x1))) : (op (d8 x0 x1) (op (d1 (i2 x2 x1)) x1)) = x0))
  have e409 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e36 (d8 x1 x0) x0).symm : x0 = (op (d8 x1 x0) (d2 x0 (d8 x1 x0)))).trans ((e360 x1 x0 (d2 x0 (d8 x1 x0))) : (op (d8 x1 x0) (d2 x0 (d8 x1 x0))) = x1))
  intro ua ub
  exact (e409 ua ua).symm.trans (e409 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op (op (op x0 x0) x0) x1) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
