import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 x0)) (op (op (op x1 x2) (op x1 (op x2 x3))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 x0)) (op (op (op x1 x2) (op x1 (op x2 x3))) x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x2 x3))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x2 x3))) x0)) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op c900 (op c900 c900)) (op (op (op c900 c900) (op c900 (op c900 c900))) c900))).trans ((congrArg (fun (h : M) => (op (op c900 h) (op (op (op c900 c900) (op c900 (op c900 c900))) c900))) s2_4) : (op (op c900 (op c900 c900)) (op (op (op c900 c900) (op c900 (op c900 c900))) c900)) = (op (op c900 (op c901 c901)) (op (op (op c900 c900) (op c900 (op c900 c900))) c900)))).trans ((s2_3 c900 c901 c900 c900) : (op (op c900 (op c901 c901)) (op (op (op c900 c900) (op c900 (op c900 c900))) c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x2 x3))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x2 x3))) x0)) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op (op x0 x2) (op x0 (op x2 x3))) x0)) = (i1 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op (op x0 x2) (op x0 (op x2 x3))) x0))) (s4_6 x1).symm) : (op (op x0 x1) (op (op (op x0 x2) (op x0 (op x2 x3))) x0)) = (op (op x0 (op (i1 x1) (i1 x1))) (op (op (op x0 x2) (op x0 (op x2 x3))) x0))).trans ((s4_5 x0 (i1 x1) x2 x3) : (op (op x0 (op (i1 x1) (i1 x1))) (op (op (op x0 x2) (op x0 (op x2 x3))) x0)) = (i1 x1)))
    have s4_19 : (i1 c900) = (i1 c901) := ((((s4_9 c910 c900 c900 c900).symm : (i1 c900) = (op (op c910 c900) (op (op (op c910 c900) (op c910 (op c900 c900))) c910))).trans ((congrArg (fun (h : M) => (op h (op (op (op c910 c900) (op c910 (op c900 c900))) c910))) s4_8) : (op (op c910 c900) (op (op (op c910 c900) (op c910 (op c900 c900))) c910)) = (op (op c910 c901) (op (op (op c910 c900) (op c910 (op c900 c900))) c910)))).trans ((s4_9 c910 c901 c900 c900) : (op (op c910 c901) (op (op (op c910 c900) (op c910 (op c900 c900))) c910)) = (i1 c901)))
    have s4_25 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_19) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_19) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_25 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x2 x3))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x2 x3))) x0)) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e9 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e14 : ∀ (x0 : M), (i2 x0 (i1 x0)) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h (i1 x0))) (e7 x0).symm) : (i2 x0 (i1 x0)) = (i2 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e10 (i1 x0) (i1 x0)) : (i2 (op (i1 x0) (i1 x0)) (i1 x0)) = (i1 x0)))
  have e23 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 x3)) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 h)) x0))) (e9 x2 x3).symm) : (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 x3)) x0)) = (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x2 (i2 x3 x2)))) x0))).trans ((e6 x0 x1 x2 (i2 x3 x2)) : (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x2 (i2 x3 x2)))) x0)) = x1))
  have e35 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op x2 (op x0 x3)) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op (op h (op x0 x3)) x0))) (e9 x0 x2).symm) : (op (op x0 (op x1 x1)) (op (op x2 (op x0 x3)) x0)) = (op (op x0 (op x1 x1)) (op (op (op x0 (i2 x2 x0)) (op x0 x3)) x0))).trans ((e23 x0 x1 (i2 x2 x0) x3) : (op (op x0 (op x1 x1)) (op (op (op x0 (i2 x2 x0)) (op x0 x3)) x0)) = x1))
  have e46 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op x2 x3) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op (op x2 h) x0))) (e9 x0 x3).symm) : (op (op x0 (op x1 x1)) (op (op x2 x3) x0)) = (op (op x0 (op x1 x1)) (op (op x2 (op x0 (i2 x3 x0))) x0))).trans ((e35 x0 x1 x2 (i2 x3 x0)) : (op (op x0 (op x1 x1)) (op (op x2 (op x0 (i2 x3 x0))) x0)) = x1))
  have e55 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (i1 x0) := fun x0 => (((e8 (op (op x0 x0) (op x0 x0))).symm : (op (op x0 x0) (op x0 x0)) = (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (i1 h)) (e46 (op x0 x0) x0 x0 x0)) : (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))) = (i1 x0)))
  have e57 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op h x0))) (e7 x2).symm) : (op (op x0 (op x1 x1)) (op x2 x0)) = (op (op x0 (op x1 x1)) (op (op (i1 x2) (i1 x2)) x0))).trans ((e46 x0 x1 (i1 x2) (i1 x2)) : (op (op x0 (op x1 x1)) (op (op (i1 x2) (i1 x2)) x0)) = x1))
  have e63 : ∀ (x0 : M), (op x0 x0) = (i1 (i1 x0)) := fun x0 => (((e8 (op x0 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e55 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (i1 (i1 x0))))
  have e70 : ∀ (x0 : M), (i1 (i1 (i1 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e63 x0).symm) : (i1 (i1 (i1 x0))) = (i1 (op x0 x0))).trans ((e8 x0) : (i1 (op x0 x0)) = x0))
  have e72 : ∀ (x0 x1 x2 : M), (op (op x0 (i1 (i1 x1))) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 x0))) (e63 x1).symm) : (op (op x0 (i1 (i1 x1))) (op x2 x0)) = (op (op x0 (op x1 x1)) (op x2 x0))).trans ((e57 x0 x1 x2) : (op (op x0 (op x1 x1)) (op x2 x0)) = x1))
  have e77 : ∀ (x0 x2 x3 : M), (i1 (op (op x0 (i1 x3)) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (i1 h)) (op x2 x0))) (fun (h : M) => ⟨(i1 h), (e72 x0 h x2)⟩) (i1 (op (op x0 (i1 x3)) (op x2 x0))) x3 (e72 x0 (op (op x0 (i1 x3)) (op x2 x0)) x2)
  have e78 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (i1 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e77 x0 x2 x1) : (i1 (op (op x0 (i1 x1)) (op x2 x0))) = x1)
  have e83 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 x0))) (e70 x1).symm) : (op (op x0 x1) (op x2 x0)) = (op (op x0 (i1 (i1 (i1 x1)))) (op x2 x0))).trans ((e72 x0 (i1 x1) x2) : (op (op x0 (i1 (i1 (i1 x1)))) (op x2 x0)) = (i1 x1)))
  have e110 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 (i1 x0)))) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 (op h (op x1 (i1 x0))))) (e70 x0).symm) : (i1 (op x0 (op x1 (i1 x0)))) = (i1 (op (i1 (i1 (i1 x0))) (op x1 (i1 x0))))).trans ((congrArg (fun (h : M) => (i1 (op h (op x1 (i1 x0))))) (e63 (i1 x0)).symm) : (i1 (op (i1 (i1 (i1 x0))) (op x1 (i1 x0)))) = (i1 (op (op (i1 x0) (i1 x0)) (op x1 (i1 x0)))))).trans ((e78 (i1 x0) x0 x1) : (i1 (op (op (i1 x0) (i1 x0)) (op x1 (i1 x0)))) = x0))
  obtain ⟨d1, e119⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 (i1 x0))) := ⟨fun x0 => (op x0 (op x0 (i1 x0))), fun x0 => rfl⟩
  have e121 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e119 x0)) : (i1 (d1 x0)) = (i1 (op x0 (op x0 (i1 x0))))).trans ((e110 x0 x0) : (i1 (op x0 (op x0 (i1 x0)))) = x0))
  have e123 : ∀ (x0 x1 : M), (op x0 (i1 x1)) = x1 := fun x0 x1 => (((((e10 x1 (op x0 (i1 x1))).symm : (op x0 (i1 x1)) = (i2 (op x1 (op x0 (i1 x1))) x1)).trans ((congrArg (fun (h : M) => (i2 (op x1 (op x0 (i1 x1))) h)) (e110 x1 x0).symm) : (i2 (op x1 (op x0 (i1 x1))) x1) = (i2 (op x1 (op x0 (i1 x1))) (i1 (op x1 (op x0 (i1 x1))))))).trans ((e14 (op x1 (op x0 (i1 x1)))) : (i2 (op x1 (op x0 (i1 x1))) (i1 (op x1 (op x0 (i1 x1))))) = (i1 (op x1 (op x0 (i1 x1)))))).trans ((e110 x1 x0) : (i1 (op x1 (op x0 (i1 x1)))) = x1))
  have e135 : ∀ (x0 : M), (i1 (i1 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 (i1 h))) (e121 x0).symm) : (i1 (i1 x0)) = (i1 (i1 (i1 (d1 x0))))).trans ((e70 (d1 x0)) : (i1 (i1 (i1 (d1 x0)))) = (d1 x0)))
  have e160 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e121 x1).symm) : (op x0 x1) = (op x0 (i1 (d1 x1)))).trans ((e123 x0 (d1 x1)) : (op x0 (i1 (d1 x1))) = (d1 x1)))
  have e165 : ∀ (x0 : M), (d1 (d1 x0)) = (i1 x0) := fun x0 => (((e135 (d1 x0)).symm : (d1 (d1 x0)) = (i1 (i1 (d1 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e121 x0)) : (i1 (i1 (d1 x0))) = (i1 x0)))
  have e168 : ∀ (x0 x1 : M), (i1 x0) = (i1 x1) := fun x0 x1 => ((((((e165 x0).symm : (i1 x0) = (d1 (d1 x0))).trans ((e160 (d1 x1) (d1 x0)).symm : (d1 (d1 x0)) = (op (d1 x1) (d1 x0)))).trans ((congrArg (fun (h : M) => (op (d1 x1) h)) (e160 x0 x0).symm) : (op (d1 x1) (d1 x0)) = (op (d1 x1) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e160 x0 x1).symm) : (op (d1 x1) (op x0 x0)) = (op (op x0 x1) (op x0 x0)))).trans ((e83 x0 x1 x0) : (op (op x0 x1) (op x0 x0)) = (i1 x1)))
  have e169 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((e168 (d1 x1) x0).symm : (i1 x0) = (i1 (d1 x1))).trans ((e121 x1) : (i1 (d1 x1)) = x1))
  intro ua ub
  exact (e169 ua ua).symm.trans (e169 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 x0)) (op (op (op x1 x2) (op x1 (op x2 x3))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
