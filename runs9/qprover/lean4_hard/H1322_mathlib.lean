import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 x0)) (op (op (op x1 x2) (op x1 (op x1 x3))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 x0)) (op (op (op x1 x2) (op x1 (op x1 x3))) x1)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x0 x3))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x0 x3))) x0)) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op c900 (op c900 c900)) (op (op (op c900 c900) (op c900 (op c900 c900))) c900))).trans ((congrArg (fun (h : M) => (op (op c900 h) (op (op (op c900 c900) (op c900 (op c900 c900))) c900))) s2_4) : (op (op c900 (op c900 c900)) (op (op (op c900 c900) (op c900 (op c900 c900))) c900)) = (op (op c900 (op c901 c901)) (op (op (op c900 c900) (op c900 (op c900 c900))) c900)))).trans ((s2_3 c900 c901 c900 c900) : (op (op c900 (op c901 c901)) (op (op (op c900 c900) (op c900 (op c900 c900))) c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x0 x3))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x0 x3))) x0)) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s4_9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op (op x0 x2) (op x0 (op x0 x3))) x0)) = (i1 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 h) (op (op (op x0 x2) (op x0 (op x0 x3))) x0))) (s4_6 x1).symm) : (op (op x0 x1) (op (op (op x0 x2) (op x0 (op x0 x3))) x0)) = (op (op x0 (op (i1 x1) (i1 x1))) (op (op (op x0 x2) (op x0 (op x0 x3))) x0))).trans ((s4_5 x0 (i1 x1) x2 x3) : (op (op x0 (op (i1 x1) (i1 x1))) (op (op (op x0 x2) (op x0 (op x0 x3))) x0)) = (i1 x1)))
    have s4_17 : (i1 c900) = (i1 c901) := ((((s4_9 c910 c900 c900 c900).symm : (i1 c900) = (op (op c910 c900) (op (op (op c910 c900) (op c910 (op c910 c900))) c910))).trans ((congrArg (fun (h : M) => (op h (op (op (op c910 c900) (op c910 (op c910 c900))) c910))) s4_8) : (op (op c910 c900) (op (op (op c910 c900) (op c910 (op c910 c900))) c910)) = (op (op c910 c901) (op (op (op c910 c900) (op c910 (op c910 c900))) c910)))).trans ((s4_9 c910 c901 c900 c900) : (op (op c910 c901) (op (op (op c910 c900) (op c910 (op c910 c900))) c910)) = (i1 c901)))
    have s4_21 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_17) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_17) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_21 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x0 x3))) x0)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 (op x1 x1)) (op (op (op x0 x2) (op x0 (op x0 x3))) x0)) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e9 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  have e14 : ∀ (x0 : M), (i2 x0 (i1 x0)) = (i1 x0) := fun x0 => (((congrArg (fun (h : M) => (i2 h (i1 x0))) (e7 x0).symm) : (i2 x0 (i1 x0)) = (i2 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((e10 (i1 x0) (i1 x0)) : (i2 (op (i1 x0) (i1 x0)) (i1 x0)) = (i1 x0)))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op x2 (op x0 (op x0 x3))) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op (op h (op x0 (op x0 x3))) x0))) (e9 x0 x2).symm) : (op (op x0 (op x1 x1)) (op (op x2 (op x0 (op x0 x3))) x0)) = (op (op x0 (op x1 x1)) (op (op (op x0 (i2 x2 x0)) (op x0 (op x0 x3))) x0))).trans ((e6 x0 x1 (i2 x2 x0) x3) : (op (op x0 (op x1 x1)) (op (op (op x0 (i2 x2 x0)) (op x0 (op x0 x3))) x0)) = x1))
  have e33 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op x2 (op x0 x3)) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op (op x2 (op x0 h)) x0))) (e9 x0 x3).symm) : (op (op x0 (op x1 x1)) (op (op x2 (op x0 x3)) x0)) = (op (op x0 (op x1 x1)) (op (op x2 (op x0 (op x0 (i2 x3 x0)))) x0))).trans ((e22 x0 x1 x2 (i2 x3 x0)) : (op (op x0 (op x1 x1)) (op (op x2 (op x0 (op x0 (i2 x3 x0)))) x0)) = x1))
  have e42 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x1)) (op (op x2 x3) x0)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op (op x2 h) x0))) (e9 x0 x3).symm) : (op (op x0 (op x1 x1)) (op (op x2 x3) x0)) = (op (op x0 (op x1 x1)) (op (op x2 (op x0 (i2 x3 x0))) x0))).trans ((e33 x0 x1 x2 (i2 x3 x0)) : (op (op x0 (op x1 x1)) (op (op x2 (op x0 (i2 x3 x0))) x0)) = x1))
  have e51 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (i1 x0) := fun x0 => (((e8 (op (op x0 x0) (op x0 x0))).symm : (op (op x0 x0) (op x0 x0)) = (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (i1 h)) (e42 (op x0 x0) x0 x0 x0)) : (i1 (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) (op x0 x0)))) = (i1 x0)))
  have e53 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op h x0))) (e7 x2).symm) : (op (op x0 (op x1 x1)) (op x2 x0)) = (op (op x0 (op x1 x1)) (op (op (i1 x2) (i1 x2)) x0))).trans ((e42 x0 x1 (i1 x2) (i1 x2)) : (op (op x0 (op x1 x1)) (op (op (i1 x2) (i1 x2)) x0)) = x1))
  have e59 : ∀ (x0 : M), (op x0 x0) = (i1 (i1 x0)) := fun x0 => (((e8 (op x0 x0)).symm : (op x0 x0) = (i1 (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e51 x0)) : (i1 (op (op x0 x0) (op x0 x0))) = (i1 (i1 x0))))
  have e66 : ∀ (x0 : M), (i1 (i1 (i1 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e59 x0).symm) : (i1 (i1 (i1 x0))) = (i1 (op x0 x0))).trans ((e8 x0) : (i1 (op x0 x0)) = x0))
  have e68 : ∀ (x0 x1 x2 : M), (op (op x0 (i1 (i1 x1))) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 x0))) (e59 x1).symm) : (op (op x0 (i1 (i1 x1))) (op x2 x0)) = (op (op x0 (op x1 x1)) (op x2 x0))).trans ((e53 x0 x1 x2) : (op (op x0 (op x1 x1)) (op x2 x0)) = x1))
  have e73 : ∀ (x0 x2 x3 : M), (i1 (op (op x0 (i1 x3)) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (i1 h)) (op x2 x0))) (fun (h : M) => ⟨(i1 h), (e68 x0 h x2)⟩) (i1 (op (op x0 (i1 x3)) (op x2 x0))) x3 (e68 x0 (op (op x0 (i1 x3)) (op x2 x0)) x2)
  have e74 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (i1 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e73 x0 x2 x1) : (i1 (op (op x0 (i1 x1)) (op x2 x0))) = x1)
  have e79 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x2 x0))) (e66 x1).symm) : (op (op x0 x1) (op x2 x0)) = (op (op x0 (i1 (i1 (i1 x1)))) (op x2 x0))).trans ((e68 x0 (i1 x1) x2) : (op (op x0 (i1 (i1 (i1 x1)))) (op x2 x0)) = (i1 x1)))
  have e106 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 (i1 x0)))) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 (op h (op x1 (i1 x0))))) (e66 x0).symm) : (i1 (op x0 (op x1 (i1 x0)))) = (i1 (op (i1 (i1 (i1 x0))) (op x1 (i1 x0))))).trans ((congrArg (fun (h : M) => (i1 (op h (op x1 (i1 x0))))) (e59 (i1 x0)).symm) : (i1 (op (i1 (i1 (i1 x0))) (op x1 (i1 x0)))) = (i1 (op (op (i1 x0) (i1 x0)) (op x1 (i1 x0)))))).trans ((e74 (i1 x0) x0 x1) : (i1 (op (op (i1 x0) (i1 x0)) (op x1 (i1 x0)))) = x0))
  obtain ⟨d1, e115⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 (i1 x0))) := ⟨fun x0 => (op x0 (op x0 (i1 x0))), fun x0 => rfl⟩
  have e117 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e115 x0)) : (i1 (d1 x0)) = (i1 (op x0 (op x0 (i1 x0))))).trans ((e106 x0 x0) : (i1 (op x0 (op x0 (i1 x0)))) = x0))
  have e119 : ∀ (x0 x1 : M), (op x0 (i1 x1)) = x1 := fun x0 x1 => (((((e10 x1 (op x0 (i1 x1))).symm : (op x0 (i1 x1)) = (i2 (op x1 (op x0 (i1 x1))) x1)).trans ((congrArg (fun (h : M) => (i2 (op x1 (op x0 (i1 x1))) h)) (e106 x1 x0).symm) : (i2 (op x1 (op x0 (i1 x1))) x1) = (i2 (op x1 (op x0 (i1 x1))) (i1 (op x1 (op x0 (i1 x1))))))).trans ((e14 (op x1 (op x0 (i1 x1)))) : (i2 (op x1 (op x0 (i1 x1))) (i1 (op x1 (op x0 (i1 x1))))) = (i1 (op x1 (op x0 (i1 x1)))))).trans ((e106 x1 x0) : (i1 (op x1 (op x0 (i1 x1)))) = x1))
  have e131 : ∀ (x0 : M), (i1 (i1 x0)) = (d1 x0) := fun x0 => (((congrArg (fun (h : M) => (i1 (i1 h))) (e117 x0).symm) : (i1 (i1 x0)) = (i1 (i1 (i1 (d1 x0))))).trans ((e66 (d1 x0)) : (i1 (i1 (i1 (d1 x0)))) = (d1 x0)))
  have e156 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e117 x1).symm) : (op x0 x1) = (op x0 (i1 (d1 x1)))).trans ((e119 x0 (d1 x1)) : (op x0 (i1 (d1 x1))) = (d1 x1)))
  have e161 : ∀ (x0 : M), (d1 (d1 x0)) = (i1 x0) := fun x0 => (((e131 (d1 x0)).symm : (d1 (d1 x0)) = (i1 (i1 (d1 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e117 x0)) : (i1 (i1 (d1 x0))) = (i1 x0)))
  have e164 : ∀ (x0 x1 : M), (i1 x0) = (i1 x1) := fun x0 x1 => ((((((e161 x0).symm : (i1 x0) = (d1 (d1 x0))).trans ((e156 (d1 x1) (d1 x0)).symm : (d1 (d1 x0)) = (op (d1 x1) (d1 x0)))).trans ((congrArg (fun (h : M) => (op (d1 x1) h)) (e156 x0 x0).symm) : (op (d1 x1) (d1 x0)) = (op (d1 x1) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e156 x0 x1).symm) : (op (d1 x1) (op x0 x0)) = (op (op x0 x1) (op x0 x0)))).trans ((e79 x0 x1 x0) : (op (op x0 x1) (op x0 x0)) = (i1 x1)))
  have e165 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((e164 (d1 x1) x0).symm : (i1 x0) = (i1 (d1 x1))).trans ((e117 x1) : (i1 (d1 x1)) = x1))
  intro ua ub
  exact (e165 ua ua).symm.trans (e165 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x0 x0)) (op (op (op x1 x2) (op x1 (op x1 x3))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
