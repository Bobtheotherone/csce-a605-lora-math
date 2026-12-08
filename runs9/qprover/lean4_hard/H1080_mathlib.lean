import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op x1 (op (op x0 x0) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op x1 (op (op x0 x0) x0))) x1) := e0
  have j4 : ∀ (c910 c900 c901 : M), (op c910 (op (op c900 c900) c900)) = (op c910 (op (op c901 c901) c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x2) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x2) x2))) x0) = x2)
    have s4_8 : (op c910 (op (op c900 c900) c900)) = (op c910 (op (op c901 c901) c901)) := (hyp : (op c910 (op (op c900 c900) c900)) = (op c910 (op (op c901 c901) c901)))
    have s4_12 : c900 = c901 := ((((s4_5 c910 c900 c900).symm : c900 = (op (op (op (op c910 c900) c910) (op c910 (op (op c900 c900) c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c900) c910) h) c910)) s4_8) : (op (op (op (op c910 c900) c910) (op c910 (op (op c900 c900) c900))) c910) = (op (op (op (op c910 c900) c910) (op c910 (op (op c901 c901) c901))) c910))).trans ((s4_5 c910 c900 c901) : (op (op (op (op c910 c900) c910) (op c910 (op (op c901 c901) c901))) c910) = c901))
    exact (s4_12 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (op (op (i2 x2 x1) (i2 x2 x1)) (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 (op (op x0 x0) x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 (op (op x0 x0) x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 (op (op x0 x0) x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 (op (op x0 x0) x0)) x1) x0 (e4 x1 (op x1 (op (op x0 x0) x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x2) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x2) x2))) x0) = x2)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op (op x1 x1) x1)) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 (op (op x1 x1) x1)) x0) = x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e12 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e18 : ∀ (x0 x1 : M), (i2 (op x0 (d1 x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) x0)) (e13 x1).symm) : (i2 (op x0 (d1 x1)) x0) = (i2 (op x0 (op (op x1 x1) x1)) x0)).trans ((e10 x0 x1) : (i2 (op x0 (op (op x1 x1) x1)) x0) = x1))
  have e19 : ∀ (x0 x2 : M), (op x0 (d1 (i2 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 h x0)) (fun (h : M) => ⟨(op x0 (d1 h)), (e18 x0 h)⟩) (op x0 (d1 (i2 x2 x0))) x2 (e18 x0 (i2 x2 x0))
  have e20 : ∀ (x0 x1 : M), (op x0 (d1 (i2 x1 x0))) = x1 := fun x0 x1 => ((e19 x0 x1) : (op x0 (d1 (i2 x1 x0))) = x1)
  have e43 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x0 (d1 x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) (op x0 h)) x0)) (e13 x2).symm) : (op (op (op (op x0 x1) x0) (op x0 (d1 x2))) x0) = (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x2) x2))) x0)).trans ((e6 x0 x1 x2) : (op (op (op (op x0 x1) x0) (op x0 (op (op x2 x2) x2))) x0) = x2))
  have e44 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (op x0 (d1 (op x3 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (op x0 (d1 h))), (e43 x0 x1 h)⟩) (op (op (op x0 x1) x0) (op x0 (d1 (op x3 x0)))) x3 (e43 x0 x1 (op x3 x0))
  obtain ⟨d3, e45⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x0) x1) (op x1 (d1 x0))) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) (op x1 (d1 x0))), fun x0 x1 => rfl⟩
  have e47 : ∀ (x0 x1 : M), (op (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e45 x0 x1)) : (op (d3 x0 x1) x1) = (op (op (op (op x1 x0) x1) (op x1 (d1 x0))) x1)).trans ((e43 x1 x0 x0) : (op (op (op (op x1 x0) x1) (op x1 (d1 x0))) x1) = x0))
  have e48 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = x0 := fun x0 x1 => (((e45 (op x0 x1) x1) : (d3 (op x0 x1) x1) = (op (op (op x1 (op x0 x1)) x1) (op x1 (d1 (op x0 x1))))).trans ((e44 x1 (op x0 x1) x0) : (op (op (op x1 (op x0 x1)) x1) (op x1 (d1 (op x0 x1)))) = x0))
  have e49 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x0 (d1 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e44 x0 x1 x2) : (op (op (op x0 x1) x0) (op x0 (d1 (op x2 x0)))) = x2)
  have e87 : ∀ (x0 x1 : M), (op (d1 x0) (op x0 (d1 (op x1 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 (d1 (op x1 x0))))) (e13 x0).symm) : (op (d1 x0) (op x0 (d1 (op x1 x0)))) = (op (op (op x0 x0) x0) (op x0 (d1 (op x1 x0))))).trans ((e49 x0 x0 x1) : (op (op (op x0 x0) x0) (op x0 (d1 (op x1 x0)))) = x1))
  have e207 : ∀ (x0 x1 : M), (d3 x0 (op x1 (d1 (op x0 x1)))) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x1 (d1 (op x0 x1))))) (e87 x1 x0).symm) : (d3 x0 (op x1 (d1 (op x0 x1)))) = (d3 (op (d1 x1) (op x1 (d1 (op x0 x1)))) (op x1 (d1 (op x0 x1))))).trans ((e48 (d1 x1) (op x1 (d1 (op x0 x1)))) : (d3 (op (d1 x1) (op x1 (d1 (op x0 x1)))) (op x1 (d1 (op x0 x1)))) = (d1 x1)))
  have e290 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 x0) := fun x0 x1 => ((((e48 (op (op x0 x1) x0) (op x0 (d1 x0))).symm : (op (op x0 x1) x0) = (d3 (op (op (op x0 x1) x0) (op x0 (d1 x0))) (op x0 (d1 x0)))).trans ((congrArg (fun (h : M) => (d3 (op (op (op x0 x1) x0) (op x0 (d1 x0))) (op x0 (d1 h)))) (e43 x0 x1 x0).symm) : (d3 (op (op (op x0 x1) x0) (op x0 (d1 x0))) (op x0 (d1 x0))) = (d3 (op (op (op x0 x1) x0) (op x0 (d1 x0))) (op x0 (d1 (op (op (op (op x0 x1) x0) (op x0 (d1 x0))) x0)))))).trans ((e207 (op (op (op x0 x1) x0) (op x0 (d1 x0))) x0) : (d3 (op (op (op x0 x1) x0) (op x0 (d1 x0))) (op x0 (d1 (op (op (op (op x0 x1) x0) (op x0 (d1 x0))) x0)))) = (d1 x0)))
  have e296 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e20 x1 x0).symm) : (op x0 x1) = (op (op x1 (d1 (i2 x0 x1))) x1)).trans ((e290 x1 (d1 (i2 x0 x1))) : (op (op x1 (d1 (i2 x0 x1))) x1) = (d1 x1)))
  have e307 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((e296 (d3 x1 x0) x0).symm : (d1 x0) = (op (d3 x1 x0) x0)).trans ((e47 x1 x0) : (op (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e307 ua ua).symm.trans (e307 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x2) x1) (op x1 (op (op x0 x0) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
