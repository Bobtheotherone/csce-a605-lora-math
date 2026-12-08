import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op (op x1 x1) x0) x0) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op (op x1 x1) x0) x0) (op x2 x2))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c910 c910) c900) c900) = (op (op (op c910 c910) c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x0) x1) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x0 x0) x1) x1) (op x2 x2))) = x1)
    have s2_4 : (op (op (op c910 c910) c900) c900) = (op (op (op c910 c910) c901) c901) := (hyp : (op (op (op c910 c910) c900) c900) = (op (op (op c910 c910) c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op (op (op c910 c910) c900) c900) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c900 c900)))) s2_4) : (op c910 (op (op (op (op c910 c910) c900) c900) (op c900 c900))) = (op c910 (op (op (op (op c910 c910) c901) c901) (op c900 c900))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op (op (op c910 c910) c901) c901) (op c900 c900))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op x1 x1) (i1 x2 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x1) x0) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x1) x0) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x0) x1) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x0 x0) x1) x1) (op x2 x2))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (op (op x0 x0) (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op (op x0 x0) (i1 x1 x0)) (i1 x1 x0)) = x1)
    have s4_8 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x2))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x2)))) (s4_6 x0 x1).symm) : (op x0 (op x1 (op x2 x2))) = (op x0 (op (op (op (op x0 x0) (i1 x1 x0)) (i1 x1 x0)) (op x2 x2)))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op x0 (op (op (op (op x0 x0) (i1 x1 x0)) (i1 x1 x0)) (op x2 x2))) = (i1 x1 x0)))
    have s4_14 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s4_10 x0 c900 c900).symm : (i1 c900 x0) = (op x0 (op c900 (op c900 c900)))).trans ((congrArg (fun (h : M) => (op x0 h)) s4_8) : (op x0 (op c900 (op c900 c900))) = (op x0 (op c901 (op c901 c901))))).trans ((s4_10 x0 c901 c901) : (op x0 (op c901 (op c901 c901))) = (i1 c901 x0)))
    have s4_18 : c900 = c901 := (((((s4_6 c900 c900).symm : c900 = (op (op (op c900 c900) (i1 c900 c900)) (i1 c900 c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) h) (i1 c900 c900))) (s4_14 c900)) : (op (op (op c900 c900) (i1 c900 c900)) (i1 c900 c900)) = (op (op (op c900 c900) (i1 c901 c900)) (i1 c900 c900)))).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) (i1 c901 c900)) h)) (s4_14 c900)) : (op (op (op c900 c900) (i1 c901 c900)) (i1 c900 c900)) = (op (op (op c900 c900) (i1 c901 c900)) (i1 c901 c900)))).trans ((s4_6 c900 c901) : (op (op (op c900 c900) (i1 c901 c900)) (i1 c901 c900)) = c901))
    exact (s4_18 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M, ∀ (x1 : M), (op (i2 x1) (op (i2 x1) (i2 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j4 a b h) x1)⟩
  have e5 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => j4 (i2 (op x0 (op x0 x0))) x0 (e4 (op x0 (op x0 x0)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op x0 x0) x1) x1) (op x2 x2))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op (op x0 x0) x1) x1) (op x2 x2))) = x1)
  have e12 : ∀ (x0 : M), (i2 (op x0 (op x0 x0))) = x0 := fun x0 => ((e5 x0) : (i2 (op x0 (op x0 x0))) = x0)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e18 : ∀ (x0 : M), (i2 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i2 h)) (e16 x0)) : (i2 (d1 x0)) = (i2 (op x0 (op x0 x0)))).trans ((e12 x0) : (i2 (op x0 (op x0 x0))) = x0))
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x1) x0) x0) := ⟨fun x0 x1 => (op (op (op x1 x1) x0) x0), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x1) = (d2 x1 x0) := fun x0 x1 => ((e27 x1 x0).symm : (op (op (op x0 x0) x1) x1) = (d2 x1 x0))
  have e37 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x1 x0) (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x2)))) (e28 x0 x1).symm) : (op x0 (op (d2 x1 x0) (op x2 x2))) = (op x0 (op (op (op (op x0 x0) x1) x1) (op x2 x2)))).trans ((e8 x0 x1 x2) : (op x0 (op (op (op (op x0 x0) x1) x1) (op x2 x2))) = x1))
  have e38 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 x3) x0) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x0) (op x2 x2)), (e37 x0 h x2)⟩) (op (d2 (op x0 x3) x0) (op x2 x2)) x3 (e37 x0 (op x0 x3) x2)
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (d2 x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e42 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e39 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (op (d2 (op x0 x1) x0) (op (op x0 x1) (op x0 x1)))).trans ((e38 x0 (op x0 x1) x1) : (op (d2 (op x0 x1) x0) (op (op x0 x1) (op x0 x1))) = x1))
  have e43 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x0) (op x2 x2)) = x1 := fun x0 x1 x2 => ((e38 x0 x2 x1) : (op (d2 (op x0 x1) x0) (op x2 x2)) = x1)
  have e44 : ∀ (x0 x2 x3 : M), (d2 (op x0 (op x3 (op x2 x2))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x2 x2)))) (fun (h : M) => ⟨(d2 h x0), (e37 x0 h x2)⟩) (d2 (op x0 (op x3 (op x2 x2))) x0) x3 (e37 x0 (op x0 (op x3 (op x2 x2))) x2)
  have e45 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 (op x2 x2))) x0) = x1 := fun x0 x1 x2 => ((e44 x0 x2 x1) : (d2 (op x0 (op x1 (op x2 x2))) x0) = x1)
  have e52 : ∀ (x0 : M), (d3 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e17 x0).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (op x0 x0)) x0)).trans ((e42 x0 (op x0 x0)) : (d3 (op x0 (op x0 x0)) x0) = (op x0 x0)))
  have e60 : ∀ (x0 x1 : M), (d1 (d2 (op x0 x1) x0)) = x1 := fun x0 x1 => (((e17 (d2 (op x0 x1) x0)).symm : (d1 (d2 (op x0 x1) x0)) = (op (d2 (op x0 x1) x0) (op (d2 (op x0 x1) x0) (d2 (op x0 x1) x0)))).trans ((e43 x0 x1 (d2 (op x0 x1) x0)) : (op (d2 (op x0 x1) x0) (op (d2 (op x0 x1) x0) (d2 (op x0 x1) x0))) = x1))
  have e90 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (i2 x1) := fun x0 x1 => (((e18 (d2 (op x0 x1) x0)).symm : (d2 (op x0 x1) x0) = (i2 (d1 (d2 (op x0 x1) x0)))).trans ((congrArg (fun (h : M) => (i2 h)) (e60 x0 x1)) : (i2 (d1 (d2 (op x0 x1) x0))) = (i2 x1)))
  have e97 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x0) := fun x0 x1 => (((e60 x0 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d1 (d2 (op x0 (op x0 (op x1 x1))) x0))).trans ((congrArg (fun (h : M) => (d1 h)) (e45 x0 x0 x1)) : (d1 (d2 (op x0 (op x0 (op x1 x1))) x0)) = (d1 x0)))
  have e126 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e52 x0).symm : (op x0 x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e97 x0 x1).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (op x1 x1)) x0))).trans ((e42 x0 (op x1 x1)) : (d3 (op x0 (op x1 x1)) x0) = (op x1 x1)))
  have e130 : ∀ (x0 x1 : M), (i2 x0) = (d1 (op x1 x1)) := fun x0 x1 => (((((e90 x0 x0).symm : (i2 x0) = (d2 (op x0 x0) x0)).trans ((e28 x0 (op x0 x0)).symm : (d2 (op x0 x0) x0) = (op (op (op x0 x0) (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e126 (op x0 x0) x1)) : (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) = (op (op x1 x1) (op x0 x0)))).trans ((e97 (op x1 x1) x0) : (op (op x1 x1) (op x0 x0)) = (d1 (op x1 x1))))
  have e136 : ∀ (x0 x1 : M), (d1 (op x0 x0)) = x1 := fun x0 x1 => (((e130 (d1 x1) x0).symm : (d1 (op x0 x0)) = (i2 (d1 x1))).trans ((e18 x1) : (i2 (d1 x1)) = x1))
  intro ua ub
  exact (e136 ua ua).symm.trans (e136 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op (op x1 x1) x0) x0) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
