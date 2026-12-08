import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x2 x0) (op x0 x2)) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x2 x0) (op x0 x2)) (op x2 x2))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x2) (op x2 x1)) (op x1 x1))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op (op (op x1 x2) (op x2 x1)) (op x1 x1))) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 c900) (op (op (op c900 c900) (op c900 c900)) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op (op h (op c900 c900)) (op c900 c900)))) s2_4) : (op (op c900 c900) (op (op (op c900 c900) (op c900 c900)) (op c900 c900))) = (op (op c900 c900) (op (op (op c901 c901) (op c900 c900)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op (op (op c901 c901) h) (op c900 c900)))) s2_4) : (op (op c900 c900) (op (op (op c901 c901) (op c900 c900)) (op c900 c900))) = (op (op c900 c900) (op (op (op c901 c901) (op c901 c901)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op (op (op c901 c901) (op c901 c901)) h))) s2_4) : (op (op c900 c900) (op (op (op c901 c901) (op c901 c901)) (op c900 c900))) = (op (op c900 c900) (op (op (op c901 c901) (op c901 c901)) (op c901 c901))))).trans ((s2_3 c900 c901 c901) : (op (op c900 c900) (op (op (op c901 c901) (op c901 c901)) (op c901 c901))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op (op c910 c900) (op c900 c910)) = (op (op c910 c901) (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x2) (op x2 x1)) (op x1 x1))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op (op (op x1 x2) (op x2 x1)) (op x1 x1))) = x2)
    have s4_8 : (op (op c910 c900) (op c900 c910)) = (op (op c910 c901) (op c901 c910)) := (hyp : (op (op c910 c900) (op c900 c910)) = (op (op c910 c901) (op c901 c910)))
    have s4_12 : c900 = c901 := ((((s4_5 c900 c910 c900).symm : c900 = (op (op c900 c900) (op (op (op c910 c900) (op c900 c910)) (op c910 c910)))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op h (op c910 c910)))) s4_8) : (op (op c900 c900) (op (op (op c910 c900) (op c900 c910)) (op c910 c910))) = (op (op c900 c900) (op (op (op c910 c901) (op c901 c910)) (op c910 c910))))).trans ((s4_5 c900 c910 c901) : (op (op c900 c900) (op (op (op c910 c901) (op c901 c910)) (op c910 c910))) = c901))
    exact (s4_12 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i2 x2 x1)) (op (i2 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op x0 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op x0 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x1 x0) (op x0 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x1 x0) (op x0 x1)) x1) x0 (e4 x1 (op (op x1 x0) (op x0 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x2) (op x2 x1)) (op x1 x1))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op (op (op x1 x2) (op x2 x1)) (op x1 x1))) = x2)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 x1) (op x1 x0)) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op (op x0 x1) (op x1 x0)) x0) = x1)
  have e12 : ∀ (x0 x2 : M), (op (op x0 (i2 x2 x0)) (op (i2 x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i2 h x0)) (fun (h : M) => ⟨(op (op x0 h) (op h x0)), (e10 x0 h)⟩) (op (op x0 (i2 x2 x0)) (op (i2 x2 x0) x0)) x2 (e10 x0 (i2 x2 x0))
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op x0 x1)) := ⟨fun x0 x1 => (op (op x1 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x0)) = (d1 x1 x0) := fun x0 x1 => ((e13 x1 x0).symm : (op (op x0 x1) (op x1 x0)) = (d1 x1 x0))
  have e16 : ∀ (x0 x1 : M), (d1 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((e13 (i2 x0 x1) x1) : (d1 (i2 x0 x1) x1) = (op (op x1 (i2 x0 x1)) (op (i2 x0 x1) x1))).trans ((e12 x1 x0) : (op (op x1 (i2 x0 x1)) (op (i2 x0 x1) x1)) = x0))
  have e28 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d1 x1 x2) (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x2 x2)))) (e14 x2 x1).symm) : (op (op x0 x0) (op (d1 x1 x2) (op x2 x2))) = (op (op x0 x0) (op (op (op x2 x1) (op x1 x2)) (op x2 x2)))).trans ((e6 x0 x2 x1) : (op (op x0 x0) (op (op (op x2 x1) (op x1 x2)) (op x2 x2))) = x1))
  have e29 : ∀ (x0 x2 x3 : M), (op (d1 (op (op x0 x0) x3) x2) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (d1 h x2) (op x2 x2)), (e28 x0 h x2)⟩) (op (d1 (op (op x0 x0) x3) x2) (op x2 x2)) x3 (e28 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d2, e30⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (d1 x0 x0) (op x0 x0)) := ⟨fun x0 => (op (d1 x0 x0) (op x0 x0)), fun x0 => rfl⟩
  have e32 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e30 x1)) : (op (op x0 x0) (d2 x1)) = (op (op x0 x0) (op (d1 x1 x1) (op x1 x1)))).trans ((e28 x0 x1 x1) : (op (op x0 x0) (op (d1 x1 x1) (op x1 x1))) = x1))
  have e33 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1)) = x1 := fun x0 x1 => (((e30 (op (op x0 x0) x1)) : (d2 (op (op x0 x0) x1)) = (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1)) (op (op (op x0 x0) x1) (op (op x0 x0) x1)))).trans ((e29 x0 (op (op x0 x0) x1) x1) : (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1)) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) = x1))
  have e48 : ∀ (x0 x1 : M), (op x0 (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1))) (e7 x0).symm) : (op x0 (d2 x1)) = (op (op (i1 x0) (i1 x0)) (d2 x1))).trans ((e32 (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (d2 x1)) = x1))
  obtain ⟨d3, e54⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e56 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e54 x0)) : (d2 (d3 x0)) = (d2 (op (op x0 x0) x0))).trans ((e33 x0 x0) : (d2 (op (op x0 x0) x0)) = x0))
  have e58 : ∀ (x0 x1 : M), (d2 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1))) (e7 x0).symm) : (d2 (op x0 x1)) = (d2 (op (op (i1 x0) (i1 x0)) x1))).trans ((e33 (i1 x0) x1) : (d2 (op (op (i1 x0) (i1 x0)) x1)) = x1))
  have e85 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e56 x1).symm) : (op x0 x1) = (op x0 (d2 (d3 x1)))).trans ((e48 x0 (d3 x1)) : (op x0 (d2 (d3 x1))) = (d3 x1)))
  have e93 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h)) (e14 x1 x0).symm) : (d2 (d1 x0 x1)) = (d2 (op (op x1 x0) (op x0 x1)))).trans ((e58 (op x1 x0) (op x0 x1)) : (d2 (op (op x1 x0) (op x0 x1))) = (op x0 x1)))
  have e107 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = (d3 x1) := fun x0 x1 => (((e93 x0 x1) : (d2 (d1 x0 x1)) = (op x0 x1)).trans ((e85 x0 x1) : (op x0 x1) = (d3 x1)))
  have e108 : ∀ (x0 x1 : M), (d2 x0) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h)) (e16 x0 x1).symm) : (d2 x0) = (d2 (d1 (i2 x0 x1) x1))).trans ((e107 (i2 x0 x1) x1) : (d2 (d1 (i2 x0 x1) x1)) = (d3 x1)))
  have e112 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => (((e108 (d3 x1) x0).symm : (d3 x0) = (d2 (d3 x1))).trans ((e56 x1) : (d2 (d3 x1)) = x1))
  intro ua ub
  exact (e112 ua ua).symm.trans (e112 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x2 x0) (op x0 x2)) (op x2 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
