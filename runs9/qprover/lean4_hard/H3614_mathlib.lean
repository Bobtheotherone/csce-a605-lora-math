import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) x0) x1) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) x2) x0) x0) x0) = x2)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) x2) x0) x0) x0)) (s2_3 x0 x0 x1).symm) : (op (op (op (op (op x0 x1) x2) x0) x0) x0) = (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) x1) x0) x0) x0)) x2) x0) x0) x0)).trans ((s2_3 x0 (op (op (op (op x0 (op x0 x0)) x1) x0) x0) x2) : (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) x1) x0) x0) x0)) x2) x0) x0) x0) = x2))
    have s2_8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op h x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2))) (s2_6 x2 x3 x0).symm) : (op (op (op (op x0 x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) = (op (op (op (op (op (op (op (op (op x2 x3) x0) x2) x2) x2) x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2))).trans ((s2_6 (op (op (op (op x2 x3) x0) x2) x2) x2 x1) : (op (op (op (op (op (op (op (op (op x2 x3) x0) x2) x2) x2) x1) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) (op (op (op (op x2 x3) x0) x2) x2)) = x1))
    have s2_10 : c900 = c901 := ((((s2_8 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 c900) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900))).trans ((congrArg (fun (h : M) => (op (op (op h (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900))) s2_4) : (op (op (op (op c910 c900) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) = (op (op (op (op c910 c901) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)))).trans ((s2_8 c910 c901 c900 c900) : (op (op (op (op c910 c901) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) (op (op (op (op c900 c900) c910) c900) c900)) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) x2) x0) x0) x0) = x2)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_15 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) x2) x0) x0) x0)) (s4_5 x0 x0 x1).symm) : (op (op (op (op (op x0 x1) x2) x0) x0) x0) = (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) x1) x0) x0) x0)) x2) x0) x0) x0)).trans ((s4_5 x0 (op (op (op (op x0 (op x0 x0)) x1) x0) x0) x2) : (op (op (op (op (op x0 (op (op (op (op (op x0 (op x0 x0)) x1) x0) x0) x0)) x2) x0) x0) x0) = x2))
    have s4_17 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x2) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) x2) x2) x2)) (s4_6 x2 x0).symm) : (op (op (op (op x0 x1) x2) x2) x2) = (op (op (op (op (op x2 (i1 x0 x2)) x1) x2) x2) x2)).trans ((s4_15 x2 (i1 x0 x2) x1) : (op (op (op (op (op x2 (i1 x0 x2)) x1) x2) x2) x2) = x1))
    have s4_27 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) x1)) (s4_17 x0 x0 x2).symm) : (op (op (op x0 x1) x1) x1) = (op (op (op (op (op (op (op x0 x0) x2) x2) x2) x1) x1) x1)).trans ((s4_17 (op (op (op x0 x0) x2) x2) x2 x1) : (op (op (op (op (op (op (op x0 x0) x2) x2) x2) x1) x1) x1) = x2))
    exact (((s4_27 c900 c900 c900).symm : c900 = (op (op (op c900 c900) c900) c900)).trans ((s4_27 c900 c900 c901) : (op (op (op c900 c900) c900) c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x0)) x1) x0 (e4 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 (op x1 x0)) x2) x0) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 (op x1 x0)) x2) x0) x0) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 (i2 x0 x1))) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x0)) x1) = x0)
  have e19 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 (op x1 x0)) (op x3 x0)) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op x1 x0)) h) x0) x0), (e6 x0 x1 h)⟩) (op (op (op (op x0 (op x1 x0)) (op x3 x0)) x0) x0) x3 (e6 x0 x1 (op x3 x0))
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op x0 x1)) x0) x1) x1) := ⟨fun x0 x1 => (op (op (op (op x1 (op x0 x1)) x0) x1) x1), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e20 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 (op x0 x1)) x0) x1) x1) x1)).trans ((e6 x1 x0 x0) : (op (op (op (op (op x1 (op x0 x1)) x0) x1) x1) x1) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) (op x2 x0)) x0) x0) = x2 := fun x0 x1 x2 => ((e19 x0 x1 x2) : (op (op (op (op x0 (op x1 x0)) (op x2 x0)) x0) x0) = x2)
  have e47 : ∀ (x0 x1 : M), (i2 (op x0 x1) (d1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op x0 h) (d1 x1 x0))) (e22 x1 x0).symm) : (i2 (op x0 x1) (d1 x1 x0)) = (i2 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0))).trans ((e10 x0 (d1 x1 x0)) : (i2 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0)) = x0))
  obtain ⟨d4, e78⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x0 x1) x1) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) x1), fun x0 x1 => rfl⟩
  have e79 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x1) = (d4 x0 x1) := fun x0 x1 => ((e78 x0 x1).symm : (op (op (op x0 x1) x1) x1) = (d4 x0 x1))
  have e160 : ∀ (x0 x1 : M), (i2 x0 (d1 (i1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d1 (i1 x0 x1) x1))) (e7 x1 x0).symm) : (i2 x0 (d1 (i1 x0 x1) x1)) = (i2 (op x1 (i1 x0 x1)) (d1 (i1 x0 x1) x1))).trans ((e47 x1 (i1 x0 x1)) : (i2 (op x1 (i1 x0 x1)) (d1 (i1 x0 x1) x1)) = x1))
  have e228 : ∀ (x0 x1 x3 : M), (op (op (op (op (op x0 (op x1 x0)) x3) x0) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 (op x1 x0)) h) x0) x0)) (fun (h : M) => ⟨(op h x0), (e24 x0 x1 h)⟩) (op (op (op (op (op x0 (op x1 x0)) x3) x0) x0) x0) x3 (e24 x0 x1 (op (op (op (op x0 (op x1 x0)) x3) x0) x0))
  have e229 : ∀ (x0 x1 x2 : M), (d4 (op (op x0 (op x1 x0)) x2) x0) = x2 := fun x0 x1 x2 => (((e79 (op (op x0 (op x1 x0)) x2) x0).symm : (d4 (op (op x0 (op x1 x0)) x2) x0) = (op (op (op (op (op x0 (op x1 x0)) x2) x0) x0) x0)).trans ((e228 x0 x1 x2) : (op (op (op (op (op x0 (op x1 x0)) x2) x0) x0) x0) = x2))
  have e264 : ∀ (x0 x1 x2 : M), (d4 (op x0 x1) (i2 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 (op h x1) (i2 x0 x2))) (e9 x0 x2).symm) : (d4 (op x0 x1) (i2 x0 x2)) = (d4 (op (op (i2 x0 x2) (op x2 (i2 x0 x2))) x1) (i2 x0 x2))).trans ((e229 (i2 x0 x2) x2 x1) : (d4 (op (op (i2 x0 x2) (op x2 (i2 x0 x2))) x1) (i2 x0 x2)) = x1))
  have e317 : ∀ (x0 x1 x2 : M), (d4 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 (op x0 x1) h)) (e160 x0 x2).symm) : (d4 (op x0 x1) x2) = (d4 (op x0 x1) (i2 x0 (d1 (i1 x0 x2) x2)))).trans ((e264 x0 x1 (d1 (i1 x0 x2) x2)) : (d4 (op x0 x1) (i2 x0 (d1 (i1 x0 x2) x2))) = x1))
  have e329 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h x1)) (e22 x0 x2).symm) : (d4 x0 x1) = (d4 (op (d1 x0 x2) x2) x1)).trans ((e317 (d1 x0 x2) x2 x1) : (d4 (op (d1 x0 x2) x2) x1) = x2))
  intro ua ub
  exact (e329 ua ua ua).symm.trans (e329 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) x0) x1) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
