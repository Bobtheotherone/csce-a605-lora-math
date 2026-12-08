import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x0) (op x2 x3)) x1) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x0) (op x2 x3)) x1) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) (op x2 x3)) x0) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op (op x0 x1) (op x2 x3)) x0) (op x0 x1)) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op (op (op c910 c900) (op c900 c900)) c910) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op (op h (op c900 c900)) c910) (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op (op (op c910 c900) (op c900 c900)) c910) (op c910 c900)) c910) c910) = (op (op (op (op (op (op c910 c901) (op c900 c900)) c910) (op c910 c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op (op c910 c901) (op c900 c900)) c910) h) c910) c910)) s2_4) : (op (op (op (op (op (op c910 c901) (op c900 c900)) c910) (op c910 c900)) c910) c910) = (op (op (op (op (op (op c910 c901) (op c900 c900)) c910) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c901 c900 c900) : (op (op (op (op (op (op c910 c901) (op c900 c900)) c910) (op c910 c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c911 c912 c900 c901 : M), (op (op c900 c910) (op c911 c912)) = (op (op c901 c910) (op c911 c912)) → c900 = c901 := by
    intro c910 c911 c912 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) (op x2 x3)) x0) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op (op x0 x1) (op x2 x3)) x0) (op x0 x1)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
    have s4_10 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) x3) x0) x3) x3) = (i1 x0 x3) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op (op (op x0 (op x1 x2)) x3) h) x3) x3)) (s4_6 x3 x0).symm) : (op (op (op (op (op x0 (op x1 x2)) x3) x0) x3) x3) = (op (op (op (op (op x0 (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3)).trans ((congrArg (fun (h : M) => (op (op (op (op (op h (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3)) (s4_6 x3 x0).symm) : (op (op (op (op (op x0 (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3) = (op (op (op (op (op (op x3 (i1 x0 x3)) (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3))).trans ((s4_5 x3 (i1 x0 x3) x1 x2) : (op (op (op (op (op (op x3 (i1 x0 x3)) (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3) = (i1 x0 x3)))
    have s4_16 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x2) x2) = (i1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) x2) x0) x2) x2)) (s4_6 x0 x1).symm) : (op (op (op (op (op x0 x1) x2) x0) x2) x2) = (op (op (op (op (op x0 (op x0 (i1 x1 x0))) x2) x0) x2) x2)).trans ((s4_10 x0 x0 (i1 x1 x0) x2) : (op (op (op (op (op x0 (op x0 (i1 x1 x0))) x2) x0) x2) x2) = (i1 x0 x2)))
    have s4_22 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x1) x1) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) x2) x1) x1)) (s4_6 x2 x0).symm) : (op (op (op (op x0 x1) x2) x1) x1) = (op (op (op (op (op x2 (i1 x0 x2)) x1) x2) x1) x1)).trans ((s4_16 x2 (i1 x0 x2) x1) : (op (op (op (op (op x2 (i1 x0 x2)) x1) x2) x1) x1) = (i1 x2 x1)))
    have s4_31 : ∀ (x0 x1 : M), (op (op (i1 x0 x1) x1) x1) = (i1 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s4_22 x0 x1 x0).symm) : (op (op (i1 x0 x1) x1) x1) = (op (op (op (op (op (op x0 x1) x0) x1) x1) x1) x1)).trans ((s4_22 (op (op x0 x1) x0) x1 x1) : (op (op (op (op (op (op x0 x1) x0) x1) x1) x1) x1) = (i1 x1 x1)))
    have s4_35 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (i1 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (s4_7 x1 x0).symm) : (op (op x0 x1) x1) = (op (op (i1 (op x1 x0) x1) x1) x1)).trans ((s4_31 (op x1 x0) x1) : (op (op (i1 (op x1 x0) x1) x1) x1) = (i1 x1 x1)))
    have s4_42 : ∀ (x0 x1 : M), (i1 x0 x0) = (i1 x1 x0) := fun x0 x1 => (((s4_35 (op (op x0 x0) x1) x0).symm : (i1 x0 x0) = (op (op (op (op x0 x0) x1) x0) x0)).trans ((s4_22 x0 x0 x1) : (op (op (op (op x0 x0) x1) x0) x0) = (i1 x1 x0)))
    have s4_43 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((s4_6 x1 x0).symm : x0 = (op x1 (i1 x0 x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (s4_42 x1 x0).symm) : (op x1 (i1 x0 x1)) = (op x1 (i1 x1 x1)))).trans ((s4_6 x1 x1) : (op x1 (i1 x1 x1)) = x1))
    exact (((s4_43 c900 c900).symm : c900 = c900).trans ((s4_43 c900 c901) : c900 = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M → M, ∀ (x1 x2 x3 x4 : M), (op (op (i2 x4 x1 x2 x3) x1) (op x2 x3)) = x4 :=
    ⟨fun x4 x1 x2 x3 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x2 x3))) (fun a b h => j4 x1 x2 x3 a b h) x4), fun x1 x2 x3 x4 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x2 x3))) (fun a b h => j4 x1 x2 x3 a b h) x4)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op (op x0 x1) (op x2 x3)) x0) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op (op x0 x1) (op x2 x3)) x0) (op x0 x1)) x0) x0) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
  have e9 : ∀ (x0 x1 x2 x3 : M), (op (op (i2 x0 x1 x2 x3) x1) (op x2 x3)) = x0 := fun x0 x1 x2 x3 => ((e4 x1 x2 x3 x0) : (op (op (i2 x0 x1 x2 x3) x1) (op x2 x3)) = x0)
  have e13 : ∀ (x1 x2 x3 x4 : M), (op (i2 (op x4 (op x2 x3)) x1 x2 x3) x1) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x2 x3))) (fun (h : M) => ⟨(op (i2 h x1 x2 x3) x1), (e9 h x1 x2 x3)⟩) (op (i2 (op x4 (op x2 x3)) x1 x2 x3) x1) x4 (e9 (op x4 (op x2 x3)) x1 x2 x3)
  have e18 : ∀ (x0 x1 x2 x3 : M), (op (i2 (op x0 (op x1 x2)) x3 x1 x2) x3) = x0 := fun x0 x1 x2 x3 => ((e13 x3 x1 x2 x0) : (op (i2 (op x0 (op x1 x2)) x3 x1 x2) x3) = x0)
  have e41 : ∀ (x0 x1 x2 x3 : M), (i1 x0 (i2 (op x0 (op x1 x2)) x3 x1 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h (i2 (op x0 (op x1 x2)) x3 x1 x2))) (e18 x0 x1 x2 x3).symm) : (i1 x0 (i2 (op x0 (op x1 x2)) x3 x1 x2)) = (i1 (op (i2 (op x0 (op x1 x2)) x3 x1 x2) x3) (i2 (op x0 (op x1 x2)) x3 x1 x2))).trans ((e8 (i2 (op x0 (op x1 x2)) x3 x1 x2) x3) : (i1 (op (i2 (op x0 (op x1 x2)) x3 x1 x2) x3) (i2 (op x0 (op x1 x2)) x3 x1 x2)) = x3))
  obtain ⟨d3, e154⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (i2 (op x1 (op x0 x0)) x0 x0 x0) := ⟨fun x0 x1 => (i2 (op x1 (op x0 x0)) x0 x0 x0), fun x0 x1 => rfl⟩
  have e156 : ∀ (x0 x1 : M), (i1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e154 x1 x0)) : (i1 x0 (d3 x1 x0)) = (i1 x0 (i2 (op x0 (op x1 x1)) x1 x1 x1))).trans ((e41 x0 x1 x1 x1) : (i1 x0 (i2 (op x0 (op x1 x1)) x1 x1 x1)) = x1))
  have e165 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e156 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (i1 x1 (d3 x0 x1)))).trans ((e7 (d3 x0 x1) x1) : (op (d3 x0 x1) (i1 x1 (d3 x0 x1))) = x1))
  have e3930 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) x3) x0) x3) x3) = (i1 x0 x3) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (op (op (op x0 (op x1 x2)) x3) h) x3) x3)) (e7 x3 x0).symm) : (op (op (op (op (op x0 (op x1 x2)) x3) x0) x3) x3) = (op (op (op (op (op x0 (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3)).trans ((congrArg (fun (h : M) => (op (op (op (op (op h (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3)) (e7 x3 x0).symm) : (op (op (op (op (op x0 (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3) = (op (op (op (op (op (op x3 (i1 x0 x3)) (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3))).trans ((e6 x3 (i1 x0 x3) x1 x2) : (op (op (op (op (op (op x3 (i1 x0 x3)) (op x1 x2)) x3) (op x3 (i1 x0 x3))) x3) x3) = (i1 x0 x3)))
  have e13144 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) x2) x2) = (i1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) x2) x0) x2) x2)) (e7 x0 x1).symm) : (op (op (op (op (op x0 x1) x2) x0) x2) x2) = (op (op (op (op (op x0 (op x0 (i1 x1 x0))) x2) x0) x2) x2)).trans ((e3930 x0 x0 (i1 x1 x0) x2) : (op (op (op (op (op x0 (op x0 (i1 x1 x0))) x2) x0) x2) x2) = (i1 x0 x2)))
  have e13267 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x1) x1) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x1) x2) x1) x1)) (e7 x2 x0).symm) : (op (op (op (op x0 x1) x2) x1) x1) = (op (op (op (op (op x2 (i1 x0 x2)) x1) x2) x1) x1)).trans ((e13144 x2 (i1 x0 x2) x1) : (op (op (op (op (op x2 (i1 x0 x2)) x1) x2) x1) x1) = (i1 x2 x1)))
  have e13412 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x2) x2)) (e165 x2 x0).symm) : (op (op (op x0 x1) x2) x2) = (op (op (op (op (d3 x2 x0) x2) x1) x2) x2)).trans ((e13267 (d3 x2 x0) x2 x1) : (op (op (op (op (d3 x2 x0) x2) x1) x2) x2) = (i1 x1 x2)))
  have e14029 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => (((e13412 (d3 x0 x2) x0 x1).symm : (i1 x0 x1) = (op (op (op (d3 x0 x2) x0) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e165 x0 x2)) : (op (op (op (d3 x0 x2) x0) x1) x1) = (op (op x2 x1) x1)))
  have e14155 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e14029 x2 x0 x1).symm) : (op x0 (op (op x1 x0) x0)) = (op x0 (i1 x2 x0))).trans ((e7 x0 x2) : (op x0 (i1 x2 x0)) = x2))
  intro ua ub
  exact (e14155 ua ua ua).symm.trans (e14155 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op (op x1 x0) (op x2 x3)) x1) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
