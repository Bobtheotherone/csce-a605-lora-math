import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x0 x1)) x1) (op x1 (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x0 x1)) x1) (op x1 (op x2 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x1 x0)) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 (op x1 x0)) x0) (op x0 (op x2 x0)))) = x1)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op (op c900 (op c900 c910)) c910) (op c910 (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op h c910) (op c910 (op c900 c910))))) s2_4) : (op c910 (op (op (op c900 (op c900 c910)) c910) (op c910 (op c900 c910)))) = (op c910 (op (op (op c901 (op c901 c910)) c910) (op c910 (op c900 c910)))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op (op c901 (op c901 c910)) c910) (op c910 (op c900 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 (op c900 c910)) c910) = (op (op c901 (op c901 c910)) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x1 x0)) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 (op x1 x0)) x0) (op x0 (op x2 x0)))) = x1)
    have s4_8 : (op (op c900 (op c900 c910)) c910) = (op (op c901 (op c901 c910)) c910) := (hyp : (op (op c900 (op c900 c910)) c910) = (op (op c901 (op c901 c910)) c910))
    have s4_15 : c900 = c901 := ((((s4_5 c910 c900 c900).symm : c900 = (op c910 (op (op (op c900 (op c900 c910)) c910) (op c910 (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c910 (op c900 c910))))) s4_8) : (op c910 (op (op (op c900 (op c900 c910)) c910) (op c910 (op c900 c910)))) = (op c910 (op (op (op c901 (op c901 c910)) c910) (op c910 (op c900 c910)))))).trans ((s4_5 c910 c901 c900) : (op c910 (op (op (op c901 (op c901 c910)) c910) (op c910 (op c900 c910)))) = c901))
    exact (s4_15 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) (op (i2 x2 x1) x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x0 x1)) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x0 x1)) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 (op x0 x1)) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 (op x0 x1)) x1) x1) x0 (e4 x1 (op (op x0 (op x0 x1)) x1))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x1 x0)) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 (op x1 x0)) x0) (op x0 (op x2 x0)))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e12 : ∀ (x0 x1 : M), (i2 (op (op x0 (op x0 x1)) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 (op x0 x1)) x1) x1) = x0)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  obtain ⟨d2, e29⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 x1)) x1) := ⟨fun x0 x1 => (op (op x0 (op x0 x1)) x1), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x1) = (d2 x0 x1) := fun x0 x1 => ((e29 x0 x1).symm : (op (op x0 (op x0 x1)) x1) = (d2 x0 x1))
  have e31 : ∀ (x0 x1 : M), (i2 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x1)) (e29 x0 x1)) : (i2 (d2 x0 x1) x1) = (i2 (op (op x0 (op x0 x1)) x1) x1)).trans ((e12 x0 x1) : (i2 (op (op x0 (op x0 x1)) x1) x1) = x0))
  have e37 : ∀ (x0 x1 : M), (i2 (op x0 x1) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op h x1) x1)) (e9 x0 x1).symm) : (i2 (op x0 x1) x1) = (i2 (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) x1) x1)).trans ((e12 (i1 x0 x1) x1) : (i2 (op (op (i1 x0 x1) (op (i1 x0 x1) x1)) x1) x1) = (i1 x0 x1)))
  have e61 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x1 x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op x2 x0))))) (e30 x1 x0).symm) : (op x0 (op (d2 x1 x0) (op x0 (op x2 x0)))) = (op x0 (op (op (op x1 (op x1 x0)) x0) (op x0 (op x2 x0))))).trans ((e8 x0 x1 x2) : (op x0 (op (op (op x1 (op x1 x0)) x0) (op x0 (op x2 x0)))) = x1))
  have e62 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 x3) x0) (op x0 (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x0) (op x0 (op x2 x0))), (e61 x0 h x2)⟩) (op (d2 (op x0 x3) x0) (op x0 (op x2 x0))) x3 (e61 x0 (op x0 x3) x2)
  obtain ⟨d3, e63⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d2 x0 x1) (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op (d2 x0 x1) (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e66 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e63 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (op (d2 (op x0 x1) x0) (op x0 (op (op x0 x1) x0)))).trans ((e62 x0 (op x0 x1) x1) : (op (d2 (op x0 x1) x0) (op x0 (op (op x0 x1) x0))) = x1))
  have e67 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x0) (op x0 (op x2 x0))) = x1 := fun x0 x1 x2 => ((e62 x0 x2 x1) : (op (d2 (op x0 x1) x0) (op x0 (op x2 x0))) = x1)
  have e90 : ∀ (x0 : M), (d3 (d1 x0) x0) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h x0)) (e17 x0).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (op x0 x0)) x0)).trans ((e66 x0 (op x0 x0)) : (d3 (op x0 (op x0 x0)) x0) = (op x0 x0)))
  have e118 : ∀ (x0 x1 : M), (op (d2 (op x0 x1) x0) (d1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 (op x0 x1) x0) h)) (e17 x0).symm) : (op (d2 (op x0 x1) x0) (d1 x0)) = (op (d2 (op x0 x1) x0) (op x0 (op x0 x0)))).trans ((e67 x0 x1 x0) : (op (d2 (op x0 x1) x0) (op x0 (op x0 x0))) = x1))
  have e219 : ∀ (x0 x1 : M), (d3 x0 (d2 (op x1 x0) x1)) = (d1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d2 (op x1 x0) x1))) (e118 x1 x0).symm) : (d3 x0 (d2 (op x1 x0) x1)) = (d3 (op (d2 (op x1 x0) x1) (d1 x1)) (d2 (op x1 x0) x1))).trans ((e66 (d2 (op x1 x0) x1) (d1 x1)) : (d3 (op (d2 (op x1 x0) x1) (d1 x1)) (d2 (op x1 x0) x1)) = (d1 x1)))
  have e272 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 x0) := fun x0 x1 => ((((e66 (d2 x0 x0) (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d3 (op (d2 x0 x0) (op x0 (op x1 x0))) (d2 x0 x0))).trans ((congrArg (fun (h : M) => (d3 (op (d2 x0 x0) (op x0 (op x1 x0))) (d2 h x0))) (e61 x0 x0 x1).symm) : (d3 (op (d2 x0 x0) (op x0 (op x1 x0))) (d2 x0 x0)) = (d3 (op (d2 x0 x0) (op x0 (op x1 x0))) (d2 (op x0 (op (d2 x0 x0) (op x0 (op x1 x0)))) x0)))).trans ((e219 (op (d2 x0 x0) (op x0 (op x1 x0))) x0) : (d3 (op (d2 x0 x0) (op x0 (op x1 x0))) (d2 (op x0 (op (d2 x0 x0) (op x0 (op x1 x0)))) x0)) = (d1 x0)))
  have e286 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e90 x0).symm : (op x0 x0) = (d3 (d1 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e272 x0 x1).symm) : (d3 (d1 x0) x0) = (d3 (op x0 (op x1 x0)) x0))).trans ((e66 x0 (op x1 x0)) : (d3 (op x0 (op x1 x0)) x0) = (op x1 x0)))
  have e294 : ∀ (x0 x1 : M), (op x0 x0) = (d2 x1 x0) := fun x0 x1 => (((e286 x0 (op x1 (op x1 x0))) : (op x0 x0) = (op (op x1 (op x1 x0)) x0)).trans ((e30 x1 x0) : (op (op x1 (op x1 x0)) x0) = (d2 x1 x0)))
  have e313 : ∀ (x0 x1 : M), (i1 x0 x0) = x1 := fun x0 x1 => ((((e37 x0 x0).symm : (i1 x0 x0) = (i2 (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e294 x0 x1)) : (i2 (op x0 x0) x0) = (i2 (d2 x1 x0) x0))).trans ((e31 x1 x0) : (i2 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e313 ua ua).symm.trans (e313 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x0 x1)) x1) (op x1 (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
