import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x0 x2) x1) (op x0 x0)) (op x3 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x0 x2) x1) (op x0 x0)) (op x3 x1)))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 x2) x0) (op x1 x1)) (op x3 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op (op (op x1 x2) x0) (op x1 x1)) (op x3 x0)))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c900 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c900 c900)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op h c900) (op c900 c900)) (op c900 c900))))) s2_4) : (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c900 c900)) (op c900 c900)))) = (op c900 (op c900 (op (op (op (op c901 c901) c900) (op c900 c900)) (op c900 c900)))))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op (op c901 c901) c900) h) (op c900 c900))))) s2_4) : (op c900 (op c900 (op (op (op (op c901 c901) c900) (op c900 c900)) (op c900 c900)))) = (op c900 (op c900 (op (op (op (op c901 c901) c900) (op c901 c901)) (op c900 c900)))))).trans ((s2_3 c900 c901 c901 c900) : (op c900 (op c900 (op (op (op (op c901 c901) c900) (op c901 c901)) (op c900 c900)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 x2) x0) (op x1 x1)) (op x3 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op (op (op x1 x2) x0) (op x1 x1)) (op x3 x0)))) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e15 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op (op (op x0 x4) x2) x0) (op (op x0 x4) (op x0 x4))) (op x3 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op (op h x2) x0) (op h h)) (op x3 x0))), (e6 x0 h x2 x3)⟩) (op x0 (op (op (op (op (op x0 x4) x2) x0) (op (op x0 x4) (op x0 x4))) (op x3 x0))) x4 (e6 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 x1))), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op (op x1 x1) x0) (op x1 x1)) (op x1 x0))))).trans ((e6 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op (op x1 x1) x0) (op x1 x1)) (op x1 x0)))) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x0)))).trans ((e15 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x0))) = x1))
  have e21 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op x0 (op x0 x4)) x2) x0) (op (op x0 (op x0 x4)) (op x0 (op x0 x4)))) (op x3 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (op (op (op h x2) x0) (op h h)) (op x3 x0)), (e6 x0 h x2 x3)⟩) (op (op (op (op (op x0 (op x0 x4)) x2) x0) (op (op x0 (op x0 x4)) (op x0 (op x0 x4)))) (op x3 x0)) x4 (e6 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d2, e22⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 x1)) := ⟨fun x0 x1 => (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 x1)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 x1)) = (d2 x0 x1) := fun x0 x1 => ((e22 x0 x1).symm : (op (op (op (op x0 x0) x1) (op x0 x0)) (op x0 x1)) = (d2 x0 x1))
  have e25 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e22 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) x0))).trans ((e21 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (op (op (op (op x0 (op x0 x1)) (op x0 (op x0 x1))) x0) (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) (op (op x0 (op x0 x1)) x0)) = x1))
  have e29 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) x1) (op x2 x0)))) = (i1 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op x1 x0) h) (op x2 x0))))) (e7 x1).symm) : (op x0 (op x0 (op (op (op x1 x0) x1) (op x2 x0)))) = (op x0 (op x0 (op (op (op x1 x0) (op (i1 x1) (i1 x1))) (op x2 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op h x0) (op (i1 x1) (i1 x1))) (op x2 x0))))) (e7 x1).symm) : (op x0 (op x0 (op (op (op x1 x0) (op (i1 x1) (i1 x1))) (op x2 x0)))) = (op x0 (op x0 (op (op (op (op (i1 x1) (i1 x1)) x0) (op (i1 x1) (i1 x1))) (op x2 x0)))))).trans ((e6 x0 (i1 x1) (i1 x1) x2) : (op x0 (op x0 (op (op (op (op (i1 x1) (i1 x1)) x0) (op (i1 x1) (i1 x1))) (op x2 x0)))) = (i1 x1)))
  have e55 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e18 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e25 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e68 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) (op (i1 x0) x1)) = (d2 (i1 x0) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op (i1 x0) x1))) (e7 x0).symm) : (op (op (op x0 x1) x0) (op (i1 x0) x1)) = (op (op (op x0 x1) (op (i1 x0) (i1 x0))) (op (i1 x0) x1))).trans ((congrArg (fun (h : M) => (op (op (op h x1) (op (i1 x0) (i1 x0))) (op (i1 x0) x1))) (e7 x0).symm) : (op (op (op x0 x1) (op (i1 x0) (i1 x0))) (op (i1 x0) x1)) = (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))) (op (i1 x0) x1)))).trans ((e23 (i1 x0) x1) : (op (op (op (op (i1 x0) (i1 x0)) x1) (op (i1 x0) (i1 x0))) (op (i1 x0) x1)) = (d2 (i1 x0) x1)))
  have e93 : ∀ (x0 x1 : M), (d1 (d2 (i1 x0) x1) (op (op x0 x1) x0)) = (op (i1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (op x0 x1) x0))) (e68 x0 x1).symm) : (d1 (d2 (i1 x0) x1) (op (op x0 x1) x0)) = (d1 (op (op (op x0 x1) x0) (op (i1 x0) x1)) (op (op x0 x1) x0))).trans ((e19 (op (op x0 x1) x0) (op (i1 x0) x1)) : (d1 (op (op (op x0 x1) x0) (op (i1 x0) x1)) (op (op x0 x1) x0)) = (op (i1 x0) x1)))
  have e115 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x2 x1)) = (d2 (i1 x0) x1) := fun x0 x1 x2 => ((((e19 x1 (op (op (op x0 x1) x0) (op x2 x1))).symm : (op (op (op x0 x1) x0) (op x2 x1)) = (d1 (op x1 (op (op (op x0 x1) x0) (op x2 x1))) x1)).trans ((e55 x1 (op x1 (op (op (op x0 x1) x0) (op x2 x1)))).symm : (d1 (op x1 (op (op (op x0 x1) x0) (op x2 x1))) x1) = (d2 (op x1 (op x1 (op (op (op x0 x1) x0) (op x2 x1)))) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e29 x1 x0 x2)) : (d2 (op x1 (op x1 (op (op (op x0 x1) x0) (op x2 x1)))) x1) = (d2 (i1 x0) x1)))
  have e137 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op (i1 x2) x1) := fun x0 x1 x2 => ((((e19 (op (op x2 x1) x2) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op (op x2 x1) x2) (op x0 x1)) (op (op x2 x1) x2))).trans ((congrArg (fun (h : M) => (d1 h (op (op x2 x1) x2))) (e115 x2 x1 x0)) : (d1 (op (op (op x2 x1) x2) (op x0 x1)) (op (op x2 x1) x2)) = (d1 (d2 (i1 x2) x1) (op (op x2 x1) x2)))).trans ((e93 x2 x1) : (d1 (d2 (i1 x2) x1) (op (op x2 x1) x2)) = (op (i1 x2) x1)))
  have e156 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (i1 x1) (op x2 x0)))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e137 (op (op (op x3 x0) x0) (op x3 x3)) (op x2 x0) x1).symm) : (op x0 (op x0 (op (i1 x1) (op x2 x0)))) = (op x0 (op x0 (op (op (op (op x3 x0) x0) (op x3 x3)) (op x2 x0))))).trans ((e6 x0 x3 x0 x2) : (op x0 (op x0 (op (op (op (op x3 x0) x0) (op x3 x3)) (op x2 x0)))) = x3))
  intro ua ub
  exact (e156 ua ua ua ua).symm.trans (e156 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x0 x2) x1) (op x0 x0)) (op x3 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
