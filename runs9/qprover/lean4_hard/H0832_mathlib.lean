import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x2 (op x3 x2)) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x2 (op x3 x2)) (op x2 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x3 x2)) (op x2 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x3 x2)) (op x2 x0)))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op (op c900 (op c910 c900)) (op (op c900 (op c900 c900)) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 (op c900 c900)) (op c900 c910))))) s2_4) : (op c910 (op (op c900 (op c910 c900)) (op (op c900 (op c900 c900)) (op c900 c910)))) = (op c910 (op (op c901 (op c910 c901)) (op (op c900 (op c900 c900)) (op c900 c910)))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op (op c901 (op c910 c901)) (op (op c900 (op c900 c900)) (op c900 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x3 x2)) (op x2 x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x2 (op x3 x2)) (op x2 x0)))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e9 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 x4) (op x0 (op x0 x4))) (op (op x2 (op x3 x2)) (op x2 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x0 h)) (op (op x2 (op x3 x2)) (op x2 x0))), (e4 x0 h x2 x3)⟩) (op (op (op x0 x4) (op x0 (op x0 x4))) (op (op x2 (op x3 x2)) (op x2 x0))) x4 (e4 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x0)) (op (op x0 (op x0 x0)) (op x0 x1))) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) (op (op x0 (op x0 x0)) (op x0 x1))), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e10 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op x0 x1)) (op (op x1 (op x1 x1)) (op x1 x0))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op (op x1 (op x0 x1)) (op (op x1 (op x1 x1)) (op x1 x0)))) = x1))
  have e14 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x2 (op x3 x2)) (op x2 x0))) = x1 := fun x0 x1 x2 x3 => ((e9 x0 x2 x3 x1) : (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x2 (op x3 x2)) (op x2 x0))) = x1)
  have e18 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op (op x2 (op x3 x2)) (op x2 x0)))) = (i1 x1 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 (op x3 x2)) (op x2 x0))))) (e5 x1 x0).symm) : (op x0 (op x1 (op (op x2 (op x3 x2)) (op x2 x0)))) = (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op (op x2 (op x3 x2)) (op x2 x0))))).trans ((e4 x0 (i1 x1 x0) x2 x3) : (op x0 (op (op (i1 x1 x0) (op x0 (i1 x1 x0))) (op (op x2 (op x3 x2)) (op x2 x0)))) = (i1 x1 x0)))
  have e65 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x2 (op (i1 x2 x3) x0)))) = (i1 x1 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 (op h (op (i1 x2 x3) x0))))) (e5 x2 x3).symm) : (op x0 (op x1 (op x2 (op (i1 x2 x3) x0)))) = (op x0 (op x1 (op (op (i1 x2 x3) (op x3 (i1 x2 x3))) (op (i1 x2 x3) x0))))).trans ((e18 x0 x1 (i1 x2 x3) x3) : (op x0 (op x1 (op (op (i1 x2 x3) (op x3 (i1 x2 x3))) (op (i1 x2 x3) x0)))) = (i1 x1 x0)))
  have e76 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op x2 x0))) = (i1 x1 (op x0 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x1 h))) (e14 x0 (op x2 x0) x0 x2).symm) : (op (op x0 x0) (op x1 (op x2 x0))) = (op (op x0 x0) (op x1 (op (op (op x0 (op x2 x0)) (op x0 (op x0 (op x2 x0)))) (op (op x0 (op x2 x0)) (op x0 x0)))))).trans ((e18 (op x0 x0) x1 (op x0 (op x2 x0)) x0) : (op (op x0 x0) (op x1 (op (op (op x0 (op x2 x0)) (op x0 (op x0 (op x2 x0)))) (op (op x0 (op x2 x0)) (op x0 x0))))) = (i1 x1 (op x0 x0))))
  have e126 : ∀ (x0 x1 : M), (op x0 (i1 x1 (op x0 x0))) = (i1 (op x0 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e76 x0 x1 (i1 x1 x0)).symm) : (op x0 (i1 x1 (op x0 x0))) = (op x0 (op (op x0 x0) (op x1 (op (i1 x1 x0) x0))))).trans ((e65 x0 (op x0 x0) x1 x0) : (op x0 (op (op x0 x0) (op x1 (op (i1 x1 x0) x0)))) = (i1 (op x0 x0) x0)))
  have e136 : ∀ (x0 x1 : M), (op x0 x1) = (i1 (op x0 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e6 x1 (op x0 x0)).symm) : (op x0 x1) = (op x0 (i1 (op x1 (op (op x0 x0) x1)) (op x0 x0)))).trans ((e126 x0 (op x1 (op (op x0 x0) x1))) : (op x0 (i1 (op x1 (op (op x0 x0) x1)) (op x0 x0))) = (i1 (op x0 x0) x0)))
  have e157 : ∀ (x0 x1 : M), (i1 (op x0 x0) x0) = x1 := fun x0 x1 => (((e136 x0 (d1 x1 x0)).symm : (i1 (op x0 x0) x0) = (op x0 (d1 x1 x0))).trans ((e12 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e157 ua ua).symm.trans (e157 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x2 (op x3 x2)) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
