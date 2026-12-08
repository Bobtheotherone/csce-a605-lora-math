import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x0 x2) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x0 x2) (op x2 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 x0)) (op (op x1 x2) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op x1 x0)) (op (op x1 x2) (op x2 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : ∀ (x0 : M), (op c910 (op (op c910 (op c901 c910)) (op (op c900 x0) (op x0 c910)))) = c900 := fun x0 => (((congrArg (fun (h : M) => (op c910 (op (op c910 h) (op (op c900 x0) (op x0 c910))))) s2_4.symm) : (op c910 (op (op c910 (op c901 c910)) (op (op c900 x0) (op x0 c910)))) = (op c910 (op (op c910 (op c900 c910)) (op (op c900 x0) (op x0 c910))))).trans ((s2_3 c910 c900 x0) : (op c910 (op (op c910 (op c900 c910)) (op (op c900 x0) (op x0 c910)))) = c900))
    have s2_9 : c900 = c901 := ((((s2_5 c910).symm : c900 = (op c910 (op (op c910 (op c901 c910)) (op (op c900 c910) (op c910 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 (op c901 c910)) (op h (op c910 c910))))) s2_4) : (op c910 (op (op c910 (op c901 c910)) (op (op c900 c910) (op c910 c910)))) = (op c910 (op (op c910 (op c901 c910)) (op (op c901 c910) (op c910 c910)))))).trans ((s2_3 c910 c901 c910) : (op c910 (op (op c910 (op c901 c910)) (op (op c901 c910) (op c910 c910)))) = c901))
    exact (s2_9 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 x0)) (op (op x1 x2) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 (op x1 x0)) (op (op x1 x2) (op x2 x0)))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e13 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x0 x3) x0)) (op (op (op x0 x3) x2) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 (op h x0)) (op (op h x2) (op x2 x0))), (e6 x0 h x2)⟩) (op (op x0 (op (op x0 x3) x0)) (op (op (op x0 x3) x2) (op x2 x0))) x3 (e6 x0 (op x0 x3) x2)
  have e18 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) x0)) (op (op (op x0 x1) x2) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e13 x0 x2 x1) : (op (op x0 (op (op x0 x1) x0)) (op (op (op x0 x1) x2) (op x2 x0))) = x1)
  have e48 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op (op x0 x0) (op x0 (op x0 x0))) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op (op (op x0 x0) (op x0 (op x0 x0))) h))) (e18 x0 x1 x0).symm) : (op (op x0 x0) (op (op (op x0 x0) (op x0 (op x0 x0))) x1)) = (op (op x0 x0) (op (op (op x0 x0) (op x0 (op x0 x0))) (op (op x0 (op (op x0 x1) x0)) (op (op (op x0 x1) x0) (op x0 x0)))))).trans ((e6 (op x0 x0) x0 (op (op x0 x1) x0)) : (op (op x0 x0) (op (op (op x0 x0) (op x0 (op x0 x0))) (op (op x0 (op (op x0 x1) x0)) (op (op (op x0 x1) x0) (op x0 x0))))) = x0))
  obtain ⟨d2, e68⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x1 x0)) (op (op x1 x0) (op x0 x0))) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) (op (op x1 x0) (op x0 x0))), fun x0 x1 => rfl⟩
  have e69 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (op (op x1 x0) (op x0 x0))) = (d2 x0 x1) := fun x0 x1 => ((e68 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op x1 x0) (op x0 x0))) = (d2 x0 x1))
  have e105 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 (op x0 x0))) = (d2 x0 (i1 x1 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) (op h (op x0 x0)))) (e7 x1 x0).symm) : (op (op x0 x1) (op x1 (op x0 x0))) = (op (op x0 x1) (op (op (i1 x1 x0) x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op (op (i1 x1 x0) x0) (op x0 x0)))) (e7 x1 x0).symm) : (op (op x0 x1) (op (op (i1 x1 x0) x0) (op x0 x0))) = (op (op x0 (op (i1 x1 x0) x0)) (op (op (i1 x1 x0) x0) (op x0 x0))))).trans ((e69 x0 (i1 x1 x0)) : (op (op x0 (op (i1 x1 x0) x0)) (op (op (i1 x1 x0) x0) (op x0 x0))) = (d2 x0 (i1 x1 x0))))
  have e208 : ∀ (x0 x1 : M), (op (op x0 x0) (op (d2 x0 (i1 x0 x0)) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x1))) (e105 x0 x0).symm) : (op (op x0 x0) (op (d2 x0 (i1 x0 x0)) x1)) = (op (op x0 x0) (op (op (op x0 x0) (op x0 (op x0 x0))) x1))).trans ((e48 x0 x1) : (op (op x0 x0) (op (op (op x0 x0) (op x0 (op x0 x0))) x1)) = x0))
  have e210 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e6 (d2 x0 (i1 x0 x0)) x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op (d2 x0 (i1 x0 x0)) (op (op (d2 x0 (i1 x0 x0)) (op x1 (d2 x0 (i1 x0 x0)))) (op (op x1 x0) (op x0 (d2 x0 (i1 x0 x0)))))))).trans ((e208 x0 (op (op (d2 x0 (i1 x0 x0)) (op x1 (d2 x0 (i1 x0 x0)))) (op (op x1 x0) (op x0 (d2 x0 (i1 x0 x0)))))) : (op (op x0 x0) (op (d2 x0 (i1 x0 x0)) (op (op (d2 x0 (i1 x0 x0)) (op x1 (d2 x0 (i1 x0 x0)))) (op (op x1 x0) (op x0 (d2 x0 (i1 x0 x0))))))) = x0))
  have e234 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e6 (op x1 x1) x0 x0).symm : x0 = (op (op x1 x1) (op (op (op x1 x1) (op x0 (op x1 x1))) (op (op x0 x0) (op x0 (op x1 x1)))))).trans ((e210 x1 (op (op (op x1 x1) (op x0 (op x1 x1))) (op (op x0 x0) (op x0 (op x1 x1))))) : (op (op x1 x1) (op (op (op x1 x1) (op x0 (op x1 x1))) (op (op x0 x0) (op x0 (op x1 x1))))) = x1))
  intro ua ub
  exact (e234 ua ua).symm.trans (e234 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x0 x2) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
