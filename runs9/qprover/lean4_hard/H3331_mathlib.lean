import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x2) (op x0 (op x2 (op (op x0 x2) (op x0 x2)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x2) (op x0 (op x2 (op (op x0 x2) (op x0 x2))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 (op (op c900 c910) (op c900 c910)))) = (op c901 (op c910 (op (op c901 c910) (op c901 c910)))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (op x1 (op (op x2 x1) (op x2 x1))))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x1) (op x2 (op x1 (op (op x2 x1) (op x2 x1))))) = x2)
    have s2_4 : (op c900 (op c910 (op (op c900 c910) (op c900 c910)))) = (op c901 (op c910 (op (op c901 c910) (op c901 c910)))) := (hyp : (op c900 (op c910 (op (op c900 c910) (op c900 c910)))) = (op c901 (op c910 (op (op c901 c910) (op c901 c910)))))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c910 c900).symm : c900 = (op (op c900 c910) (op c900 (op c910 (op (op c900 c910) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op (op c900 c910) h)) s2_4) : (op (op c900 c910) (op c900 (op c910 (op (op c900 c910) (op c900 c910))))) = (op (op c900 c910) (op c901 (op c910 (op (op c901 c910) (op c901 c910))))))).trans ((s2_3 c900 c910 c901) : (op (op c900 c910) (op c901 (op c910 (op (op c901 c910) (op c901 c910))))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (op (op (i1 x2 x1) x1) (op (i1 x2 x1) x1)))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 (op (op x0 x1) (op x0 x1))))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 (op (op x0 x1) (op x0 x1))))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) x1) x0 (e2 x1 (op x0 (op x1 (op (op x0 x1) (op x0 x1)))))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 (op x1 (op (op x2 x1) (op x2 x1))))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x1) (op x2 (op x1 (op (op x2 x1) (op x2 x1))))) = x2)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (op (op (i1 x2 x1) x1) (op (i1 x2 x1) x1)))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op x1 (op (op h x1) (op h x1)))), (e6 h x1)⟩) (op (i1 x2 x1) (op x1 (op (op (i1 x2 x1) x1) (op (i1 x2 x1) x1)))) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op x0 x1) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) x1)).trans ((e6 x0 x1) : (i1 (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op x1 (op (op (i1 x0 x1) x1) (op (i1 x0 x1) x1))))).trans ((e7 x1 x0) : (op (i1 x0 x1) (op x1 (op (op (i1 x0 x1) x1) (op (i1 x0 x1) x1)))) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e9 x2 x1).symm) : (op (op x0 x1) (d1 x2 x1)) = (op (op x0 x1) (op x2 (op x1 (op (op x2 x1) (op x2 x1)))))).trans ((e4 x0 x1 x2) : (op (op x0 x1) (op x2 (op x1 (op (op x2 x1) (op x2 x1))))) = x2))
  have e18 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e11 x2 x1).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (i1 x2 x1) x1))).trans ((e15 x0 x1 (i1 x2 x1)) : (op (op x0 x1) (d1 (i1 x2 x1) x1)) = (i1 x2 x1)))
  have e21 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (d1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (d1 x0 x2)))) (e15 x0 x2 x0).symm) : (op x0 (d1 x1 (d1 x0 x2))) = (op (op (op x0 x2) (d1 x0 x2)) (d1 x1 (d1 x0 x2)))).trans ((e15 (op x0 x2) (d1 x0 x2) x1) : (op (op (op x0 x2) (d1 x0 x2)) (d1 x1 (d1 x0 x2))) = x1))
  have e27 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1) x2) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e18 x0 x1 x0).symm) : (op (i1 x0 x1) x2) = (op (op (op x0 x1) x0) x2)).trans ((e18 (op x0 x1) x0 x2) : (op (op (op x0 x1) x0) x2) = (i1 x2 x0)))
  have e29 : ∀ (x0 x1 x2 : M), (i1 x0 (d1 x1 x2)) = (op x1 x0) := fun x0 x1 x2 => (((e21 x1 (i1 x0 (d1 x1 x2)) x2).symm : (i1 x0 (d1 x1 x2)) = (op x1 (d1 (i1 x0 (d1 x1 x2)) (d1 x1 x2)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e11 x0 (d1 x1 x2))) : (op x1 (d1 (i1 x0 (d1 x1 x2)) (d1 x1 x2))) = (op x1 x0)))
  have e57 : ∀ (x0 x1 : M), (op x0 (op x1 (i1 (op x0 x1) x1))) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e18 x0 x1 (op x0 x1)).symm) : (op x0 (op x1 (i1 (op x0 x1) x1))) = (op x0 (op x1 (op (op x0 x1) (op x0 x1))))).trans ((e9 x0 x1) : (op x0 (op x1 (op (op x0 x1) (op x0 x1)))) = (d1 x0 x1)))
  have e58 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = (i1 (op x2 (i1 (i1 x2 x1) x2)) x1) := fun x0 x1 x2 => ((((e57 (op x0 x1) x2).symm : (d1 (op x0 x1) x2) = (op (op x0 x1) (op x2 (i1 (op (op x0 x1) x2) x2)))).trans ((e18 x0 x1 (op x2 (i1 (op (op x0 x1) x2) x2))) : (op (op x0 x1) (op x2 (i1 (op (op x0 x1) x2) x2))) = (i1 (op x2 (i1 (op (op x0 x1) x2) x2)) x1))).trans ((congrArg (fun (h : M) => (i1 (op x2 (i1 h x2)) x1)) (e18 x0 x1 x2)) : (i1 (op x2 (i1 (op (op x0 x1) x2) x2)) x1) = (i1 (op x2 (i1 (i1 x2 x1) x2)) x1)))
  have e83 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (d1 x1 x2)) x3) = (d1 x1 x3) := fun x0 x1 x2 x3 => (((((e58 x0 (d1 x1 x2) x3) : (d1 (op x0 (d1 x1 x2)) x3) = (i1 (op x3 (i1 (i1 x3 (d1 x1 x2)) x3)) (d1 x1 x2))).trans ((e29 (op x3 (i1 (i1 x3 (d1 x1 x2)) x3)) x1 x2) : (i1 (op x3 (i1 (i1 x3 (d1 x1 x2)) x3)) (d1 x1 x2)) = (op x1 (op x3 (i1 (i1 x3 (d1 x1 x2)) x3))))).trans ((congrArg (fun (h : M) => (op x1 (op x3 (i1 h x3)))) (e29 x3 x1 x2)) : (op x1 (op x3 (i1 (i1 x3 (d1 x1 x2)) x3))) = (op x1 (op x3 (i1 (op x1 x3) x3))))).trans ((e57 x1 x3) : (op x1 (op x3 (i1 (op x1 x3) x3))) = (d1 x1 x3)))
  have e103 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => ((((e10 (op x0 (d1 x1 x2)) x0).symm : (op x0 (d1 x1 x2)) = (i1 (d1 (op x0 (d1 x1 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e83 x0 x1 x2 x0)) : (i1 (d1 (op x0 (d1 x1 x2)) x0) x0) = (i1 (d1 x1 x0) x0))).trans ((e10 x1 x0) : (i1 (d1 x1 x0) x0) = x1))
  have e109 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h x2), (e103 x0 h x2)⟩) (d1 (op x0 x3) x2) x3 (e103 x0 (op x0 x3) x2)
  have e110 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((e109 x0 x2 x1) : (d1 (op x0 x1) x2) = x1)
  have e111 : ∀ (x0 x1 x2 : M), (op x0 x1) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e11 x1 x2).symm) : (op x0 x1) = (op x0 (d1 (i1 x1 x2) x2))).trans ((e103 x0 (i1 x1 x2) x2) : (op x0 (d1 (i1 x1 x2) x2)) = (i1 x1 x2)))
  have e112 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e18 x0 x2 (d1 x0 x1)).symm : (i1 (d1 x0 x1) x2) = (op (op x0 x2) (d1 x0 x1))).trans ((e103 (op x0 x2) x0 x1) : (op (op x0 x2) (d1 x0 x1)) = x0))
  have e118 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (op x1 (i1 (op x0 x1) x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e57 x0 x1).symm) : (d1 (d1 x0 x1) x2) = (d1 (op x0 (op x1 (i1 (op x0 x1) x1))) x2)).trans ((e110 x0 (op x1 (i1 (op x0 x1) x1)) x2) : (d1 (op x0 (op x1 (i1 (op x0 x1) x1))) x2) = (op x1 (i1 (op x0 x1) x1))))
  have e154 : ∀ (x0 x1 : M), (d1 x0 (i1 (op x1 x0) x0)) = (op x0 x1) := fun x0 x1 => ((((((e57 x0 (i1 (op x1 x0) x0)).symm : (d1 x0 (i1 (op x1 x0) x0)) = (op x0 (op (i1 (op x1 x0) x0) (i1 (op x0 (i1 (op x1 x0) x0)) (i1 (op x1 x0) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (i1 (op x1 x0) x0) (i1 h (i1 (op x1 x0) x0))))) (e118 x1 x0 x0).symm) : (op x0 (op (i1 (op x1 x0) x0) (i1 (op x0 (i1 (op x1 x0) x0)) (i1 (op x1 x0) x0)))) = (op x0 (op (i1 (op x1 x0) x0) (i1 (d1 (d1 x1 x0) x0) (i1 (op x1 x0) x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op (i1 (op x1 x0) x0) h))) (e112 (d1 x1 x0) x0 (i1 (op x1 x0) x0))) : (op x0 (op (i1 (op x1 x0) x0) (i1 (d1 (d1 x1 x0) x0) (i1 (op x1 x0) x0)))) = (op x0 (op (i1 (op x1 x0) x0) (d1 x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e27 (op x1 x0) x0 (d1 x1 x0))) : (op x0 (op (i1 (op x1 x0) x0) (d1 x1 x0))) = (op x0 (i1 (d1 x1 x0) (op x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e112 x1 x0 (op x1 x0))) : (op x0 (i1 (d1 x1 x0) (op x1 x0))) = (op x0 x1)))
  have e224 : ∀ (x0 x1 : M), (i1 x0 x1) = x1 := fun x0 x1 => ((((e18 x0 x1 x0).symm : (i1 x0 x1) = (op (op x0 x1) x0)).trans ((e154 (op x0 x1) x0).symm : (op (op x0 x1) x0) = (d1 (op x0 x1) (i1 (op x0 (op x0 x1)) (op x0 x1))))).trans ((e110 x0 x1 (i1 (op x0 (op x0 x1)) (op x0 x1))) : (d1 (op x0 x1) (i1 (op x0 (op x0 x1)) (op x0 x1))) = x1))
  have e241 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e111 x0 x1 x2) : (op x0 x1) = (i1 x1 x2)).trans ((e224 x1 x2) : (i1 x1 x2) = x2))
  intro ua ub
  exact (e241 ua ua ua).symm.trans (e241 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x2) (op x0 (op x2 (op (op x0 x2) (op x0 x2)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
