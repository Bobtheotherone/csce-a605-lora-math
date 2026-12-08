import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op x1 (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op x1 (op x2 x1))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c910 (op c911 c910))) = (op c901 (op c910 (op c911 c910))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op x0 (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op x0 (op x2 x0))))) = x1)
    have s2_4 : (op c900 (op c910 (op c911 c910))) = (op c901 (op c910 (op c911 c910))) := (hyp : (op c900 (op c910 (op c911 c910))) = (op c901 (op c910 (op c911 c910))))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op c910 (op c900 (op c910 (op c911 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 h))) s2_4) : (op c910 (op c910 (op c900 (op c910 (op c911 c910))))) = (op c910 (op c910 (op c901 (op c910 (op c911 c910))))))).trans ((s2_3 c910 c901 c911) : (op c910 (op c910 (op c901 (op c910 (op c911 c910))))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op x1 (op x2 x1))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 (op x2 x1)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op x1 (op x2 x1))) x1 x2) x0 (e2 x1 x2 (op x0 (op x1 (op x2 x1))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op x0 (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x1 (op x0 (op x2 x0))))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 (op x2 x1))) x1 x2) = x0 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (i1 (op x0 (op x1 (op x2 x1))) x1 x2) = x0)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op x1 (op x2 x1))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (op x2 x1))), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e10 x0 x1 x2).symm : (op x0 (op x1 (op x2 x1))) = (d1 x0 x1 x2))
  have e12 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e10 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op x0 (op x1 (op x2 x1))) x1 x2)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op x1 (op x2 x1))) x1 x2) = x0))
  have e19 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (d1 x1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e11 x1 x0 x2).symm) : (op x0 (op x0 (d1 x1 x0 x2))) = (op x0 (op x0 (op x1 (op x0 (op x2 x0)))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op x1 (op x0 (op x2 x0))))) = x1))
  have e26 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 x3)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(d1 h x0 x2), (e19 x0 h x2)⟩) (d1 (op x0 (op x0 x3)) x0 x2) x3 (e19 x0 (op x0 (op x0 x3)) x2)
  have e27 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e26 x0 x2 x1) : (d1 (op x0 (op x0 x1)) x0 x2) = x1)
  have e44 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) x0 x2) = (op x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e11 x0 x0 x1).symm) : (d1 (d1 x0 x0 x1) x0 x2) = (d1 (op x0 (op x0 (op x1 x0))) x0 x2)).trans ((e27 x0 (op x1 x0) x2) : (d1 (op x0 (op x0 (op x1 x0))) x0 x2) = (op x1 x0)))
  have e46 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e19 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2)).trans ((e27 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (d1 x0 x1 x3))) x1 x2) = (d1 x0 x1 x3)))
  have e49 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e46 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e12 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e72 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e44 x1 x0 x0).symm : (op x0 x1) = (d1 (d1 x1 x1 x0) x1 x0)).trans ((congrArg (fun (h : M) => (d1 h x1 x0)) (e46 x1 x1 x2 x0).symm) : (d1 (d1 x1 x1 x0) x1 x0) = (d1 (d1 x1 x1 x2) x1 x0))).trans ((e44 x1 x2 x0) : (d1 (d1 x1 x1 x2) x1 x0) = (op x2 x1)))
  have e76 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x3 x1 x2) := fun x0 x1 x2 x3 => ((((e11 x0 x1 x2).symm : (d1 x0 x1 x2) = (op x0 (op x1 (op x2 x1)))).trans ((e72 x0 (op x1 (op x2 x1)) x3) : (op x0 (op x1 (op x2 x1))) = (op x3 (op x1 (op x2 x1))))).trans ((e11 x3 x1 x2) : (op x3 (op x1 (op x2 x1))) = (d1 x3 x1 x2)))
  have e108 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e49 x0 x0 x0 x0).symm : x0 = (i1 (d1 x0 x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e76 x1 x0 x0 x0).symm) : (i1 (d1 x0 x0 x0) x0 x0) = (i1 (d1 x1 x0 x0) x0 x0))).trans ((e49 x1 x0 x0 x0) : (i1 (d1 x1 x0 x0) x0 x0) = x1))
  intro ua ub
  exact (e108 ua ua).symm.trans (e108 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x0 (op x1 (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
