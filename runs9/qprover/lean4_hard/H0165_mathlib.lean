import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op x0 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op x0 (op x1 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 (op c910 c910))) = (op c901 (op c901 (op c910 c910))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0))))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0))))) = x2)
    have s2_4 : (op c900 (op c900 (op c910 c910))) = (op c901 (op c901 (op c910 c910))) := (hyp : (op c900 (op c900 (op c910 c910))) = (op c901 (op c901 (op c910 c910))))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op c900 (op c900 (op c910 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c900 c910) h))) s2_4) : (op c910 (op (op c900 c910) (op c900 (op c900 (op c910 c910))))) = (op c910 (op (op c900 c910) (op c901 (op c901 (op c910 c910))))))).trans ((s2_3 c910 c900 c901) : (op c910 (op (op c900 c910) (op c901 (op c901 (op c910 c910))))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) (op x1 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 (op x1 x1)))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 (op x1 x1)))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 (op x1 x1))) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 (op x1 x1))) x1) x0 (e2 x1 (op x0 (op x0 (op x1 x1))))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0))))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0))))) = x2)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 (op x1 x1))) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 (op x1 x1))) x1) = x0)
  have e11 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) (op x1 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op h (op x1 x1))), (e8 h x1)⟩) (op (i1 x2 x1) (op (i1 x2 x1) (op x1 x1))) x2 (e8 (i1 x2 x1) x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x0 (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op x0 (op x1 x1))), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x1))) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op x0 (op x0 (op x1 x1))) = (d1 x0 x1))
  have e14 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e12 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op x0 (op x0 (op x1 x1))) x1)).trans ((e8 x0 x1) : (i1 (op x0 (op x0 (op x1 x1))) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e12 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op (i1 x0 x1) (op x1 x1)))).trans ((e11 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (op x1 x1))) = x0))
  have e19 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (d1 x2 x0))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e13 x2 x0).symm) : (op x0 (op (op x1 x0) (d1 x2 x0))) = (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0)))))).trans ((e6 x0 x1 x2) : (op x0 (op (op x1 x0) (op x2 (op x2 (op x0 x0))))) = x2))
  have e20 : ∀ (x0 x1 x3 : M), (op (op x1 x0) (d1 (op x0 x3) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x1 x0) (d1 h x0)), (e19 x0 x1 h)⟩) (op (op x1 x0) (d1 (op x0 x3) x0)) x3 (e19 x0 x1 (op x0 x3))
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e21 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x1 x0) (d1 x1 x0)))).trans ((e19 x0 x1 x1) : (op x0 (op (op x1 x0) (d1 x1 x0))) = x1))
  have e24 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e21 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op (op x0 x1) x0) (d1 (op x0 x1) x0))).trans ((e20 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (d1 (op x0 x1) x0)) = x1))
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 (op x1 x2) x1)) = x2 := fun x0 x1 x2 => ((e20 x1 x0 x2) : (op (op x0 x1) (d1 (op x1 x2) x1)) = x2)
  have e26 : ∀ (x0 x1 x3 : M), (d1 (op x0 (op (op x1 x0) x3)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op (op x1 x0) h))) (fun (h : M) => ⟨(d1 h x0), (e19 x0 x1 h)⟩) (d1 (op x0 (op (op x1 x0) x3)) x0) x3 (e19 x0 x1 (op x0 (op (op x1 x0) x3)))
  have e27 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op (op x1 x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e26 x0 x1 x2) : (d1 (op x0 (op (op x1 x0) x2)) x0) = x2)
  have e28 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (e15 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (d1 (i1 x2 x0) x0)))).trans ((e19 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (d1 (i1 x2 x0) x0))) = (i1 x2 x0)))
  have e34 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 (d1 x0 x1) x0) := fun x0 x1 => (((e24 x0 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d2 (op x0 (op x0 (op x1 x1))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e13 x0 x1)) : (d2 (op x0 (op x0 (op x1 x1))) x0) = (d2 (d1 x0 x1) x0)))
  have e35 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 x1)) = (d2 x2 x1) := fun x0 x1 x2 => (((e24 x1 (op (op x0 x1) (d1 x2 x1))).symm : (op (op x0 x1) (d1 x2 x1)) = (d2 (op x1 (op (op x0 x1) (d1 x2 x1))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e19 x1 x0 x2)) : (d2 (op x1 (op (op x0 x1) (d1 x2 x1))) x1) = (d2 x2 x1)))
  have e64 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e27 x1 x3 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (op x1 (op (op x3 x1) x2)) x1))).trans ((e25 x0 x1 (op (op x3 x1) x2)) : (op (op x0 x1) (d1 (op x1 (op (op x3 x1) x2)) x1)) = (op (op x3 x1) x2)))
  have e79 : ∀ (x0 x1 : M), (op x0 x0) = (d2 (d2 (d1 x1 x0) x1) x1) := fun x0 x1 => (((e24 x1 (op x0 x0)).symm : (op x0 x0) = (d2 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e34 x1 x0)) : (d2 (op x1 (op x0 x0)) x1) = (d2 (d2 (d1 x1 x0) x1) x1)))
  have e88 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) (op x2 x1)) = (d1 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x2 x1))) (e35 x2 x1 x0).symm) : (d2 (d2 x0 x1) (op x2 x1)) = (d2 (op (op x2 x1) (d1 x0 x1)) (op x2 x1))).trans ((e24 (op x2 x1) (d1 x0 x1)) : (d2 (op (op x2 x1) (d1 x0 x1)) (op x2 x1)) = (d1 x0 x1)))
  have e113 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (d2 x1 x2)) x3) = (op x1 x3) := fun x0 x1 x2 x3 => (((e64 x2 (d2 x1 x2) x3 x0).symm : (op (op x0 (d2 x1 x2)) x3) = (op (op x2 (d2 x1 x2)) x3)).trans ((congrArg (fun (h : M) => (op h x3)) (e23 x2 x1)) : (op (op x2 (d2 x1 x2)) x3) = (op x1 x3)))
  have e222 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (d2 x1 x2)) x3) = (d1 x1 x3) := fun x0 x1 x2 x3 => (((((e13 (op x0 (d2 x1 x2)) x3).symm : (d1 (op x0 (d2 x1 x2)) x3) = (op (op x0 (d2 x1 x2)) (op (op x0 (d2 x1 x2)) (op x3 x3)))).trans ((e113 x0 x1 x2 (op (op x0 (d2 x1 x2)) (op x3 x3))) : (op (op x0 (d2 x1 x2)) (op (op x0 (d2 x1 x2)) (op x3 x3))) = (op x1 (op (op x0 (d2 x1 x2)) (op x3 x3))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e113 x0 x1 x2 (op x3 x3))) : (op x1 (op (op x0 (d2 x1 x2)) (op x3 x3))) = (op x1 (op x1 (op x3 x3))))).trans ((e13 x1 x3) : (op x1 (op x1 (op x3 x3))) = (d1 x1 x3)))
  have e279 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = x1 := fun x0 x1 x2 => ((((e14 (op x0 (d2 x1 x2)) x0).symm : (op x0 (d2 x1 x2)) = (i1 (d1 (op x0 (d2 x1 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e222 x0 x1 x2 x0)) : (i1 (d1 (op x0 (d2 x1 x2)) x0) x0) = (i1 (d1 x1 x0) x0))).trans ((e14 x1 x0) : (i1 (d1 x1 x0) x0) = x1))
  have e299 : ∀ (x0 x1 x2 : M), (i1 (d2 x0 x1) x2) = (op x2 x0) := fun x0 x1 x2 => (((e28 x2 x0 (d2 x0 x1)).symm : (i1 (d2 x0 x1) x2) = (op x2 (op (op x0 x2) (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (op x2 h)) (e279 (op x0 x2) x0 x1)) : (op x2 (op (op x0 x2) (d2 x0 x1))) = (op x2 x0)))
  have e333 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (i1 (op x1 x1) x2) := fun x0 x1 x2 => ((((e279 x2 (d1 x0 x1) x0).symm : (d1 x0 x1) = (op x2 (d2 (d1 x0 x1) x0))).trans ((e299 (d2 (d1 x0 x1) x0) x0 x2).symm : (op x2 (d2 (d1 x0 x1) x0)) = (i1 (d2 (d2 (d1 x0 x1) x0) x0) x2))).trans ((congrArg (fun (h : M) => (i1 h x2)) (e79 x1 x0).symm) : (i1 (d2 (d2 (d1 x0 x1) x0) x0) x2) = (i1 (op x1 x1) x2)))
  have e334 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i1 h x2)) (e88 x0 x1 x0).symm) : (i1 (d1 x0 x1) x2) = (i1 (d2 (d2 x0 x1) (op x0 x1)) x2)).trans ((e299 (d2 x0 x1) (op x0 x1) x2) : (i1 (d2 (d2 x0 x1) (op x0 x1)) x2) = (op x2 (d2 x0 x1)))).trans ((e279 x2 x0 x1) : (op x2 (d2 x0 x1)) = x0))
  have e486 : ∀ (x0 x1 x2 x3 : M), (i1 (i1 (op x0 x0) x1) x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2)) (e333 x3 x0 x1).symm) : (i1 (i1 (op x0 x0) x1) x2) = (i1 (d1 x3 x0) x2)).trans ((e334 x3 x0 x2) : (i1 (d1 x3 x0) x2) = x3))
  intro ua ub
  exact (e486 ua ua ua ua).symm.trans (e486 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 x1) (op x0 (op x0 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
