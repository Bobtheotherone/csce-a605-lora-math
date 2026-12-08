import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op x0 (op x0 x2)) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op x0 (op x0 x2)) x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op x1 x2)) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op x1 x2)) x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_7 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 h) x0))))) (s2_3 x1 x2 x0).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 x2) x0)))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op x1 (op (op x1 x1) (op (op x2 x1) (op (op x2 (op x2 x0)) x1))))) x0))))).trans ((s2_3 x0 x1 (op (op x1 x1) (op (op x2 x1) (op (op x2 (op x2 x0)) x1)))) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op x1 (op (op x1 x1) (op (op x2 x1) (op (op x2 (op x2 x0)) x1))))) x0)))) = x1))
    have s2_10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op (op x1 x0) (op h x0))))) (s2_7 x1 x2 x0).symm) : (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 x0)))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op (op x1 x1) (op (op x2 x1) (op (op x2 x0) x1)))) x0))))).trans ((s2_7 x0 x1 (op (op x1 x1) (op (op x2 x1) (op (op x2 x0) x1)))) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op (op x1 x1) (op (op x2 x1) (op (op x2 x0) x1)))) x0)))) = x1))
    have s2_11 : c900 = c901 := ((((s2_10 c910 c900 c900).symm : c900 = (op c910 (op (op c910 c910) (op (op c900 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 c910) (op h (op c900 c910))))) s2_4) : (op c910 (op (op c910 c910) (op (op c900 c910) (op c900 c910)))) = (op c910 (op (op c910 c910) (op (op c901 c910) (op c900 c910)))))).trans ((s2_10 c910 c901 c900) : (op c910 (op (op c910 c910) (op (op c901 c910) (op c900 c910)))) = c901))
    exact (s2_11 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op x1 x2)) x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op x1 x2)) x0)))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e46 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op x0 x0) x3)) x0) (op (op (op x0 (op (op x0 x0) x3)) (op (op x0 (op (op x0 x0) x3)) x2)) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 x0) h))) (fun (h : M) => ⟨(op (op h x0) (op (op h (op h x2)) x0)), (e8 x0 h x2)⟩) (op (op (op x0 (op (op x0 x0) x3)) x0) (op (op (op x0 (op (op x0 x0) x3)) (op (op x0 (op (op x0 x0) x3)) x2)) x0)) x3 (e8 x0 (op x0 (op (op x0 x0) x3)) x2)
  obtain ⟨d2, e47⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op (op x0 (op x0 x0)) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) h))) (e47 x1 x0)) : (op x0 (op (op x0 x0) (d2 x1 x0))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op x1 x1)) x0))))).trans ((e8 x0 x1 x1) : (op x0 (op (op x0 x0) (op (op x1 x0) (op (op x1 (op x1 x1)) x0)))) = x1))
  have e50 : ∀ (x0 x1 : M), (d2 (op x0 (op (op x0 x0) x1)) x0) = x1 := fun x0 x1 => (((e47 (op x0 (op (op x0 x0) x1)) x0) : (d2 (op x0 (op (op x0 x0) x1)) x0) = (op (op (op x0 (op (op x0 x0) x1)) x0) (op (op (op x0 (op (op x0 x0) x1)) (op (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1)))) x0))).trans ((e46 x0 (op x0 (op (op x0 x0) x1)) x1) : (op (op (op x0 (op (op x0 x0) x1)) x0) (op (op (op x0 (op (op x0 x0) x1)) (op (op x0 (op (op x0 x0) x1)) (op x0 (op (op x0 x0) x1)))) x0)) = x1))
  have e83 : ∀ (x0 x1 : M), (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op x1 x1) (d2 x0 x1)))) (e49 x1 x0).symm) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = (i1 (op x1 (op (op x1 x1) (d2 x0 x1))) (op (op x1 x1) (d2 x0 x1)))).trans ((e10 x1 (op (op x1 x1) (d2 x0 x1))) : (i1 (op x1 (op (op x1 x1) (d2 x0 x1))) (op (op x1 x1) (d2 x0 x1))) = x1))
  have e95 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 (op x0 x2)) x1)) = (d2 x0 x1) := fun x0 x1 x2 => (((e50 x1 (op (op x0 x1) (op (op x0 (op x0 x2)) x1))).symm : (op (op x0 x1) (op (op x0 (op x0 x2)) x1)) = (d2 (op x1 (op (op x1 x1) (op (op x0 x1) (op (op x0 (op x0 x2)) x1)))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e8 x1 x0 x2)) : (d2 (op x1 (op (op x1 x1) (op (op x0 x1) (op (op x0 (op x0 x2)) x1)))) x1) = (d2 x0 x1)))
  obtain ⟨d4, e144⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x0) (d2 x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (d2 x1 x0)), fun x0 x1 => rfl⟩
  have e146 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e144 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (op (op x1 x1) (d2 x0 x1)))).trans ((e83 x0 x1) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1))
  have e149 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e146 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (i1 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e9 x1 (d4 x0 x1)) : (op (i1 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e220 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x2) x1)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) (op (op x0 h) x1))) (e149 x0 x2).symm) : (op (op x0 x1) (op (op x0 x2) x1)) = (op (op x0 x1) (op (op x0 (op x0 (d4 x0 x2))) x1))).trans ((e95 x0 x1 (d4 x0 x2)) : (op (op x0 x1) (op (op x0 (op x0 (d4 x0 x2))) x1)) = (d2 x0 x1)))
  have e240 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x1)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) (op h x1))) (e149 x0 x2).symm) : (op (op x0 x1) (op x2 x1)) = (op (op x0 x1) (op (op x0 (d4 x0 x2)) x1))).trans ((e220 x0 x1 (d4 x0 x2)) : (op (op x0 x1) (op (op x0 (d4 x0 x2)) x1)) = (d2 x0 x1)))
  have e281 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e9 x2 x1).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (op (i1 x2 x1) x1))).trans ((e240 x0 x1 (i1 x2 x1)) : (op (op x0 x1) (op (i1 x2 x1) x1)) = (d2 x0 x1)))
  have e310 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = x2 := fun x0 x1 x2 => (((e281 x0 x1 (d4 (op x0 x1) x2)).symm : (d2 x0 x1) = (op (op x0 x1) (d4 (op x0 x1) x2))).trans ((e149 (op x0 x1) x2) : (op (op x0 x1) (d4 (op x0 x1) x2)) = x2))
  intro ua ub
  exact (e310 ua ua ua).symm.trans (e310 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op (op x0 (op x0 x2)) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
