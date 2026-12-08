import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x0) (op x1 (op x1 (op (op x2 x1) x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x0) (op x1 (op x1 (op (op x2 x1) x1))))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x1) (op x0 (op x0 (op (op x2 x0) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x1) (op x0 (op x0 (op (op x2 x0) x0))))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op (op c900 c900) (op c900 (op c900 (op (op c900 c900) c900)))))).trans ((congrArg (fun (h : M) => (op c900 (op h (op c900 (op c900 (op (op c900 c900) c900)))))) s2_4) : (op c900 (op (op c900 c900) (op c900 (op c900 (op (op c900 c900) c900))))) = (op c900 (op (op c901 c901) (op c900 (op c900 (op (op c900 c900) c900))))))).trans ((s2_3 c900 c901 c900) : (op c900 (op (op c901 c901) (op c900 (op c900 (op (op c900 c900) c900))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x1) (op x0 (op x0 (op (op x2 x0) x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x1) (op x0 (op x0 (op (op x2 x0) x0))))) = x1)
  have e5 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e6 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e8 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x0 x3)) (op x0 (op x0 (op (op x2 x0) x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h h) (op x0 (op x0 (op (op x2 x0) x0)))), (e4 x0 h x2)⟩) (op (op (op x0 x3) (op x0 x3)) (op x0 (op x0 (op (op x2 x0) x0)))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e9⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x1 (op x1 (op (op x0 x1) x1)))) := ⟨fun x0 x1 => (op (op x0 x0) (op x1 (op x1 (op (op x0 x1) x1)))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e9 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 x1) (op x0 (op x0 (op (op x1 x0) x0)))))).trans ((e4 x0 x1 x1) : (op x0 (op (op x1 x1) (op x0 (op x0 (op (op x1 x0) x0))))) = x1))
  have e12 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e9 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 x1)) (op x0 (op x0 (op (op (op x0 x1) x0) x0))))).trans ((e8 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op x0 x1)) (op x0 (op x0 (op (op (op x0 x1) x0) x0)))) = x1))
  have e16 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x0 (op x0 (op (op x2 x0) x0))))) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op x0 (op (op x2 x0) x0)))))) (e5 x1).symm) : (op x0 (op x1 (op x0 (op x0 (op (op x2 x0) x0))))) = (op x0 (op (op (i1 x1) (i1 x1)) (op x0 (op x0 (op (op x2 x0) x0)))))).trans ((e4 x0 (i1 x1) x2) : (op x0 (op (op (i1 x1) (i1 x1)) (op x0 (op x0 (op (op x2 x0) x0))))) = (i1 x1)))
  have e35 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x1 (op (op x2 x1) x1)))) = (d1 (i1 x0) x1) := fun x0 x1 x2 => (((e12 x1 (op x0 (op x1 (op x1 (op (op x2 x1) x1))))).symm : (op x0 (op x1 (op x1 (op (op x2 x1) x1)))) = (d1 (op x1 (op x0 (op x1 (op x1 (op (op x2 x1) x1))))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e16 x1 x0 x2)) : (d1 (op x1 (op x0 (op x1 (op x1 (op (op x2 x1) x1))))) x1) = (d1 (i1 x0) x1)))
  have e40 : ∀ (x0 x1 x2 : M), (d1 (d1 (i1 x0) x1) x0) = (op x1 (op x1 (op (op x2 x1) x1))) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e35 x0 x1 x2).symm) : (d1 (d1 (i1 x0) x1) x0) = (d1 (op x0 (op x1 (op x1 (op (op x2 x1) x1)))) x0)).trans ((e12 x0 (op x1 (op x1 (op (op x2 x1) x1)))) : (d1 (op x0 (op x1 (op x1 (op (op x2 x1) x1)))) x0) = (op x1 (op x1 (op (op x2 x1) x1)))))
  have e44 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x0)) = (d1 (d1 (d1 (i1 x2) x0) x2) x0) := fun x0 x1 x2 => (((e12 x0 (op x0 (op (op x1 x0) x0))).symm : (op x0 (op (op x1 x0) x0)) = (d1 (op x0 (op x0 (op (op x1 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e40 x2 x0 x1).symm) : (d1 (op x0 (op x0 (op (op x1 x0) x0))) x0) = (d1 (d1 (d1 (i1 x2) x0) x2) x0)))
  have e45 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d1 (i1 x1) x2) x1)) = (d1 (i1 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e40 x1 x2 x0)) : (op x0 (d1 (d1 (i1 x1) x2) x1)) = (op x0 (op x2 (op x2 (op (op x0 x2) x2))))).trans ((e35 x0 x2 x0) : (op x0 (op x2 (op x2 (op (op x0 x2) x2)))) = (d1 (i1 x0) x2)))
  have e46 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d1 x1 x2) (op x1 x1))) = (d1 (i1 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (d1 (d1 h x2) (op x1 x1)))) (e6 x1).symm) : (op x0 (d1 (d1 x1 x2) (op x1 x1))) = (op x0 (d1 (d1 (i1 (op x1 x1)) x2) (op x1 x1)))).trans ((e45 x0 (op x1 x1) x2) : (op x0 (d1 (d1 (i1 (op x1 x1)) x2) (op x1 x1))) = (d1 (i1 x0) x2)))
  have e179 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x0)) = (op x0 (op (op x2 x0) x0)) := fun x0 x1 x2 => ((((e12 x0 (op x0 (op (op x1 x0) x0))).symm : (op x0 (op (op x1 x0) x0)) = (d1 (op x0 (op x0 (op (op x1 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e40 x0 x0 x1).symm) : (d1 (op x0 (op x0 (op (op x1 x0) x0))) x0) = (d1 (d1 (d1 (i1 x0) x0) x0) x0))).trans ((e44 x0 x2 x0).symm : (d1 (d1 (d1 (i1 x0) x0) x0) x0) = (op x0 (op (op x2 x0) x0))))
  have e196 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => ((((e12 x1 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d1 (op x1 (op (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e179 x1 x2 x0).symm) : (d1 (op x1 (op (op x0 x1) x1)) x1) = (d1 (op x1 (op (op x2 x1) x1)) x1))).trans ((e12 x1 (op (op x2 x1) x1)) : (d1 (op x1 (op (op x2 x1) x1)) x1) = (op (op x2 x1) x1)))
  have e208 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x2)) (d1 x1 x2)) = (op x1 (d1 x1 x2)) := fun x0 x1 x2 => (((e196 x2 (d1 x1 x2) x0).symm : (op (op x0 (d1 x1 x2)) (d1 x1 x2)) = (op (op x2 (d1 x1 x2)) (d1 x1 x2))).trans ((congrArg (fun (h : M) => (op h (d1 x1 x2))) (e11 x2 x1)) : (op (op x2 (d1 x1 x2)) (d1 x1 x2)) = (op x1 (d1 x1 x2))))
  have e251 : ∀ (x0 x1 x2 : M), (d1 (i1 (d1 x0 x1)) x1) = (d1 (i1 (d1 (i1 x2) x1)) x1) := fun x0 x1 x2 => (((((e46 (d1 x0 x1) x0 x1).symm : (d1 (i1 (d1 x0 x1)) x1) = (op (d1 x0 x1) (d1 (d1 x0 x1) (op x0 x0)))).trans ((e208 x2 (d1 x0 x1) (op x0 x0)).symm : (op (d1 x0 x1) (d1 (d1 x0 x1) (op x0 x0))) = (op (op x2 (d1 (d1 x0 x1) (op x0 x0))) (d1 (d1 x0 x1) (op x0 x0))))).trans ((e46 (op x2 (d1 (d1 x0 x1) (op x0 x0))) x0 x1) : (op (op x2 (d1 (d1 x0 x1) (op x0 x0))) (d1 (d1 x0 x1) (op x0 x0))) = (d1 (i1 (op x2 (d1 (d1 x0 x1) (op x0 x0)))) x1))).trans ((congrArg (fun (h : M) => (d1 (i1 h) x1)) (e46 x2 x0 x1)) : (d1 (i1 (op x2 (d1 (d1 x0 x1) (op x0 x0)))) x1) = (d1 (i1 (d1 (i1 x2) x1)) x1)))
  have e260 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1)) = (i1 (d1 (i1 x2) x1)) := fun x0 x1 x2 => ((((e11 x1 (i1 (d1 x0 x1))).symm : (i1 (d1 x0 x1)) = (op x1 (d1 (i1 (d1 x0 x1)) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e251 x0 x1 x2)) : (op x1 (d1 (i1 (d1 x0 x1)) x1)) = (op x1 (d1 (i1 (d1 (i1 x2) x1)) x1)))).trans ((e11 x1 (i1 (d1 (i1 x2) x1))) : (op x1 (d1 (i1 (d1 (i1 x2) x1)) x1)) = (i1 (d1 (i1 x2) x1))))
  have e310 : ∀ (x0 x1 x2 : M), (i1 x0) = (i1 (d1 (i1 x1) x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h)) (e12 x2 x0).symm) : (i1 x0) = (i1 (d1 (op x2 x0) x2))).trans ((e260 (op x2 x0) x2 x1) : (i1 (d1 (op x2 x0) x2)) = (i1 (d1 (i1 x1) x2))))
  have e385 : ∀ (x0 x1 x2 : M), (i1 (d1 (i1 x0) x1)) = x2 := fun x0 x1 x2 => (((e310 (op x2 x2) x0 x1).symm : (i1 (d1 (i1 x0) x1)) = (i1 (op x2 x2))).trans ((e6 x2) : (i1 (op x2 x2)) = x2))
  intro ua ub
  exact (e385 ua ua ua).symm.trans (e385 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x0) (op x1 (op x1 (op (op x2 x1) x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
