import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op x2 x0)) (op x1 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op x2 x0)) (op x1 (op x1 x1))))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0))))) = x1)
    have s2_4 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 c900) (op c900 (op (op c900 (op c900 c900)) (op c900 (op c900 c900)))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op c900 (op h (op c900 (op c900 c900)))))) s2_4) : (op (op c900 c900) (op c900 (op (op c900 (op c900 c900)) (op c900 (op c900 c900))))) = (op (op c900 c900) (op c900 (op (op c901 (op c901 c901)) (op c900 (op c900 c900))))))).trans ((s2_3 c900 c901 c901) : (op (op c900 c900) (op c900 (op (op c901 (op c901 c901)) (op c900 (op c900 c900))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (op (i1 x1) (i1 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 (op x0 x0))) = x0 := fun x0 => j2 (i1 (op x0 (op x0 x0))) x0 (e2 (op x0 (op x0 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0))))) = x1)
  have e8 : ∀ (x0 : M), (i1 (op x0 (op x0 x0))) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 (op x0 x0))) = x0)
  have e11 : ∀ (x1 : M), (op (i1 x1) (op (i1 x1) (i1 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(op h (op h h)), (e8 h)⟩) (op (i1 x1) (op (i1 x1) (i1 x1))) x1 (e8 (i1 x1))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e13 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e12 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e14 : ∀ (x0 : M), (i1 (d1 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e12 x0)) : (i1 (d1 x0)) = (i1 (op x0 (op x0 x0)))).trans ((e8 x0) : (i1 (op x0 (op x0 x0))) = x0))
  have e15 : ∀ (x0 : M), (d1 (i1 x0)) = x0 := fun x0 => (((e12 (i1 x0)) : (d1 (i1 x0)) = (op (i1 x0) (op (i1 x0) (i1 x0)))).trans ((e11 x0) : (op (i1 x0) (op (i1 x0) (i1 x0))) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (d1 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) h)))) (e13 x0).symm) : (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (d1 x0)))) = (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0)))))).trans ((e6 x0 x1 x2) : (op (op x0 x0) (op x0 (op (op x1 (op x2 x1)) (op x0 (op x0 x0))))) = x1))
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op x0 (op x0 x0)) (d1 x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 (op x0 x0)) (d1 x1))), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e26 x1 x0)) : (op (op x0 x0) (d2 x1 x0)) = (op (op x0 x0) (op x0 (op (op x1 (op x1 x1)) (d1 x0))))).trans ((e24 x0 x1 x1) : (op (op x0 x0) (op x0 (op (op x1 (op x1 x1)) (d1 x0)))) = x1))
  have e31 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) (op x0 x3)) (op x2 (op (op x0 x0) (op x0 x3)))) (d1 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op x0 h))) (fun (h : M) => ⟨(op (op h (op x2 h)) (d1 x0)), (e24 x0 h x2)⟩) (op (op (op (op x0 x0) (op x0 x3)) (op x2 (op (op x0 x0) (op x0 x3)))) (d1 x0)) x3 (e24 x0 (op (op x0 x0) (op x0 x3)) x2)
  obtain ⟨d3, e32⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op x0 x0)) (d1 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x0)) (d1 x1)), fun x0 x1 => rfl⟩
  have e33 : ∀ (x0 x1 : M), (op (d1 x0) (d1 x1)) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1))) (e13 x0).symm) : (op (d1 x0) (d1 x1)) = (op (op x0 (op x0 x0)) (d1 x1))).trans ((e32 x0 x1).symm : (op (op x0 (op x0 x0)) (d1 x1)) = (d3 x0 x1)))
  have e35 : ∀ (x0 x1 : M), (d3 (op (op x0 x0) (op x0 x1)) x0) = x1 := fun x0 x1 => (((e32 (op (op x0 x0) (op x0 x1)) x0) : (d3 (op (op x0 x0) (op x0 x1)) x0) = (op (op (op (op x0 x0) (op x0 x1)) (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1)))) (d1 x0))).trans ((e31 x0 (op (op x0 x0) (op x0 x1)) x1) : (op (op (op (op x0 x0) (op x0 x1)) (op (op (op x0 x0) (op x0 x1)) (op (op x0 x0) (op x0 x1)))) (d1 x0)) = x1))
  have e52 : ∀ (x0 x1 : M), (op x0 (d1 x1)) = (d3 (i1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 x1))) (e15 x0).symm) : (op x0 (d1 x1)) = (op (d1 (i1 x0)) (d1 x1))).trans ((e33 (i1 x0) x1) : (op (d1 (i1 x0)) (d1 x1)) = (d3 (i1 x0) x1)))
  have e68 : ∀ (x0 x2 : M), (op (op x0 x0) (op x0 (d3 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op x0 h)), (e35 x0 h)⟩) (op (op x0 x0) (op x0 (d3 x2 x0))) x2 (e35 x0 (d3 x2 x0))
  obtain ⟨d4, e69⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e71 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e69 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op x1 x1) (op x1 x0)) x1)).trans ((e35 x1 x0) : (d3 (op (op x1 x1) (op x1 x0)) x1) = x0))
  have e72 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e69 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op x1 x1) (op x1 (d3 x0 x1)))).trans ((e68 x1 x0) : (op (op x1 x1) (op x1 (d3 x0 x1))) = x0))
  have e75 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (d1 x2)) = (d3 x0 x2) := fun x0 x1 x2 => (((e35 x2 (op (op x0 (op x1 x0)) (d1 x2))).symm : (op (op x0 (op x1 x0)) (d1 x2)) = (d3 (op (op x2 x2) (op x2 (op (op x0 (op x1 x0)) (d1 x2)))) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e24 x2 x0 x1)) : (d3 (op (op x2 x2) (op x2 (op (op x0 (op x1 x0)) (d1 x2)))) x2) = (d3 x0 x2)))
  have e103 : ∀ (x0 x1 : M), (d3 (i1 x0) (i1 x1)) = (op x0 x1) := fun x0 x1 => (((e52 x0 (i1 x1)).symm : (d3 (i1 x0) (i1 x1)) = (op x0 (d1 (i1 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e15 x1)) : (op x0 (d1 (i1 x1))) = (op x0 x1)))
  obtain ⟨d5, e162⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x0 (d3 x1 (i1 x0))) := ⟨fun x0 x1 => (op x0 (d3 x1 (i1 x0))), fun x0 x1 => rfl⟩
  have e163 : ∀ (x0 x1 : M), (op x0 (d3 x1 (i1 x0))) = (d5 x0 x1) := fun x0 x1 => ((e162 x0 x1).symm : (op x0 (d3 x1 (i1 x0))) = (d5 x0 x1))
  have e178 : ∀ (x0 x1 : M), (d5 x0 (d4 x1 (i1 x0))) = (op x0 x1) := fun x0 x1 => (((e163 x0 (d4 x1 (i1 x0))).symm : (d5 x0 (d4 x1 (i1 x0))) = (op x0 (d3 (d4 x1 (i1 x0)) (i1 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e71 x1 (i1 x0))) : (op x0 (d3 (d4 x1 (i1 x0)) (i1 x0))) = (op x0 x1)))
  have e180 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d5 x0 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e103 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (d3 (i1 x1) (i1 x0)))).trans ((e163 x0 (i1 x1)) : (op x0 (d3 (i1 x1) (i1 x0))) = (d5 x0 (i1 x1))))
  have e282 : ∀ (x0 x1 x2 : M), (d3 (i1 (d5 x0 (i1 x1))) x2) = (d3 x0 x2) := fun x0 x1 x2 => ((((e52 (d5 x0 (i1 x1)) x2).symm : (d3 (i1 (d5 x0 (i1 x1))) x2) = (op (d5 x0 (i1 x1)) (d1 x2))).trans ((congrArg (fun (h : M) => (op h (d1 x2))) (e180 x0 x1).symm) : (op (d5 x0 (i1 x1)) (d1 x2)) = (op (op x0 (op x1 x0)) (d1 x2)))).trans ((e75 x0 x1 x2) : (op (op x0 (op x1 x0)) (d1 x2)) = (d3 x0 x2)))
  have e284 : ∀ (x0 x1 : M), (i1 (d5 x0 (i1 x1))) = x0 := fun x0 x1 => ((((e72 (i1 (d5 x0 (i1 x1))) x0).symm : (i1 (d5 x0 (i1 x1))) = (d4 (d3 (i1 (d5 x0 (i1 x1))) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e282 x0 x1 x0)) : (d4 (d3 (i1 (d5 x0 (i1 x1))) x0) x0) = (d4 (d3 x0 x0) x0))).trans ((e72 x0 x0) : (d4 (d3 x0 x0) x0) = x0))
  have e299 : ∀ (x0 x1 : M), (i1 (d5 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d5 x0 h))) (e14 x1).symm) : (i1 (d5 x0 x1)) = (i1 (d5 x0 (i1 (d1 x1))))).trans ((e284 x0 (d1 x1)) : (i1 (d5 x0 (i1 (d1 x1)))) = x0))
  have e330 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e178 x0 x1).symm) : (i1 (op x0 x1)) = (i1 (d5 x0 (d4 x1 (i1 x0))))).trans ((e299 x0 (d4 x1 (i1 x0))) : (i1 (d5 x0 (d4 x1 (i1 x0)))) = x0))
  have e340 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x0) := fun x0 x1 => (((e15 (op x0 x1)).symm : (op x0 x1) = (d1 (i1 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h)) (e330 x0 x1)) : (d1 (i1 (op x0 x1))) = (d1 x0)))
  have e341 : ∀ (x0 x1 : M), (i1 x0) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e28 x1 x0).symm) : (i1 x0) = (i1 (op (op x1 x1) (d2 x0 x1)))).trans ((e330 (op x1 x1) (d2 x0 x1)) : (i1 (op (op x1 x1) (d2 x0 x1))) = (op x1 x1)))
  have e364 : ∀ (x0 x1 : M), (d1 x0) = (i1 x1) := fun x0 x1 => (((e340 x0 x0).symm : (d1 x0) = (op x0 x0)).trans ((e341 x1 x0).symm : (op x0 x0) = (i1 x1)))
  have e365 : ∀ (x0 x1 : M), (d1 x0) = x1 := fun x0 x1 => (((e364 x0 (d1 x1)) : (d1 x0) = (i1 (d1 x1))).trans ((e14 x1) : (i1 (d1 x1)) = x1))
  intro ua ub
  exact (e365 ua ua).symm.trans (e365 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op x0 (op x2 x0)) (op x1 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
