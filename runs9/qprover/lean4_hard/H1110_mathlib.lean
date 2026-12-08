import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x1) (op x1 x1)) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x1) (op x1 x1)) (op x0 x0)) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op x2 x2)) x0))) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op (op (op c900 c900) (op c900 c900)) (op c900 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op (op c900 c900) (op c900 c900)) h) c900)))) s2_4) : (op c900 (op c900 (op (op (op (op c900 c900) (op c900 c900)) (op c900 c900)) c900))) = (op c900 (op c900 (op (op (op (op c900 c900) (op c900 c900)) (op c901 c901)) c900))))).trans ((s2_3 c900 c900 c901) : (op c900 (op c900 (op (op (op (op c900 c900) (op c900 c900)) (op c901 c901)) c900))) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op x2 x2)) x0))) = x2)
  have e5 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 x1 x3 : M), (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op (op x0 x3) (op x0 x3))) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op (op x1 x0) (op x0 x0)) (op h h)) x0)), (e4 x0 x1 h)⟩) (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op (op x0 x3) (op x0 x3))) x0)) x3 (e4 x0 x1 (op x0 x3))
  obtain ⟨d1, e9⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op (op x0 x1) (op x1 x1)) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op (op x0 x1) (op x1 x1)) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e9 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op x1 x1)) x0)))).trans ((e4 x0 x1 x1) : (op x0 (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op x1 x1)) x0))) = x1))
  have e12 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e9 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op (op x0 x1) x0) (op x0 x0)) (op (op x0 x1) (op x0 x1))) x0))).trans ((e8 x0 (op x0 x1) x1) : (op x0 (op (op (op (op (op x0 x1) x0) (op x0 x0)) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e20 : ∀ (x0 x1 x3 : M), (op (op (op x1 x0) (op x0 x0)) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op (op (op x1 x0) (op x0 x0)) (op h h)), (e4 x0 x1 h)⟩) (op (op (op x1 x0) (op x0 x0)) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) x3 (e4 x0 x1 (op x0 (op x0 (op x3 x0))))
  obtain ⟨d3, e21⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x0 x1) (op x1 x1)) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x0 x1) (op x1 x1)) (op x0 x0)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1 x0) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e21 x1 x0)) : (op x0 (op x0 (op (d3 x1 x0) x0))) = (op x0 (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op x1 x1)) x0)))).trans ((e4 x0 x1 x1) : (op x0 (op x0 (op (op (op (op x1 x0) (op x0 x0)) (op x1 x1)) x0))) = x1))
  have e24 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0))) x0) = x1 := fun x0 x1 => (((e21 (op x0 (op x0 (op x1 x0))) x0) : (d3 (op x0 (op x0 (op x1 x0))) x0) = (op (op (op (op x0 (op x0 (op x1 x0))) x0) (op x0 x0)) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))).trans ((e20 x0 (op x0 (op x0 (op x1 x0))) x1) : (op (op (op (op x0 (op x0 (op x1 x0))) x0) (op x0 x0)) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) = x1))
  have e49 : ∀ (x0 x2 : M), (op (d3 (op x0 (op x0 x2)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d3 h x0) x0), (e23 x0 h)⟩) (op (d3 (op x0 (op x0 x2)) x0) x0) x2 (e23 x0 (op x0 (op x0 x2)))
  have e50 : ∀ (x0 x1 : M), (op (d3 (op x0 (op x0 x1)) x0) x0) = x1 := fun x0 x1 => ((e49 x0 x1) : (op (d3 (op x0 (op x0 x1)) x0) x0) = x1)
  have e55 : ∀ (x0 x2 : M), (op x0 (op x0 (op (d3 x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op x0 (op x0 (op h x0))), (e24 x0 h)⟩) (op x0 (op x0 (op (d3 x2 x0) x0))) x2 (e24 x0 (d3 x2 x0))
  obtain ⟨d4, e56⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e59 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e56 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op x1 (op x1 (op (d3 x0 x1) x1)))).trans ((e55 x1 x0) : (op x1 (op x1 (op (d3 x0 x1) x1))) = x0))
  have e61 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x1 x1)) (op x2 x2)) = (d3 x2 x1) := fun x0 x1 x2 => (((e24 x1 (op (op (op x0 x1) (op x1 x1)) (op x2 x2))).symm : (op (op (op x0 x1) (op x1 x1)) (op x2 x2)) = (d3 (op x1 (op x1 (op (op (op (op x0 x1) (op x1 x1)) (op x2 x2)) x1))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e4 x1 x0 x2)) : (d3 (op x1 (op x1 (op (op (op (op x0 x1) (op x1 x1)) (op x2 x2)) x1))) x1) = (d3 x2 x1)))
  have e88 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 (op x1 x0)) x1))) (e50 x1 x0).symm) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1))).trans ((e12 (d3 (op x1 (op x1 x0)) x1) x1) : (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1)) = x1))
  obtain ⟨d5, e133⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (d3 (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e135 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e133 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op x1 (op x1 x0)) x1))).trans ((e88 x0 x1) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e142 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e135 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d1 x1 (d5 x0 x1)))).trans ((e11 (d5 x0 x1) x1) : (op (d5 x0 x1) (d1 x1 (d5 x0 x1))) = x1))
  have e276 : ∀ (x0 x1 : M), (op (op x0 x0) (op x1 x1)) = (d3 x1 (i1 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 h) (op x1 x1))) (e5 x0).symm) : (op (op x0 x0) (op x1 x1)) = (op (op x0 (op (i1 x0) (i1 x0))) (op x1 x1))).trans ((congrArg (fun (h : M) => (op (op h (op (i1 x0) (i1 x0))) (op x1 x1))) (e5 x0).symm) : (op (op x0 (op (i1 x0) (i1 x0))) (op x1 x1)) = (op (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) (op x1 x1)))).trans ((e61 (i1 x0) (i1 x0) x1) : (op (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) (op x1 x1)) = (d3 x1 (i1 x0))))
  have e287 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op x2 x2)) = (d3 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (op x1 x1)) (op x2 x2))) (e142 x1 x0).symm) : (op (op x0 (op x1 x1)) (op x2 x2)) = (op (op (op (d5 x1 x0) x1) (op x1 x1)) (op x2 x2))).trans ((e61 (d5 x1 x0) x1 x2) : (op (op (op (d5 x1 x0) x1) (op x1 x1)) (op x2 x2)) = (d3 x2 x1)))
  have e303 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x1 (i1 (i1 x0))) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e5 x0).symm) : (op x0 (op x1 x1)) = (op (op (i1 x0) (i1 x0)) (op x1 x1))).trans ((e276 (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (op x1 x1)) = (d3 x1 (i1 (i1 x0)))))
  have e335 : ∀ (x0 x1 : M), (d3 (i1 x0) (i1 (i1 x1))) = (op x1 x0) := fun x0 x1 => (((e303 x1 (i1 x0)).symm : (d3 (i1 x0) (i1 (i1 x1))) = (op x1 (op (i1 x0) (i1 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e5 x0)) : (op x1 (op (i1 x0) (i1 x0))) = (op x1 x0)))
  have e349 : ∀ (x0 x1 : M), (d4 (op x0 x1) (i1 (i1 x0))) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (i1 (i1 x0)))) (e335 x1 x0).symm) : (d4 (op x0 x1) (i1 (i1 x0))) = (d4 (d3 (i1 x1) (i1 (i1 x0))) (i1 (i1 x0)))).trans ((e59 (i1 x1) (i1 (i1 x0))) : (d4 (d3 (i1 x1) (i1 (i1 x0))) (i1 (i1 x0))) = (i1 x1)))
  have e356 : ∀ (x0 x1 : M), (d4 x0 (i1 (i1 x1))) = (i1 (d1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (i1 (i1 x1)))) (e11 x1 x0).symm) : (d4 x0 (i1 (i1 x1))) = (d4 (op x1 (d1 x0 x1)) (i1 (i1 x1)))).trans ((e349 x1 (d1 x0 x1)) : (d4 (op x1 (d1 x0 x1)) (i1 (i1 x1))) = (i1 (d1 x0 x1))))
  have e370 : ∀ (x0 x1 : M), (i1 (d1 (d3 x0 (i1 (i1 x1))) x1)) = x0 := fun x0 x1 => (((e356 (d3 x0 (i1 (i1 x1))) x1).symm : (i1 (d1 (d3 x0 (i1 (i1 x1))) x1)) = (d4 (d3 x0 (i1 (i1 x1))) (i1 (i1 x1)))).trans ((e59 x0 (i1 (i1 x1))) : (d4 (d3 x0 (i1 (i1 x1))) (i1 (i1 x1))) = x0))
  obtain ⟨d6, e384⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (d1 (d3 x0 (i1 (i1 x0))) x0) := ⟨fun x0 => (d1 (d3 x0 (i1 (i1 x0))) x0), fun x0 => rfl⟩
  have e386 : ∀ (x0 : M), (i1 (d6 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e384 x0)) : (i1 (d6 x0)) = (i1 (d1 (d3 x0 (i1 (i1 x0))) x0))).trans ((e370 x0 x0) : (i1 (d1 (d3 x0 (i1 (i1 x0))) x0)) = x0))
  have e406 : ∀ (x0 : M), (op x0 x0) = (d6 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 h)) (e386 x0).symm) : (op x0 x0) = (op x0 (i1 (d6 x0)))).trans ((congrArg (fun (h : M) => (op h (i1 (d6 x0)))) (e386 x0).symm) : (op x0 (i1 (d6 x0))) = (op (i1 (d6 x0)) (i1 (d6 x0))))).trans ((e5 (d6 x0)) : (op (i1 (d6 x0)) (i1 (d6 x0))) = (d6 x0)))
  have e648 : ∀ (x0 x1 x2 : M), (op (op x0 (d6 x1)) (d6 x2)) = (d3 x2 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 (d6 x1)) h)) (e406 x2).symm) : (op (op x0 (d6 x1)) (d6 x2)) = (op (op x0 (d6 x1)) (op x2 x2))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op x2 x2))) (e406 x1).symm) : (op (op x0 (d6 x1)) (op x2 x2)) = (op (op x0 (op x1 x1)) (op x2 x2)))).trans ((e287 x0 x1 x2) : (op (op x0 (op x1 x1)) (op x2 x2)) = (d3 x2 x1)))
  have e653 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (op x2 (d6 x0)) := fun x0 x1 x2 => (((e648 (d5 (d6 x1) x2) x1 x0).symm : (d3 x0 x1) = (op (op (d5 (d6 x1) x2) (d6 x1)) (d6 x0))).trans ((congrArg (fun (h : M) => (op h (d6 x0))) (e142 (d6 x1) x2)) : (op (op (d5 (d6 x1) x2) (d6 x1)) (d6 x0)) = (op x2 (d6 x0))))
  have e675 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((e653 x0 x1 (d5 (d6 x0) x2)) : (d3 x0 x1) = (op (d5 (d6 x0) x2) (d6 x0))).trans ((e142 (d6 x0) x2) : (op (d5 (d6 x0) x2) (d6 x0)) = x2))
  intro ua ub
  exact (e675 ua ua ua).symm.trans (e675 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x1) (op x1 x1)) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
