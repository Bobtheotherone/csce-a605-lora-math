import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 (op x0 x1)) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 (op x0 x1)) (op x2 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 (op x1 x0)) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op x1 (op x1 x0)) (op x2 x0))))) = x1)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op c910 (op c910 (op (op c900 (op c900 c910)) (op c900 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op h (op c900 c910)))))) s2_4) : (op c910 (op c910 (op c910 (op (op c900 (op c900 c910)) (op c900 c910))))) = (op c910 (op c910 (op c910 (op (op c901 (op c901 c910)) (op c900 c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op c910 (op c910 (op (op c901 (op c901 c910)) (op c900 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 (op (op x1 (op x1 x0)) (op x2 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op x0 (op (op x1 (op x1 x0)) (op x2 x0))))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  have e26 : ∀ (x0 x2 x3 : M), (op x0 (op x0 (op (op (op x0 x3) (op (op x0 x3) x0)) (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op x0 (op (op h (op h x0)) (op x2 x0)))), (e6 x0 h x2)⟩) (op x0 (op x0 (op (op (op x0 x3) (op (op x0 x3) x0)) (op x2 x0)))) x3 (e6 x0 (op x0 x3) x2)
  obtain ⟨d1, e27⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x1 (op (op x0 (op x0 x1)) (op x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x1 (op (op x0 (op x0 x1)) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e27 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x0 (op (op x1 (op x1 x0)) (op x1 x0)))))).trans ((e6 x0 x1 x1) : (op x0 (op x0 (op x0 (op (op x1 (op x1 x0)) (op x1 x0))))) = x1))
  have e30 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e27 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op x0 (op (op (op x0 x1) (op (op x0 x1) x0)) (op (op x0 x1) x0))))).trans ((e26 x0 (op x0 x1) x1) : (op x0 (op x0 (op (op (op x0 x1) (op (op x0 x1) x0)) (op (op x0 x1) x0)))) = x1))
  have e38 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x0 (op x0 x3))) (op (op x0 (op x0 (op x0 x3))) x0)) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op x0 h)))) (fun (h : M) => ⟨(op (op h (op h x0)) (op x2 x0)), (e6 x0 h x2)⟩) (op (op (op x0 (op x0 (op x0 x3))) (op (op x0 (op x0 (op x0 x3))) x0)) (op x2 x0)) x3 (e6 x0 (op x0 (op x0 (op x0 x3))) x2)
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op x0 x1)) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 x1)) (op x0 x1)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (op x0 x1)) = (d3 x0 x1) := fun x0 x1 => ((e39 x0 x1).symm : (op (op x0 (op x0 x1)) (op x0 x1)) = (d3 x0 x1))
  have e42 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 => (((e39 (op x0 (op x0 (op x0 x1))) x0) : (d3 (op x0 (op x0 (op x0 x1))) x0) = (op (op (op x0 (op x0 (op x0 x1))) (op (op x0 (op x0 (op x0 x1))) x0)) (op (op x0 (op x0 (op x0 x1))) x0))).trans ((e38 x0 (op x0 (op x0 (op x0 x1))) x1) : (op (op (op x0 (op x0 (op x0 x1))) (op (op x0 (op x0 (op x0 x1))) x0)) (op (op x0 (op x0 (op x0 x1))) x0)) = x1))
  have e56 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (d1 x1 x0))) (e29 x0 x1).symm) : (i1 (op x0 x1) (d1 x1 x0)) = (i1 (op x0 (op x0 (d1 x1 x0))) (d1 x1 x0))).trans ((e8 x0 (d1 x1 x0)) : (i1 (op x0 (op x0 (d1 x1 x0))) (d1 x1 x0)) = x0))
  have e61 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = (d1 x0 (i1 x0 x1)) := fun x0 x1 => (((e30 (i1 x0 x1) (op (i1 x0 x1) x1)).symm : (op (i1 x0 x1) x1) = (d1 (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e7 x0 x1)) : (d1 (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1)) = (d1 x0 (i1 x0 x1))))
  obtain ⟨d4, e98⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e99 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d4 x1 x0) := fun x0 x1 => ((e98 x1 x0).symm : (op x0 (op x0 (op x0 x1))) = (d4 x1 x0))
  have e105 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (op x2 x1)) = (d3 x0 x1) := fun x0 x1 x2 => (((e42 x1 (op (op x0 (op x0 x1)) (op x2 x1))).symm : (op (op x0 (op x0 x1)) (op x2 x1)) = (d3 (op x1 (op x1 (op x1 (op (op x0 (op x0 x1)) (op x2 x1))))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e6 x1 x0 x2)) : (d3 (op x1 (op x1 (op x1 (op (op x0 (op x0 x1)) (op x2 x1))))) x1) = (d3 x0 x1)))
  have e124 : ∀ (x0 x1 : M), (i1 (d4 x0 x1) (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op x1 x0))) (e99 x1 x0).symm) : (i1 (d4 x0 x1) (op x1 x0)) = (i1 (op x1 (op x1 (op x1 x0))) (op x1 x0))).trans ((e8 x1 (op x1 x0)) : (i1 (op x1 (op x1 (op x1 x0))) (op x1 x0)) = x1))
  have e131 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d4 (d1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e29 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op x0 (d1 x1 x0))))).trans ((e99 x0 (d1 x1 x0)) : (op x0 (op x0 (op x0 (d1 x1 x0)))) = (d4 (d1 x1 x0) x0)))
  have e146 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d3 x0 (d1 x1 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 x1) h)) (e29 x0 x1).symm) : (op (op x0 x1) x1) = (op (op x0 x1) (op x0 (d1 x1 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op x0 (d1 x1 x0)))) (e29 x0 x1).symm) : (op (op x0 x1) (op x0 (d1 x1 x0))) = (op (op x0 (op x0 (d1 x1 x0))) (op x0 (d1 x1 x0))))).trans ((e40 x0 (d1 x1 x0)) : (op (op x0 (op x0 (d1 x1 x0))) (op x0 (d1 x1 x0))) = (d3 x0 (d1 x1 x0))))
  have e200 : ∀ (x0 x1 : M), (i1 (d4 (d1 x0 x1) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d4 (d1 x0 x1) x1) h)) (e29 x1 x0).symm) : (i1 (d4 (d1 x0 x1) x1) x0) = (i1 (d4 (d1 x0 x1) x1) (op x1 (d1 x0 x1)))).trans ((e124 (d1 x0 x1) x1) : (i1 (d4 (d1 x0 x1) x1) (op x1 (d1 x0 x1))) = x1))
  have e212 : ∀ (x0 x2 : M), (d4 (d1 x0 (i1 x2 x0)) (i1 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h x0)) (fun (h : M) => ⟨(d4 (d1 x0 h) h), (e200 x0 h)⟩) (d4 (d1 x0 (i1 x2 x0)) (i1 x2 x0)) x2 (e200 x0 (i1 x2 x0))
  have e213 : ∀ (x0 x1 : M), (d4 (d1 x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e212 x0 x1) : (d4 (d1 x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
  have e242 : ∀ (x0 x1 : M), (d1 (d3 x0 (d1 x1 x0)) (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e146 x0 x1).symm) : (d1 (d3 x0 (d1 x1 x0)) (op x0 x1)) = (d1 (op (op x0 x1) x1) (op x0 x1))).trans ((e30 (op x0 x1) x1) : (d1 (op (op x0 x1) x1) (op x0 x1)) = x1))
  have e358 : ∀ (x0 x1 x2 : M), (op (d4 (d1 x0 x1) x1) (op x2 x0)) = (d3 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x2 x0))) (e131 x1 x0).symm) : (op (d4 (d1 x0 x1) x1) (op x2 x0)) = (op (op x1 (op x1 x0)) (op x2 x0))).trans ((e105 x1 x0 x2) : (op (op x1 (op x1 x0)) (op x2 x0)) = (d3 x1 x0)))
  have e370 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d3 (i1 x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e213 x2 x0).symm) : (op x0 (op x1 x2)) = (op (d4 (d1 x2 (i1 x0 x2)) (i1 x0 x2)) (op x1 x2))).trans ((e358 x2 (i1 x0 x2) x1) : (op (d4 (d1 x2 (i1 x0 x2)) (i1 x0 x2)) (op x1 x2)) = (d3 (i1 x0 x2) x2)))
  have e392 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d3 (i1 x2 x1) x1) x2) := fun x0 x1 x2 => (((e30 x2 (op x0 x1)).symm : (op x0 x1) = (d1 (op x2 (op x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e370 x2 x0 x1)) : (d1 (op x2 (op x0 x1)) x2) = (d1 (d3 (i1 x2 x1) x1) x2)))
  have e428 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 x2)) = x1 := fun x0 x1 x2 => ((((e392 x0 (d1 x1 x2) (op x2 x1)) : (op x0 (d1 x1 x2)) = (d1 (d3 (i1 (op x2 x1) (d1 x1 x2)) (d1 x1 x2)) (op x2 x1))).trans ((congrArg (fun (h : M) => (d1 (d3 h (d1 x1 x2)) (op x2 x1))) (e56 x2 x1)) : (d1 (d3 (i1 (op x2 x1) (d1 x1 x2)) (d1 x1 x2)) (op x2 x1)) = (d1 (d3 x2 (d1 x1 x2)) (op x2 x1)))).trans ((e242 x2 x1) : (d1 (d3 x2 (d1 x1 x2)) (op x2 x1)) = x1))
  have e472 : ∀ (x0 x1 x2 : M), (d3 (i1 x0 x1) x1) = x2 := fun x0 x1 x2 => ((((e370 x0 (i1 x2 x1) x1).symm : (d3 (i1 x0 x1) x1) = (op x0 (op (i1 x2 x1) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e61 x2 x1)) : (op x0 (op (i1 x2 x1) x1)) = (op x0 (d1 x2 (i1 x2 x1))))).trans ((e428 x0 x2 (i1 x2 x1)) : (op x0 (d1 x2 (i1 x2 x1))) = x2))
  intro ua ub
  exact (e472 ua ua ua).symm.trans (e472 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 (op x0 x1)) (op x2 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
