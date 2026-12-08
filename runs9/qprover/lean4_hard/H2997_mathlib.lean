import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op x2 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op x2 (op x1 x1))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 (op x0 x0))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c910 c910) (op (op c900 c910) (op c900 (op c910 c910)))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 c910) (op h (op c900 (op c910 c910)))))) s2_4) : (op c910 (op (op c910 c910) (op (op c900 c910) (op c900 (op c910 c910))))) = (op c910 (op (op c910 c910) (op (op c901 c910) (op c900 (op c910 c910))))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c910 c910) (op (op c901 c910) (op c900 (op c910 c910))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 x1) x1) x0 (e2 x1 (op x0 x1))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 (op x0 x0))))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 x0) (op x2 (op x0 x0))))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 x1) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 x1) x1) = x0)
  have e295 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op x0 x3) x0) (op x2 (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 x0) (op (op h x0) (op x2 (op x0 x0)))), (e8 x0 h x2)⟩) (op (op x0 x0) (op (op (op x0 x3) x0) (op x2 (op x0 x0)))) x3 (e8 x0 (op x0 x3) x2)
  have e300 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x0 x1) x0) (op x2 (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e295 x0 x2 x1) : (op (op x0 x0) (op (op (op x0 x1) x0) (op x2 (op x0 x0)))) = x1)
  have e301 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op (op x0 x0) x3)) x0) (op x2 (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 x0) h))) (fun (h : M) => ⟨(op (op h x0) (op x2 (op x0 x0))), (e8 x0 h x2)⟩) (op (op (op x0 (op (op x0 x0) x3)) x0) (op x2 (op x0 x0))) x3 (e8 x0 (op x0 (op (op x0 x0) x3)) x2)
  obtain ⟨d2, e302⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 x1) (op x0 (op x1 x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 (op x1 x1))), fun x0 x1 => rfl⟩
  have e304 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) h))) (e302 x1 x0)) : (op x0 (op (op x0 x0) (d2 x1 x0))) = (op x0 (op (op x0 x0) (op (op x1 x0) (op x1 (op x0 x0)))))).trans ((e8 x0 x1 x1) : (op x0 (op (op x0 x0) (op (op x1 x0) (op x1 (op x0 x0))))) = x1))
  have e305 : ∀ (x0 x1 : M), (d2 (op x0 (op (op x0 x0) x1)) x0) = x1 := fun x0 x1 => (((e302 (op x0 (op (op x0 x0) x1)) x0) : (d2 (op x0 (op (op x0 x0) x1)) x0) = (op (op (op x0 (op (op x0 x0) x1)) x0) (op (op x0 (op (op x0 x0) x1)) (op x0 x0)))).trans ((e301 x0 (op x0 (op (op x0 x0) x1)) x1) : (op (op (op x0 (op (op x0 x0) x1)) x0) (op (op x0 (op (op x0 x0) x1)) (op x0 x0))) = x1))
  have e355 : ∀ (x0 x1 : M), (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op x1 x1) (d2 x0 x1)))) (e304 x1 x0).symm) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = (i1 (op x1 (op (op x1 x1) (d2 x0 x1))) (op (op x1 x1) (d2 x0 x1)))).trans ((e10 x1 (op (op x1 x1) (d2 x0 x1))) : (i1 (op x1 (op (op x1 x1) (d2 x0 x1))) (op (op x1 x1) (d2 x0 x1))) = x1))
  obtain ⟨d3, e372⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x1 (op (op x1 x1) x0)) := ⟨fun x0 x1 => (op x1 (op (op x1 x1) x0)), fun x0 x1 => rfl⟩
  have e374 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e372 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op x1 (op (op x1 x1) x0)) x1)).trans ((e305 x1 x0) : (d2 (op x1 (op (op x1 x1) x0)) x1) = x0))
  have e497 : ∀ (x0 x2 : M), (op (op (i1 x0 x2) (i1 x0 x2)) (d2 x0 (i1 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(op (op h h) (d2 x0 h)), (e355 x0 h)⟩) (op (op (i1 x0 x2) (i1 x0 x2)) (d2 x0 (i1 x0 x2))) x2 (e355 x0 (i1 x0 x2))
  obtain ⟨d4, e498⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x0) (d2 x1 x0)) := ⟨fun x0 x1 => (op (op x0 x0) (d2 x1 x0)), fun x0 x1 => rfl⟩
  have e499 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = (d4 x0 x1) := fun x0 x1 => ((e498 x0 x1).symm : (op (op x0 x0) (d2 x1 x0)) = (d4 x0 x1))
  have e500 : ∀ (x0 x1 : M), (i1 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 x0 h)) (e498 x1 x0)) : (i1 x0 (d4 x1 x0)) = (i1 x0 (op (op x1 x1) (d2 x0 x1)))).trans ((e355 x0 x1) : (i1 x0 (op (op x1 x1) (d2 x0 x1))) = x1))
  have e501 : ∀ (x0 x1 : M), (d4 (i1 x0 x1) x0) = x1 := fun x0 x1 => (((e498 (i1 x0 x1) x0) : (d4 (i1 x0 x1) x0) = (op (op (i1 x0 x1) (i1 x0 x1)) (d2 x0 (i1 x0 x1)))).trans ((e497 x0 x1) : (op (op (i1 x0 x1) (i1 x0 x1)) (d2 x0 (i1 x0 x1))) = x1))
  have e506 : ∀ (x0 x1 : M), (op x0 (d4 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d4 x0 x1))) (e500 x1 x0).symm) : (op x0 (d4 x0 x1)) = (op (i1 x1 (d4 x0 x1)) (d4 x0 x1))).trans ((e9 x1 (d4 x0 x1)) : (op (i1 x1 (d4 x0 x1)) (d4 x0 x1)) = x1))
  have e538 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d4 x0 (d3 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e374 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d2 (d3 x1 x0) x0))).trans ((e499 x0 (d3 x1 x0)) : (op (op x0 x0) (d2 (d3 x1 x0) x0)) = (d4 x0 (d3 x1 x0))))
  have e648 : ∀ (x0 x1 x2 : M), (d4 x0 (d3 (op (op (op x0 x1) x0) (op x2 (op x0 x0))) x0)) = x1 := fun x0 x1 x2 => (((e538 x0 (op (op (op x0 x1) x0) (op x2 (op x0 x0)))).symm : (d4 x0 (d3 (op (op (op x0 x1) x0) (op x2 (op x0 x0))) x0)) = (op (op x0 x0) (op (op (op x0 x1) x0) (op x2 (op x0 x0))))).trans ((e300 x0 x1 x2) : (op (op x0 x0) (op (op (op x0 x1) x0) (op x2 (op x0 x0)))) = x1))
  have e649 : ∀ (x0 x2 x3 : M), (d3 (op (op (op x0 (d4 x0 x3)) x0) (op x2 (op x0 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d3 (op (op (op x0 h) x0) (op x2 (op x0 x0))) x0), (e648 x0 h x2)⟩) (d3 (op (op (op x0 (d4 x0 x3)) x0) (op x2 (op x0 x0))) x0) x3 (e648 x0 (d4 x0 x3) x2)
  obtain ⟨d5, e650⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op (op x1 x0) x1) (op x0 (op x1 x1))) x1) := ⟨fun x0 x1 => (d3 (op (op (op x1 x0) x1) (op x0 (op x1 x1))) x1), fun x0 x1 => rfl⟩
  have e652 : ∀ (x0 x1 : M), (d4 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e650 x1 x0)) : (d4 x0 (d5 x1 x0)) = (d4 x0 (d3 (op (op (op x0 x1) x0) (op x1 (op x0 x0))) x0))).trans ((e648 x0 x1 x1) : (d4 x0 (d3 (op (op (op x0 x1) x0) (op x1 (op x0 x0))) x0)) = x1))
  have e653 : ∀ (x0 x1 : M), (d5 (d4 x0 x1) x0) = x1 := fun x0 x1 => (((e650 (d4 x0 x1) x0) : (d5 (d4 x0 x1) x0) = (d3 (op (op (op x0 (d4 x0 x1)) x0) (op (d4 x0 x1) (op x0 x0))) x0)).trans ((e649 x0 (d4 x0 x1) x1) : (d3 (op (op (op x0 (d4 x0 x1)) x0) (op (d4 x0 x1) (op x0 x0))) x0) = x1))
  have e654 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) (op x2 (op x1 x1))) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op (op h x1) (op x2 (op x1 x1))) x1)) (e506 x1 x0).symm) : (d3 (op (op x0 x1) (op x2 (op x1 x1))) x1) = (d3 (op (op (op x1 (d4 x1 x0)) x1) (op x2 (op x1 x1))) x1)).trans ((e649 x1 x2 x0) : (d3 (op (op (op x1 (d4 x1 x0)) x1) (op x2 (op x1 x1))) x1) = x0))
  have e691 : ∀ (x0 x1 : M), (op x0 x1) = (d5 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e652 x0 x1).symm) : (op x0 x1) = (op x0 (d4 x0 (d5 x1 x0)))).trans ((e506 x0 (d5 x1 x0)) : (op x0 (d4 x0 (d5 x1 x0))) = (d5 x1 x0)))
  have e700 : ∀ (x0 x1 : M), (d5 x0 (i1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (i1 x1 x0))) (e501 x1 x0).symm) : (d5 x0 (i1 x1 x0)) = (d5 (d4 (i1 x1 x0) x1) (i1 x1 x0))).trans ((e653 (i1 x1 x0) x1) : (d5 (d4 (i1 x1 x0) x1) (i1 x1 x0)) = x1))
  have e756 : ∀ (x0 x1 x2 : M), (d3 (d5 (d5 (d5 x0 x0) x1) (d5 x0 x2)) x0) = x2 := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d3 h x0)) (e691 (d5 x0 x2) (d5 (d5 x0 x0) x1)).symm) : (d3 (d5 (d5 (d5 x0 x0) x1) (d5 x0 x2)) x0) = (d3 (op (d5 x0 x2) (d5 (d5 x0 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (d3 (op (d5 x0 x2) h) x0)) (e691 x1 (d5 x0 x0)).symm) : (d3 (op (d5 x0 x2) (d5 (d5 x0 x0) x1)) x0) = (d3 (op (d5 x0 x2) (op x1 (d5 x0 x0))) x0))).trans ((congrArg (fun (h : M) => (d3 (op (d5 x0 x2) (op x1 h)) x0)) (e691 x0 x0).symm) : (d3 (op (d5 x0 x2) (op x1 (d5 x0 x0))) x0) = (d3 (op (d5 x0 x2) (op x1 (op x0 x0))) x0))).trans ((congrArg (fun (h : M) => (d3 (op h (op x1 (op x0 x0))) x0)) (e691 x2 x0).symm) : (d3 (op (d5 x0 x2) (op x1 (op x0 x0))) x0) = (d3 (op (op x2 x0) (op x1 (op x0 x0))) x0))).trans ((e654 x2 x0 x1) : (d3 (op (op x2 x0) (op x1 (op x0 x0))) x0) = x2))
  have e769 : ∀ (x0 x1 x2 : M), (d3 (d5 x0 (d5 x1 x2)) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d5 h (d5 x1 x2)) x1)) (e700 (d5 x1 x1) x0).symm) : (d3 (d5 x0 (d5 x1 x2)) x1) = (d3 (d5 (d5 (d5 x1 x1) (i1 x0 (d5 x1 x1))) (d5 x1 x2)) x1)).trans ((e756 x1 (i1 x0 (d5 x1 x1)) x2) : (d3 (d5 (d5 (d5 x1 x1) (i1 x0 (d5 x1 x1))) (d5 x1 x2)) x1) = x2))
  have e891 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1)) (e653 (d5 x1 x2) x0).symm) : (d3 x0 x1) = (d3 (d5 (d4 (d5 x1 x2) x0) (d5 x1 x2)) x1)).trans ((e769 (d4 (d5 x1 x2) x0) x1 x2) : (d3 (d5 (d4 (d5 x1 x2) x0) (d5 x1 x2)) x1) = x2))
  intro ua ub
  exact (e891 ua ua ua).symm.trans (e891 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 x1) (op x2 (op x1 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
