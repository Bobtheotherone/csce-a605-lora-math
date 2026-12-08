import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x0 x1) x2) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x0 x1) x2) x0)) (op x1 x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op x1 x0) x2) x1)) (op x0 x0)) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) (op (op (op (op x0 x1) x2) x0) (op (op (op x0 x1) x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) x2) x0) (op h x1)) (op (op (op (op x0 x1) x2) x0) (op (op (op x0 x1) x2) x0)))) (s2_3 x1 x0 x2).symm) : (op (op (op (op (op x0 x1) x2) x0) (op x0 x1)) (op (op (op (op x0 x1) x2) x0) (op (op (op x0 x1) x2) x0))) = (op (op (op (op (op x0 x1) x2) x0) (op (op (op x1 (op (op (op x0 x1) x2) x0)) (op x1 x1)) x1)) (op (op (op (op x0 x1) x2) x0) (op (op (op x0 x1) x2) x0)))).trans ((s2_3 (op (op (op x0 x1) x2) x0) x1 (op x1 x1)) : (op (op (op (op (op x0 x1) x2) x0) (op (op (op x1 (op (op (op x0 x1) x2) x0)) (op x1 x1)) x1)) (op (op (op (op x0 x1) x2) x0) (op (op (op x0 x1) x2) x0))) = x1))
    have s2_10 : c900 = c901 := (((((((s2_6 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) c900) c910) (op c910 c900)) (op (op (op (op c910 c900) c900) c910) (op (op (op c910 c900) c900) c910)))).trans ((congrArg (fun (h : M) => (op (op (op (op h c900) c910) (op c910 c900)) (op (op (op (op c910 c900) c900) c910) (op (op (op c910 c900) c900) c910)))) s2_4) : (op (op (op (op (op c910 c900) c900) c910) (op c910 c900)) (op (op (op (op c910 c900) c900) c910) (op (op (op c910 c900) c900) c910))) = (op (op (op (op (op c910 c901) c900) c910) (op c910 c900)) (op (op (op (op c910 c900) c900) c910) (op (op (op c910 c900) c900) c910))))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) c900) c910) h) (op (op (op (op c910 c900) c900) c910) (op (op (op c910 c900) c900) c910)))) s2_4) : (op (op (op (op (op c910 c901) c900) c910) (op c910 c900)) (op (op (op (op c910 c900) c900) c910) (op (op (op c910 c900) c900) c910))) = (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op (op c910 c900) c900) c910) (op (op (op c910 c900) c900) c910))))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op h c900) c910) (op (op (op c910 c900) c900) c910)))) s2_4) : (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op (op c910 c900) c900) c910) (op (op (op c910 c900) c900) c910))) = (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op (op c910 c901) c900) c910) (op (op (op c910 c900) c900) c910))))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op (op c910 c901) c900) c910) (op (op h c900) c910)))) s2_4) : (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op (op c910 c901) c900) c910) (op (op (op c910 c900) c900) c910))) = (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op (op c910 c901) c900) c910) (op (op (op c910 c901) c900) c910))))).trans ((s2_6 c910 c901 c900) : (op (op (op (op (op c910 c901) c900) c910) (op c910 c901)) (op (op (op (op c910 c901) c900) c910) (op (op (op c910 c901) c900) c910))) = c901))
    exact (s2_10 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x1 x0) x2) x1)) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op x1 x0) x2) x1)) (op x0 x0)) = x1)
  have e5 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x0 x1) x0) x0)) := ⟨fun x0 x1 => (op x1 (op (op (op x0 x1) x0) x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e10 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op x1 (op (op (op x0 x1) x0) x0)) (op x1 x1))).trans ((e4 x1 x0 x0) : (op (op x1 (op (op (op x0 x1) x0) x0)) (op x1 x1)) = x0))
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op h x2)) (op x0 x0))) (e5 (op x2 x0) x1).symm) : (op (op x0 (op x1 x2)) (op x0 x0)) = (op (op x0 (op (op (op x2 x0) (i1 x1 (op x2 x0))) x2)) (op x0 x0))).trans ((e4 x0 x2 (i1 x1 (op x2 x0))) : (op (op x0 (op (op (op x2 x0) (i1 x1 (op x2 x0))) x2)) (op x0 x0)) = x2))
  obtain ⟨d3, e39⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 x0) (op x1 x1)) := ⟨fun x0 x1 => (op (op x1 x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e40 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d3 x1 x0) := fun x0 x1 => ((e39 x1 x0).symm : (op (op x0 x1) (op x0 x0)) = (d3 x1 x0))
  have e86 : ∀ (x0 x1 x2 : M), (d3 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((e40 x2 (op x0 x1)).symm : (d3 (op x0 x1) x2) = (op (op x2 (op x0 x1)) (op x2 x2))).trans ((e21 x2 x0 x1) : (op (op x2 (op x0 x1)) (op x2 x2)) = x1))
  have e87 : ∀ (x0 x2 x3 : M), (op x0 (d3 x3 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d3 h x2)) (fun (h : M) => ⟨(op x0 h), (e86 x0 h x2)⟩) (op x0 (d3 x3 x2)) x3 (e86 x0 (d3 x3 x2) x2)
  have e88 : ∀ (x0 x1 x2 : M), (op x0 (d3 x1 x2)) = x1 := fun x0 x1 x2 => ((e87 x0 x2 x1) : (op x0 (d3 x1 x2)) = x1)
  have e90 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d3 x1 x2) := fun x0 x1 x2 => (((e86 (d1 x1 x0) (op x0 x0) x2).symm : (op x0 x0) = (d3 (op (d1 x1 x0) (op x0 x0)) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e12 x1 x0)) : (d3 (op (d1 x1 x0) (op x0 x0)) x2) = (d3 x1 x2)))
  have e113 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e88 (d1 x1 x0) x0 x0).symm : x0 = (op (d1 x1 x0) (d3 x0 x0))).trans ((congrArg (fun (h : M) => (op (d1 x1 x0) h)) (e90 x0 x0 x0).symm) : (op (d1 x1 x0) (d3 x0 x0)) = (op (d1 x1 x0) (op x0 x0)))).trans ((e12 x1 x0) : (op (d1 x1 x0) (op x0 x0)) = x1))
  intro ua ub
  exact (e113 ua ua).symm.trans (e113 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x0 x1) x2) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
