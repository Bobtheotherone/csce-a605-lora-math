import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) (op x1 x0)) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) (op x1 x0)) (op x2 x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x0) (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x0) (op x0 x1)) (op x2 x0))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : ∀ (x0 : M), (op (op c901 c901) (op (op (op c901 c901) (op c901 c901)) (op x0 c900))) = c900 := fun x0 => (((((congrArg (fun (h : M) => (op (op c901 c901) (op (op (op c901 c901) h) (op x0 c900)))) s2_4.symm) : (op (op c901 c901) (op (op (op c901 c901) (op c901 c901)) (op x0 c900))) = (op (op c901 c901) (op (op (op c901 c901) (op c900 c900)) (op x0 c900)))).trans ((congrArg (fun (h : M) => (op h (op (op (op c901 c901) (op c900 c900)) (op x0 c900)))) s2_4.symm) : (op (op c901 c901) (op (op (op c901 c901) (op c900 c900)) (op x0 c900))) = (op (op c900 c900) (op (op (op c901 c901) (op c900 c900)) (op x0 c900))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op (op h (op c900 c900)) (op x0 c900)))) s2_4.symm) : (op (op c900 c900) (op (op (op c901 c901) (op c900 c900)) (op x0 c900))) = (op (op c900 c900) (op (op (op c900 c900) (op c900 c900)) (op x0 c900))))).trans ((s2_3 c900 c900 x0) : (op (op c900 c900) (op (op (op c900 c900) (op c900 c900)) (op x0 c900))) = c900))
    have s2_8 : c900 = c901 := ((((s2_6 c900).symm : c900 = (op (op c901 c901) (op (op (op c901 c901) (op c901 c901)) (op c900 c900)))).trans ((congrArg (fun (h : M) => (op (op c901 c901) (op (op (op c901 c901) (op c901 c901)) h))) s2_4) : (op (op c901 c901) (op (op (op c901 c901) (op c901 c901)) (op c900 c900))) = (op (op c901 c901) (op (op (op c901 c901) (op c901 c901)) (op c901 c901))))).trans ((s2_3 c901 c901 c901) : (op (op c901 c901) (op (op (op c901 c901) (op c901 c901)) (op c901 c901))) = c901))
    exact (s2_8 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op (op x1 x0) (op x0 x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op (op x1 x0) (op x0 x1)) (op x2 x0))) = x1)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e13 x0 x1).symm : (op (op x0 x1) (op x1 x0)) = (d1 x0 x1))
  have e28 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d1 x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x2 x0)))) (e14 x1 x0).symm) : (op (op x0 x0) (op (d1 x1 x0) (op x2 x0))) = (op (op x0 x0) (op (op (op x1 x0) (op x0 x1)) (op x2 x0)))).trans ((e6 x0 x1 x2) : (op (op x0 x0) (op (op (op x1 x0) (op x0 x1)) (op x2 x0))) = x1))
  have e35 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x0) (op x3 (op x2 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) (op h (op x2 x0)))) (fun (h : M) => ⟨(d1 h x0), (e28 x0 h x2)⟩) (d1 (op (op x0 x0) (op x3 (op x2 x0))) x0) x3 (e28 x0 (op (op x0 x0) (op x3 (op x2 x0))) x2)
  have e36 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x0) (op x1 (op x2 x0))) x0) = x1 := fun x0 x1 x2 => ((e35 x0 x2 x1) : (d1 (op (op x0 x0) (op x1 (op x2 x0))) x0) = x1)
  have e38 : ∀ (x0 x1 : M), (op x0 (op (d1 x1 (i1 x0)) x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op (d1 x1 (i1 x0)) x0))) (e7 x0).symm) : (op x0 (op (d1 x1 (i1 x0)) x0)) = (op (op (i1 x0) (i1 x0)) (op (d1 x1 (i1 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op (i1 x0) (i1 x0)) (op (d1 x1 (i1 x0)) h))) (e7 x0).symm) : (op (op (i1 x0) (i1 x0)) (op (d1 x1 (i1 x0)) x0)) = (op (op (i1 x0) (i1 x0)) (op (d1 x1 (i1 x0)) (op (i1 x0) (i1 x0)))))).trans ((e28 (i1 x0) x1 (i1 x0)) : (op (op (i1 x0) (i1 x0)) (op (d1 x1 (i1 x0)) (op (i1 x0) (i1 x0)))) = x1))
  have e118 : ∀ (x0 x2 : M), (op (d1 (op x0 x2) (i1 x0)) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h (i1 x0)) x0), (e38 x0 h)⟩) (op (d1 (op x0 x2) (i1 x0)) x0) x2 (e38 x0 (op x0 x2))
  obtain ⟨d3, e119⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 (i1 x1)) x1) := ⟨fun x0 x1 => (op (d1 x0 (i1 x1)) x1), fun x0 x1 => rfl⟩
  have e120 : ∀ (x0 x1 : M), (op (d1 x0 (i1 x1)) x1) = (d3 x0 x1) := fun x0 x1 => ((e119 x0 x1).symm : (op (d1 x0 (i1 x1)) x1) = (d3 x0 x1))
  have e122 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = x1 := fun x0 x1 => (((e119 (op x0 x1) x0) : (d3 (op x0 x1) x0) = (op (d1 (op x0 x1) (i1 x0)) x0)).trans ((e118 x0 x1) : (op (d1 (op x0 x1) (i1 x0)) x0) = x1))
  have e136 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op (op x0 x0) h) x0)) (e38 x0 x1).symm) : (d1 (op (op x0 x0) x1) x0) = (d1 (op (op x0 x0) (op x0 (op (d1 x1 (i1 x0)) x0))) x0)).trans ((e36 x0 x0 (d1 x1 (i1 x0))) : (d1 (op (op x0 x0) (op x0 (op (d1 x1 (i1 x0)) x0))) x0) = x0))
  have e180 : ∀ (x0 x1 : M), (op (i1 x0) x0) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (op h x0)) (e136 (i1 x0) x1).symm) : (op (i1 x0) x0) = (op (d1 (op (op (i1 x0) (i1 x0)) x1) (i1 x0)) x0)).trans ((e120 (op (op (i1 x0) (i1 x0)) x1) x0) : (op (d1 (op (op (i1 x0) (i1 x0)) x1) (i1 x0)) x0) = (d3 (op (op (i1 x0) (i1 x0)) x1) x0))).trans ((congrArg (fun (h : M) => (d3 (op h x1) x0)) (e7 x0)) : (d3 (op (op (i1 x0) (i1 x0)) x1) x0) = (d3 (op x0 x1) x0))).trans ((e122 x0 x1) : (d3 (op x0 x1) x0) = x1))
  intro ua ub
  exact (e180 ua ua).symm.trans (e180 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op (op x0 x1) (op x1 x0)) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
