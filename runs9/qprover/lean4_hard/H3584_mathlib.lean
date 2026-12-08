import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x1 x0)) (op x2 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x1 x0)) (op x2 x3))) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op x0 x1)) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op x0 x1)) (op x2 x3))) x0) x0) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op c910 (op (op c900 (op c910 c900)) (op c900 c900))) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op h (op c900 c900))) c910) c910)) s2_4) : (op (op (op c910 (op (op c900 (op c910 c900)) (op c900 c900))) c910) c910) = (op (op (op c910 (op (op c901 (op c910 c901)) (op c900 c900))) c910) c910))).trans ((s2_3 c910 c901 c900 c900) : (op (op (op c910 (op (op c901 (op c910 c901)) (op c900 c900))) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op x0 x1)) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op x0 x1)) (op x2 x3))) x0) x0) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e9 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op x4 x0) (op x0 (op x4 x0))) (op x2 x3))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h (op x0 h)) (op x2 x3))) x0), (e4 x0 h x2 x3)⟩) (op (op x0 (op (op (op x4 x0) (op x0 (op x4 x0))) (op x2 x3))) x0) x4 (e4 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 (op x1 x0)) (op x0 x0))) x1) := ⟨fun x0 x1 => (op (op x1 (op (op x0 (op x1 x0)) (op x0 x0))) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e10 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 (op x1 x0)) (op x0 x0))) x1) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op x1 (op (op x0 (op x1 x0)) (op x0 x0))) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e10 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op x1 (op x0 x1))) (op (op x0 x1) (op x0 x1)))) x1)).trans ((e9 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op x1 (op x0 x1))) (op (op x0 x1) (op x0 x1)))) x1) = x0))
  have e21 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op x0 x4) x0) x0) (op x0 (op (op (op x0 x4) x0) x0))) (op x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op h (op x0 h)) (op x2 x3)), (e4 x0 h x2 x3)⟩) (op (op (op (op (op x0 x4) x0) x0) (op x0 (op (op (op x0 x4) x0) x0))) (op x2 x3)) x4 (e4 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  obtain ⟨d3, e22⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op x1 x0)) (op x0 x0)) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) (op x0 x0)), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1 x0)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e22 x1 x0)) : (op (op (op x0 (d3 x1 x0)) x0) x0) = (op (op (op x0 (op (op x1 (op x0 x1)) (op x1 x1))) x0) x0)).trans ((e4 x0 x1 x1 x1) : (op (op (op x0 (op (op x1 (op x0 x1)) (op x1 x1))) x0) x0) = x1))
  have e25 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0) x0) = x1 := fun x0 x1 => (((e22 (op (op (op x0 x1) x0) x0) x0) : (d3 (op (op (op x0 x1) x0) x0) x0) = (op (op (op (op (op x0 x1) x0) x0) (op x0 (op (op (op x0 x1) x0) x0))) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)))).trans ((e21 x0 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op x0 x1) x0) x0) (op x0 (op (op (op x0 x1) x0) x0))) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) = x1))
  have e34 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (d1 x1 x0))) (e12 x1 x0).symm) : (i1 (op x0 x1) (d1 x1 x0)) = (i1 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0))).trans ((e6 x0 (d1 x1 x0)) : (i1 (op x0 (op (d1 x1 x0) x0)) (d1 x1 x0)) = x0))
  have e53 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h x0)), (e24 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0) x0)) x2 (e24 x0 (op (op x2 x0) x0))
  have e54 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0) x0)) = x1 := fun x0 x1 => ((e53 x0 x1) : (op x0 (d3 (op (op x1 x0) x0) x0)) = x1)
  have e67 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x0)) (op x2 x3)) = (d3 x0 x1) := fun x0 x1 x2 x3 => (((e25 x1 (op (op x0 (op x1 x0)) (op x2 x3))).symm : (op (op x0 (op x1 x0)) (op x2 x3)) = (d3 (op (op (op x1 (op (op x0 (op x1 x0)) (op x2 x3))) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e4 x1 x0 x2 x3)) : (d3 (op (op (op x1 (op (op x0 (op x1 x0)) (op x2 x3))) x1) x1) x1) = (d3 x0 x1)))
  have e113 : ∀ (x0 x1 : M), (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op (op x0 x1) x1) x1))) (e54 x1 x0).symm) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1))).trans ((e13 x1 (d3 (op (op x0 x1) x1) x1)) : (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1)) = x1))
  obtain ⟨d5, e158⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e160 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e158 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op (op x0 x1) x1) x1))).trans ((e113 x0 x1) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1))
  have e167 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e160 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e12 x1 (d5 x0 x1)) : (op (d1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e184 : ∀ (x0 x1 : M), (i1 x0 (d1 (d5 x1 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d1 (d5 x1 x0) x1))) (e167 x1 x0).symm) : (i1 x0 (d1 (d5 x1 x0) x1)) = (i1 (op x1 (d5 x1 x0)) (d1 (d5 x1 x0) x1))).trans ((e34 x1 (d5 x1 x0)) : (i1 (op x1 (d5 x1 x0)) (d1 (d5 x1 x0) x1)) = x1))
  have e315 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = (i1 (d3 x0 x1) x2) := fun x0 x1 x2 => (((e6 (op x0 (op x1 x0)) x2).symm : (op x0 (op x1 x0)) = (i1 (op (op x0 (op x1 x0)) (op x2 (op x0 (op x1 x0)))) x2)).trans ((congrArg (fun (h : M) => (i1 h x2)) (e67 x0 x1 x2 (op x0 (op x1 x0)))) : (i1 (op (op x0 (op x1 x0)) (op x2 (op x0 (op x1 x0)))) x2) = (i1 (d3 x0 x1) x2)))
  have e364 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = x2 := fun x0 x1 x2 => (((e315 x0 x1 (d1 (d5 x2 (d3 x0 x1)) x2)) : (op x0 (op x1 x0)) = (i1 (d3 x0 x1) (d1 (d5 x2 (d3 x0 x1)) x2))).trans ((e184 (d3 x0 x1) x2) : (i1 (d3 x0 x1) (d1 (d5 x2 (d3 x0 x1)) x2)) = x2))
  intro ua ub
  exact (e364 ua ua ua).symm.trans (e364 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x1 x0)) (op x2 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
