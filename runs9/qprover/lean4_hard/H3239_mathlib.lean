import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x2)) (op (op x0 x1) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x2)) (op (op x0 x1) (op x1 x0))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x1)) (op (op x2 x0) (op x0 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) (op x0 x1)) (op (op x2 x0) (op x0 x2))) x0) = x2)
    have s2_4 : (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)) := (hyp : (op (op c900 c910) (op c910 c900)) = (op (op c901 c910) (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c910) (op c910 c900)) (op (op c900 c910) (op c910 c900))) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op c910 c910) (op c910 c900)) h) c910)) s2_4) : (op (op (op (op c910 c910) (op c910 c900)) (op (op c900 c910) (op c910 c900))) c910) = (op (op (op (op c910 c910) (op c910 c900)) (op (op c901 c910) (op c910 c901))) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op (op c910 c910) (op c910 c900)) (op (op c901 c910) (op c910 c901))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x1) (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x1) (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x0 x1) (op x1 x0)) x1) x0 (e2 x1 (op (op x0 x1) (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x1)) (op (op x2 x0) (op x0 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 x0) (op x0 x1)) (op (op x2 x0) (op x0 x2))) x0) = x2)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op x0 x1) (op x1 x0)) x1) = x0)
  have e11 : ∀ (x1 x2 : M), (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op h x1) (op x1 h)), (e8 h x1)⟩) (op (op (i1 x2 x1) x1) (op x1 (i1 x2 x1))) x2 (e8 (i1 x2 x1) x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x0)) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op (op x0 x1) (op x1 x0)) = (d1 x0 x1))
  have e14 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e12 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op x0 x1) (op x1 x0)) x1)).trans ((e8 x0 x1) : (i1 (op (op x0 x1) (op x1 x0)) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e12 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1)))).trans ((e11 x1 x0) : (op (op (i1 x0 x1) x1) (op x1 (i1 x0 x1))) = x0))
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d1 x1 x0)) = (d1 (op x0 x1) (op x1 x0)) := fun x0 x1 => ((((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e13 x1 x0).symm) : (op (d1 x0 x1) (d1 x1 x0)) = (op (d1 x0 x1) (op (op x1 x0) (op x0 x1)))).trans ((congrArg (fun (h : M) => (op h (op (op x1 x0) (op x0 x1)))) (e13 x0 x1).symm) : (op (d1 x0 x1) (op (op x1 x0) (op x0 x1))) = (op (op (op x0 x1) (op x1 x0)) (op (op x1 x0) (op x0 x1))))).trans ((e13 (op x0 x1) (op x1 x0)) : (op (op (op x0 x1) (op x1 x0)) (op (op x1 x0) (op x0 x1))) = (d1 (op x0 x1) (op x1 x0))))
  have e21 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) (op x0 x1)) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) (op x0 x1)) h) x0)) (e13 x2 x0).symm) : (op (op (op (op x0 x0) (op x0 x1)) (d1 x2 x0)) x0) = (op (op (op (op x0 x0) (op x0 x1)) (op (op x2 x0) (op x0 x2))) x0)).trans ((e6 x0 x1 x2) : (op (op (op (op x0 x0) (op x0 x1)) (op (op x2 x0) (op x0 x2))) x0) = x2))
  have e22 : ∀ (x0 x1 x3 : M), (op (op (op x0 x0) (op x0 x1)) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x0) (op x0 x1)) (d1 h x0)), (e21 x0 x1 h)⟩) (op (op (op x0 x0) (op x0 x1)) (d1 (op x3 x0) x0)) x3 (e21 x0 x1 (op x3 x0))
  obtain ⟨d2, e23⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x1) (op x1 x0)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op (op x1 x1) (op x1 x0)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x1)) (d1 x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e23 x1 x0).symm : (op (op (op x0 x0) (op x0 x1)) (d1 x1 x0)) = (d2 x1 x0))
  have e25 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e23 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op (op x1 x1) (op x1 x0)) (d1 x0 x1)) x1)).trans ((e21 x1 x0 x0) : (op (op (op (op x1 x1) (op x1 x0)) (d1 x0 x1)) x1) = x0))
  have e26 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e23 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op (op x1 x1) (op x1 (op x0 x1))) (d1 (op x0 x1) x1))).trans ((e22 x1 (op x0 x1) x0) : (op (op (op x1 x1) (op x1 (op x0 x1))) (d1 (op x0 x1) x1)) = x0))
  have e27 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 x1)) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e22 x0 x1 x2) : (op (op (op x0 x0) (op x0 x1)) (d1 (op x2 x0) x0)) = x2)
  have e31 : ∀ (x0 x1 : M), (op (op (d1 x0 x0) (d1 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (d1 x1 x0)) x0)) (e13 x0 x0).symm) : (op (op (d1 x0 x0) (d1 x1 x0)) x0) = (op (op (op (op x0 x0) (op x0 x0)) (d1 x1 x0)) x0)).trans ((e21 x0 x0 x1) : (op (op (op (op x0 x0) (op x0 x0)) (d1 x1 x0)) x0) = x1))
  have e47 : ∀ (x0 : M), (d1 (op x0 x0) (op x0 x0)) = (d2 x0 x0) := fun x0 => ((((e18 x0 x0).symm : (d1 (op x0 x0) (op x0 x0)) = (op (d1 x0 x0) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (op h (d1 x0 x0))) (e13 x0 x0).symm) : (op (d1 x0 x0) (d1 x0 x0)) = (op (op (op x0 x0) (op x0 x0)) (d1 x0 x0)))).trans ((e24 x0 x0) : (op (op (op x0 x0) (op x0 x0)) (d1 x0 x0)) = (d2 x0 x0)))
  have e59 : ∀ (x0 x1 : M), (op (d1 x0 x0) (d1 (op x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 (op x1 x0) x0))) (e13 x0 x0).symm) : (op (d1 x0 x0) (d1 (op x1 x0) x0)) = (op (op (op x0 x0) (op x0 x0)) (d1 (op x1 x0) x0))).trans ((e27 x0 x0 x1) : (op (op (op x0 x0) (op x0 x0)) (d1 (op x1 x0) x0)) = x1))
  have e92 : ∀ (x0 x1 : M), (op (op (d1 x0 x0) x1) x0) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (d1 x0 x0) h) x0)) (e15 x1 x0).symm) : (op (op (d1 x0 x0) x1) x0) = (op (op (d1 x0 x0) (d1 (i1 x1 x0) x0)) x0)).trans ((e31 x0 (i1 x1 x0)) : (op (op (d1 x0 x0) (d1 (i1 x1 x0) x0)) x0) = (i1 x1 x0)))
  have e126 : ∀ (x0 x1 : M), (d2 x0 (d1 (op x0 x1) x1)) = (d1 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 (op x0 x1) x1))) (e59 x1 x0).symm) : (d2 x0 (d1 (op x0 x1) x1)) = (d2 (op (d1 x1 x1) (d1 (op x0 x1) x1)) (d1 (op x0 x1) x1))).trans ((e26 (d1 x1 x1) (d1 (op x0 x1) x1)) : (d2 (op (d1 x1 x1) (d1 (op x0 x1) x1)) (d1 (op x0 x1) x1)) = (d1 x1 x1)))
  have e145 : ∀ (x0 x1 : M), (op (d1 x0 x0) x1) = (d2 (i1 x1 x0) x0) := fun x0 x1 => (((e26 (op (d1 x0 x0) x1) x0).symm : (op (d1 x0 x0) x1) = (d2 (op (op (d1 x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e92 x0 x1)) : (d2 (op (op (d1 x0 x0) x1) x0) x0) = (d2 (i1 x1 x0) x0)))
  have e170 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d1 x0 x0) := fun x0 x1 => ((((e26 (op (op x0 x0) (op x0 x1)) (d1 x0 x0)).symm : (op (op x0 x0) (op x0 x1)) = (d2 (op (op (op x0 x0) (op x0 x1)) (d1 x0 x0)) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d2 (op (op (op x0 x0) (op x0 x1)) (d1 x0 x0)) (d1 h x0))) (e21 x0 x1 x0).symm) : (d2 (op (op (op x0 x0) (op x0 x1)) (d1 x0 x0)) (d1 x0 x0)) = (d2 (op (op (op x0 x0) (op x0 x1)) (d1 x0 x0)) (d1 (op (op (op (op x0 x0) (op x0 x1)) (d1 x0 x0)) x0) x0)))).trans ((e126 (op (op (op x0 x0) (op x0 x1)) (d1 x0 x0)) x0) : (d2 (op (op (op x0 x0) (op x0 x1)) (d1 x0 x0)) (d1 (op (op (op (op x0 x0) (op x0 x1)) (d1 x0 x0)) x0) x0)) = (d1 x0 x0)))
  have e186 : ∀ (x0 x1 : M), (d2 (i1 (op (op x0 x0) x1) x0) x0) = (d2 x0 x0) := fun x0 x1 => (((((e145 x0 (op (op x0 x0) x1)).symm : (d2 (i1 (op (op x0 x0) x1) x0) x0) = (op (d1 x0 x0) (op (op x0 x0) x1))).trans ((congrArg (fun (h : M) => (op h (op (op x0 x0) x1))) (e13 x0 x0).symm) : (op (d1 x0 x0) (op (op x0 x0) x1)) = (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) x1)))).trans ((e170 (op x0 x0) x1) : (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) x1)) = (d1 (op x0 x0) (op x0 x0)))).trans ((e47 x0) : (d1 (op x0 x0) (op x0 x0)) = (d2 x0 x0)))
  have e219 : ∀ (x0 x1 : M), (i1 (op (op x0 x0) x1) x0) = x0 := fun x0 x1 => ((((e25 (i1 (op (op x0 x0) x1) x0) x0).symm : (i1 (op (op x0 x0) x1) x0) = (op (d2 (i1 (op (op x0 x0) x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e186 x0 x1)) : (op (d2 (i1 (op (op x0 x0) x1) x0) x0) x0) = (op (d2 x0 x0) x0))).trans ((e25 x0 x0) : (op (d2 x0 x0) x0) = x0))
  have e224 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 x0 x0) := fun x0 x1 => (((e15 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d1 (i1 (op (op x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e219 x0 x1)) : (d1 (i1 (op (op x0 x0) x1) x0) x0) = (d1 x0 x0)))
  have e229 : ∀ (x0 x1 : M), (d2 (i1 x0 x1) x1) = (d2 x1 x1) := fun x0 x1 => (((((e145 x1 x0).symm : (d2 (i1 x0 x1) x1) = (op (d1 x1 x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e13 x1 x1).symm) : (op (d1 x1 x1) x0) = (op (op (op x1 x1) (op x1 x1)) x0))).trans ((e224 (op x1 x1) x0) : (op (op (op x1 x1) (op x1 x1)) x0) = (d1 (op x1 x1) (op x1 x1)))).trans ((e47 x1) : (d1 (op x1 x1) (op x1 x1)) = (d2 x1 x1)))
  have e241 : ∀ (x0 x1 : M), (i1 x0 x1) = x1 := fun x0 x1 => ((((e25 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (d2 (i1 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e229 x0 x1)) : (op (d2 (i1 x0 x1) x1) x1) = (op (d2 x1 x1) x1))).trans ((e25 x1 x1) : (op (d2 x1 x1) x1) = x1))
  have e246 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e241 (d1 x1 x0) x0).symm : x0 = (i1 (d1 x1 x0) x0)).trans ((e14 x1 x0) : (i1 (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e246 ua ua).symm.trans (e246 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) (op x1 x2)) (op (op x0 x1) (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
