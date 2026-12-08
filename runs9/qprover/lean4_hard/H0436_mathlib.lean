import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) (op (op x1 x0) x0)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) (op (op x1 x0) x0)) (op (op x2 x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c900) (op (op c910 c900) c900)) = (op (op c910 c901) (op (op c910 c901) c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) (op (op x0 x1) x1)) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 x1) (op (op x0 x1) x1)) (op (op x2 x0) x0))) = x1)
    have s2_4 : (op (op c910 c900) (op (op c910 c900) c900)) = (op (op c910 c901) (op (op c910 c901) c901)) := (hyp : (op (op c910 c900) (op (op c910 c900) c900)) = (op (op c910 c901) (op (op c910 c901) c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op (op c910 c900) (op (op c910 c900) c900)) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c910) c910)))) s2_4) : (op c910 (op (op (op c910 c900) (op (op c910 c900) c900)) (op (op c900 c910) c910))) = (op c910 (op (op (op c910 c901) (op (op c910 c901) c901)) (op (op c900 c910) c910))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op (op c910 c901) (op (op c910 c901) c901)) (op (op c900 c910) c910))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i1 x2 x1)) (op (op x1 (i1 x2 x1)) (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x1 x0) x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) (op (op x1 x0) x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 x0) (op (op x1 x0) x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 x0) (op (op x1 x0) x0)) x1) x0 (e2 x1 (op (op x1 x0) (op (op x1 x0) x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) (op (op x0 x1) x1)) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 x1) (op (op x0 x1) x1)) (op (op x2 x0) x0))) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) (op (op x0 x1) x1)) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) (op (op x0 x1) x1)) x0) = x1)
  have e11 : ∀ (x0 x2 : M), (op (op x0 (i1 x2 x0)) (op (op x0 (i1 x2 x0)) (i1 x2 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h x0)) (fun (h : M) => ⟨(op (op x0 h) (op (op x0 h) h)), (e8 x0 h)⟩) (op (op x0 (i1 x2 x0)) (op (op x0 (i1 x2 x0)) (i1 x2 x0))) x2 (e8 x0 (i1 x2 x0))
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op (op x1 x0) x0)) := ⟨fun x0 x1 => (op (op x1 x0) (op (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op x0 x1) (op (op x0 x1) x1)) = (d1 x1 x0) := fun x0 x1 => ((e12 x1 x0).symm : (op (op x0 x1) (op (op x0 x1) x1)) = (d1 x1 x0))
  have e14 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e12 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op x1 x0) (op (op x1 x0) x0)) x1)).trans ((e8 x1 x0) : (i1 (op (op x1 x0) (op (op x1 x0) x0)) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e12 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op x1 (i1 x0 x1)) (op (op x1 (i1 x0 x1)) (i1 x0 x1)))).trans ((e11 x1 x0) : (op (op x1 (i1 x0 x1)) (op (op x1 (i1 x0 x1)) (i1 x0 x1))) = x0))
  have e19 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (e13 x0 x1).symm) : (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op (op x0 x1) (op (op x0 x1) x1)) (op (op x2 x0) x0)))).trans ((e6 x0 x1 x2) : (op x0 (op (op (op x0 x1) (op (op x0 x1) x1)) (op (op x2 x0) x0))) = x1))
  have e20 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op (op x2 x0) x0)), (e19 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) x3 (e19 x0 (op x0 x3) x2)
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e21 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op (op x1 x0) x0)))).trans ((e19 x0 x1 x1) : (op x0 (op (d1 x1 x0) (op (op x1 x0) x0))) = x1))
  have e24 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e21 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0))).trans ((e20 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0)) = x1))
  have e25 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1 := fun x0 x1 x2 => ((e20 x0 x2 x1) : (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1)
  have e26 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op (op x2 x0) x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (fun (h : M) => ⟨(d1 h x0), (e19 x0 h x2)⟩) (d1 (op x0 (op x3 (op (op x2 x0) x0))) x0) x3 (e19 x0 (op x0 (op x3 (op (op x2 x0) x0))) x2)
  have e27 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op (op x2 x0) x0))) x0) = x1 := fun x0 x1 x2 => ((e26 x0 x2 x1) : (d1 (op x0 (op x1 (op (op x2 x0) x0))) x0) = x1)
  have e33 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = (op x0 (op x0 (d2 x0 x1))) := fun x0 x1 => ((((e13 x1 (d2 x0 x1)).symm : (d1 (d2 x0 x1) x1) = (op (op x1 (d2 x0 x1)) (op (op x1 (d2 x0 x1)) (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (op h (op (op x1 (d2 x0 x1)) (d2 x0 x1)))) (e23 x1 x0)) : (op (op x1 (d2 x0 x1)) (op (op x1 (d2 x0 x1)) (d2 x0 x1))) = (op x0 (op (op x1 (d2 x0 x1)) (d2 x0 x1))))).trans ((congrArg (fun (h : M) => (op x0 (op h (d2 x0 x1)))) (e23 x1 x0)) : (op x0 (op (op x1 (d2 x0 x1)) (d2 x0 x1))) = (op x0 (op x0 (d2 x0 x1)))))
  have e54 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d2 x2 (d1 (op x1 x2) x1)) := fun x0 x1 x2 => (((e24 (d1 (op x1 x2) x1) (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x1 x2) x1))) (e25 x1 x2 x0)) : (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1)) = (d2 x2 (d1 (op x1 x2) x1))))
  have e60 : ∀ (x0 x1 : M), (d1 (op x0 (d1 x0 x1)) x0) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) x0)) (e13 x1 x0).symm) : (d1 (op x0 (d1 x0 x1)) x0) = (d1 (op x0 (op (op x1 x0) (op (op x1 x0) x0))) x0)).trans ((e27 x0 (op x1 x0) x1) : (d1 (op x0 (op (op x1 x0) (op (op x1 x0) x0))) x0) = (op x1 x0)))
  have e69 : ∀ (x0 x1 : M), (op x0 (d1 x0 x1)) = (i1 (op x1 x0) x0) := fun x0 x1 => (((e14 (op x0 (d1 x0 x1)) x0).symm : (op x0 (d1 x0 x1)) = (i1 (d1 (op x0 (d1 x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e60 x0 x1)) : (i1 (d1 (op x0 (d1 x0 x1)) x0) x0) = (i1 (op x1 x0) x0)))
  have e105 : ∀ (x0 : M), (d1 (d2 x0 x0) x0) = (op x0 x0) := fun x0 => (((e33 x0 x0) : (d1 (d2 x0 x0) x0) = (op x0 (op x0 (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e23 x0 x0)) : (op x0 (op x0 (d2 x0 x0))) = (op x0 x0)))
  have e116 : ∀ (x0 : M), (op (d2 x0 x0) (op x0 x0)) = (i1 x0 (d2 x0 x0)) := fun x0 => ((((congrArg (fun (h : M) => (op (d2 x0 x0) h)) (e105 x0).symm) : (op (d2 x0 x0) (op x0 x0)) = (op (d2 x0 x0) (d1 (d2 x0 x0) x0))).trans ((e69 (d2 x0 x0) x0) : (op (d2 x0 x0) (d1 (d2 x0 x0) x0)) = (i1 (op x0 (d2 x0 x0)) (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (i1 h (d2 x0 x0))) (e23 x0 x0)) : (i1 (op x0 (d2 x0 x0)) (d2 x0 x0)) = (i1 x0 (d2 x0 x0))))
  have e290 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x1)) (d2 x1 x1)) = x1 := fun x0 x1 => (((((e54 x0 (d2 x1 x1) (op x1 x1)) : (op (op x0 (d2 x1 x1)) (d2 x1 x1)) = (d2 (op x1 x1) (d1 (op (d2 x1 x1) (op x1 x1)) (d2 x1 x1)))).trans ((congrArg (fun (h : M) => (d2 (op x1 x1) (d1 h (d2 x1 x1)))) (e116 x1)) : (d2 (op x1 x1) (d1 (op (d2 x1 x1) (op x1 x1)) (d2 x1 x1))) = (d2 (op x1 x1) (d1 (i1 x1 (d2 x1 x1)) (d2 x1 x1))))).trans ((congrArg (fun (h : M) => (d2 (op x1 x1) h)) (e15 x1 (d2 x1 x1))) : (d2 (op x1 x1) (d1 (i1 x1 (d2 x1 x1)) (d2 x1 x1))) = (d2 (op x1 x1) x1))).trans ((e24 x1 x1) : (d2 (op x1 x1) x1) = x1))
  have e298 : ∀ (x0 x1 : M), (d2 x0 (op x1 (d2 x0 x0))) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 (d2 x0 x0)))) (e290 x1 x0).symm) : (d2 x0 (op x1 (d2 x0 x0))) = (d2 (op (op x1 (d2 x0 x0)) (d2 x0 x0)) (op x1 (d2 x0 x0)))).trans ((e24 (op x1 (d2 x0 x0)) (d2 x0 x0)) : (d2 (op (op x1 (d2 x0 x0)) (d2 x0 x0)) (op x1 (d2 x0 x0))) = (d2 x0 x0)))
  have e301 : ∀ (x0 x1 : M), (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1))) = x1 := fun x0 x1 => (((e54 x0 (d2 x1 x1) x0).symm : (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1))) = (op (op x0 (d2 x1 x1)) (d2 x1 x1))).trans ((e290 x0 x1) : (op (op x0 (d2 x1 x1)) (d2 x1 x1)) = x1))
  have e395 : ∀ (x0 x2 : M), (d1 (op (d2 (d2 x0 x2) (d2 x0 x2)) x0) (d2 (d2 x0 x2) (d2 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op (d2 h h) x0) (d2 h h)), (e301 x0 h)⟩) (d1 (op (d2 (d2 x0 x2) (d2 x0 x2)) x0) (d2 (d2 x0 x2) (d2 x0 x2))) x2 (e301 x0 (d2 x0 x2))
  obtain ⟨d3, e396⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op (d2 x0 x0) x1) (d2 x0 x0)) := ⟨fun x0 x1 => (d1 (op (d2 x0 x0) x1) (d2 x0 x0)), fun x0 x1 => rfl⟩
  have e398 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e396 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1)))).trans ((e301 x0 x1) : (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1))) = x1))
  have e399 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e396 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (d2 (d2 x0 x1) (d2 x0 x1)) x0) (d2 (d2 x0 x1) (d2 x0 x1)))).trans ((e395 x0 x1) : (d1 (op (d2 (d2 x0 x1) (d2 x0 x1)) x0) (d2 (d2 x0 x1) (d2 x0 x1))) = x1))
  have e409 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e398 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e23 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e423 : ∀ (x0 x1 : M), (op x0 (d2 x1 x1)) = x1 := fun x0 x1 => ((((e399 x1 (op x0 (d2 x1 x1))).symm : (op x0 (d2 x1 x1)) = (d3 (d2 x1 (op x0 (d2 x1 x1))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e298 x1 x0)) : (d3 (d2 x1 (op x0 (d2 x1 x1))) x1) = (d3 (d2 x1 x1) x1))).trans ((e399 x1 x1) : (d3 (d2 x1 x1) x1) = x1))
  have e468 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e409 (d2 x1 x1) x0).symm : x0 = (op (d3 (d2 x1 x1) x0) (d2 x1 x1))).trans ((e423 (d3 (d2 x1 x1) x0) x1) : (op (d3 (d2 x1 x1) x0) (d2 x1 x1)) = x1))
  intro ua ub
  exact (e468 ua ua).symm.trans (e468 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) (op (op x1 x0) x0)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
