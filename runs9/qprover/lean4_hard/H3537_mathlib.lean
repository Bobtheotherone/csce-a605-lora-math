import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x0) (op x0 x0))) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x0) (op x0 x0))) (op (op x2 x1) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op (op c910 c900) (op c900 c900))) = (op c901 (op (op c910 c901) (op c901 c901))) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op x2 x0) x0))) = x1)
    have s2_4 : (op c900 (op (op c910 c900) (op c900 c900))) = (op c901 (op (op c910 c901) (op c901 c901))) := (hyp : (op c900 (op (op c910 c900) (op c900 c900))) = (op c901 (op (op c910 c901) (op c901 c901))))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 (op (op c910 c900) (op c900 c900))) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c910) c910)))) s2_4) : (op c910 (op (op c900 (op (op c910 c900) (op c900 c900))) (op (op c900 c910) c910))) = (op c910 (op (op c901 (op (op c910 c901) (op c901 c901))) (op (op c900 c910) c910))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 (op (op c910 c901) (op c901 c901))) (op (op c900 c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 (i1 x2 x1)) (op (i1 x2 x1) (i1 x2 x1)))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 x0) (op x0 x0)))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 x0) (op x0 x0)))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x1 x0) (op x0 x0))) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op (op x1 x0) (op x0 x0))) x1) x0 (e2 x1 (op x0 (op (op x1 x0) (op x0 x0))))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op x2 x0) x0))) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op (op x1 x0) (op x0 x0))) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op (op x1 x0) (op x0 x0))) x1) = x0)
  have e11 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 (i1 x2 x1)) (op (i1 x2 x1) (i1 x2 x1)))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op (op x1 h) (op h h))), (e8 h x1)⟩) (op (i1 x2 x1) (op (op x1 (i1 x2 x1)) (op (i1 x2 x1) (i1 x2 x1)))) x2 (e8 (i1 x2 x1) x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 x0) (op x0 x0))) := ⟨fun x0 x1 => (op x0 (op (op x1 x0) (op x0 x0))), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) (op x0 x0))) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op x0 (op (op x1 x0) (op x0 x0))) = (d1 x0 x1))
  have e14 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e12 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op x0 (op (op x1 x0) (op x0 x0))) x1)).trans ((e8 x0 x1) : (i1 (op x0 (op (op x1 x0) (op x0 x0))) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e12 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (i1 x0 x1) (op (op x1 (i1 x0 x1)) (op (i1 x0 x1) (i1 x0 x1))))).trans ((e11 x1 x0) : (op (i1 x0 x1) (op (op x1 (i1 x0 x1)) (op (i1 x0 x1) (i1 x0 x1)))) = x0))
  have e19 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (e13 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op x2 x0) x0)))).trans ((e6 x0 x1 x2) : (op x0 (op (op x1 (op (op x0 x1) (op x1 x1))) (op (op x2 x0) x0))) = x1))
  have e20 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op (op x2 x0) x0)), (e19 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) x3 (e19 x0 (op x0 x3) x2)
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op (op x0 x1) x1)) = (d2 x0 x1) := fun x0 x1 => ((e21 x0 x1).symm : (op (d1 x0 x1) (op (op x0 x1) x1)) = (d2 x0 x1))
  have e23 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e21 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op (op x1 x0) x0)))).trans ((e19 x0 x1 x1) : (op x0 (op (d1 x1 x0) (op (op x1 x0) x0))) = x1))
  have e24 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e21 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0))).trans ((e20 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0)) = x1))
  have e25 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1 := fun x0 x1 x2 => ((e20 x0 x2 x1) : (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1)
  have e28 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x0) x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (e15 x1 x0).symm) : (op x0 (op x1 (op (op x2 x0) x0))) = (op x0 (op (d1 (i1 x1 x0) x0) (op (op x2 x0) x0)))).trans ((e19 x0 (i1 x1 x0) x2) : (op x0 (op (d1 (i1 x1 x0) x0) (op (op x2 x0) x0))) = (i1 x1 x0)))
  have e44 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1)) = (op (op x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1))) (e22 x0 x1).symm) : (d2 (d2 x0 x1) (d1 x0 x1)) = (d2 (op (d1 x0 x1) (op (op x0 x1) x1)) (d1 x0 x1))).trans ((e24 (d1 x0 x1) (op (op x0 x1) x1)) : (d2 (op (d1 x0 x1) (op (op x0 x1) x1)) (d1 x0 x1)) = (op (op x0 x1) x1)))
  have e54 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d2 x2 (d1 (op x1 x2) x1)) := fun x0 x1 x2 => (((e24 (d1 (op x1 x2) x1) (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x1 x2) x1))) (e25 x1 x2 x0)) : (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1)) = (d2 x2 (d1 (op x1 x2) x1))))
  have e71 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d2 (i1 x0 x2) x2) := fun x0 x1 x2 => (((e24 x2 (op x0 (op (op x1 x2) x2))).symm : (op x0 (op (op x1 x2) x2)) = (d2 (op x2 (op x0 (op (op x1 x2) x2))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e28 x2 x0 x1)) : (d2 (op x2 (op x0 (op (op x1 x2) x2))) x2) = (d2 (i1 x0 x2) x2)))
  have e100 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => ((((e44 x0 x1).symm : (op (op x0 x1) x1) = (d2 (d2 x0 x1) (d1 x0 x1))).trans ((congrArg (fun (h : M) => (d2 (d2 x0 x1) (d1 h x1))) (e23 x1 x0).symm) : (d2 (d2 x0 x1) (d1 x0 x1)) = (d2 (d2 x0 x1) (d1 (op x1 (d2 x0 x1)) x1)))).trans ((e54 x2 x1 (d2 x0 x1)).symm : (d2 (d2 x0 x1) (d1 (op x1 (d2 x0 x1)) x1)) = (op (op x2 x1) x1)))
  have e104 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (d2 x2 (d1 (op x0 x2) x0)))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e54 x0 x0 x2).symm) : (op x0 (op x1 (d2 x2 (d1 (op x0 x2) x0)))) = (op x0 (op x1 (op (op x0 x0) x0)))).trans ((e28 x0 x1 x0) : (op x0 (op x1 (op (op x0 x0) x0))) = (i1 x1 x0)))
  have e116 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x2)) (d2 x1 x2)) = (op x1 (d2 x1 x2)) := fun x0 x1 x2 => (((e100 x2 (d2 x1 x2) x0).symm : (op (op x0 (d2 x1 x2)) (d2 x1 x2)) = (op (op x2 (d2 x1 x2)) (d2 x1 x2))).trans ((congrArg (fun (h : M) => (op h (d2 x1 x2))) (e23 x2 x1)) : (op (op x2 (d2 x1 x2)) (d2 x1 x2)) = (op x1 (d2 x1 x2))))
  have e143 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 (d1 (op x2 x1) x2))) = (d2 (i1 x0 x2) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e54 x0 x2 x1).symm) : (op x0 (d2 x1 (d1 (op x2 x1) x2))) = (op x0 (op (op x0 x2) x2))).trans ((e71 x0 x0 x2) : (op x0 (op (op x0 x2) x2)) = (d2 (i1 x0 x2) x2)))
  have e413 : ∀ (x0 x1 x2 : M), (i1 (op x0 (d2 x1 (d1 (op x2 x1) x2))) x2) = (i1 x1 x2) := fun x0 x1 x2 => ((((e104 x2 (op x0 (d2 x1 (d1 (op x2 x1) x2))) x1).symm : (i1 (op x0 (d2 x1 (d1 (op x2 x1) x2))) x2) = (op x2 (op (op x0 (d2 x1 (d1 (op x2 x1) x2))) (d2 x1 (d1 (op x2 x1) x2))))).trans ((congrArg (fun (h : M) => (op x2 h)) (e116 x0 x1 (d1 (op x2 x1) x2))) : (op x2 (op (op x0 (d2 x1 (d1 (op x2 x1) x2))) (d2 x1 (d1 (op x2 x1) x2)))) = (op x2 (op x1 (d2 x1 (d1 (op x2 x1) x2)))))).trans ((e104 x2 x1 x1) : (op x2 (op x1 (d2 x1 (d1 (op x2 x1) x2)))) = (i1 x1 x2)))
  have e1299 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 (d2 (i1 x2 x1) x1) x1) := fun x0 x1 x2 => (((e413 x2 x0 x1).symm : (i1 x0 x1) = (i1 (op x2 (d2 x0 (d1 (op x1 x0) x1))) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e143 x2 x0 x1)) : (i1 (op x2 (d2 x0 (d1 (op x1 x0) x1))) x1) = (i1 (d2 (i1 x2 x1) x1) x1)))
  have e1300 : ∀ (x0 x1 x2 : M), (i1 (d2 (i1 x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((e1299 (d1 x2 x1) x1 x0).symm : (i1 (d2 (i1 x0 x1) x1) x1) = (i1 (d1 x2 x1) x1)).trans ((e14 x2 x1) : (i1 (d1 x2 x1) x1) = x2))
  intro ua ub
  exact (e1300 ua ua ua).symm.trans (e1300 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x0) (op x0 x0))) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
