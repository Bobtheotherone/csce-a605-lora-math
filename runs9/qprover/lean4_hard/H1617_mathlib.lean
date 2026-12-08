import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x1 (op x2 (op x0 x1))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x1 (op x2 (op x0 x1))) x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x0 (op x2 (op x1 x0))) x0))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c900 c910) (op (op c910 (op c900 (op c900 c910))) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c910 (op c900 (op c900 c910))) c910)))) s2_4) : (op c910 (op (op c900 c910) (op (op c910 (op c900 (op c900 c910))) c910))) = (op c910 (op (op c901 c910) (op (op c910 (op c900 (op c900 c910))) c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c901 c910) (op (op c910 (op c900 h)) c910)))) s2_4) : (op c910 (op (op c901 c910) (op (op c910 (op c900 (op c900 c910))) c910))) = (op c910 (op (op c901 c910) (op (op c910 (op c900 (op c901 c910))) c910))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op c901 c910) (op (op c910 (op c900 (op c901 c910))) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x0 (op x2 (op x1 x0))) x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s4_11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x0 h) x0)))) (s4_6 x2 (op x1 x0)).symm) : (op x0 (op (op x1 x0) (op (op x0 x2) x0))) = (op x0 (op (op x1 x0) (op (op x0 (op (i1 x2 (op x1 x0)) (op x1 x0))) x0)))).trans ((s4_5 x0 x1 (i1 x2 (op x1 x0))) : (op x0 (op (op x1 x0) (op (op x0 (op (i1 x2 (op x1 x0)) (op x1 x0))) x0))) = x1))
    have s4_20 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (s4_11 x0 x2 x0).symm) : (op x0 (op (op x1 x0) (op x2 x0))) = (op x0 (op (op x1 x0) (op (op x0 (op (op x2 x0) (op (op x0 x0) x0))) x0)))).trans ((s4_11 x0 x1 (op (op x2 x0) (op (op x0 x0) x0))) : (op x0 (op (op x1 x0) (op (op x0 (op (op x2 x0) (op (op x0 x0) x0))) x0))) = x1))
    have s4_22 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) h))) (s4_6 x2 x0).symm) : (op x0 (op (op x1 x0) x2)) = (op x0 (op (op x1 x0) (op (i1 x2 x0) x0)))).trans ((s4_20 x0 x1 (i1 x2 x0)) : (op x0 (op (op x1 x0) (op (i1 x2 x0) x0))) = x1))
    have s4_31 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_22 (op x2 x0) x1 x0).symm) : (op x0 x1) = (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0)))).trans ((s4_22 x0 x2 (op (op x1 (op x2 x0)) x0)) : (op x0 (op (op x2 x0) (op (op x1 (op x2 x0)) x0))) = x2))
    exact (((s4_31 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_31 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op x1 (i2 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x1 x0) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x1 x0) x1) x0 (e4 x1 (op x1 x0))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x0 (op x2 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op x0 (op x2 (op x1 x0))) x0))) = x1)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e11 : ∀ (x0 x1 : M), (op x0 (i2 x1 x0)) = x1 := fun x0 x1 => ((e4 x0 x1) : (op x0 (i2 x1 x0)) = x1)
  have e12 : ∀ (x0 x1 : M), (i2 (op x0 x1) x0) = x1 := fun x0 x1 => ((e5 x1 x0) : (i2 (op x0 x1) x0) = x1)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op x1 (op x2 x0))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (op x2 x0))), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op x0 (op x1 (op x2 x0))) = (d1 x0 x1 x2))
  have e33 : ∀ (x0 x1 x2 : M), (d1 x0 (i1 x1 (op x2 x0)) x2) = (op x0 x1) := fun x0 x1 x2 => (((e25 x0 (i1 x1 (op x2 x0)) x2).symm : (d1 x0 (i1 x1 (op x2 x0)) x2) = (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e9 x1 (op x2 x0))) : (op x0 (op (i1 x1 (op x2 x0)) (op x2 x0))) = (op x0 x1)))
  have e36 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1) x2 x1) = (op (i2 x0 x1) (op x2 x0)) := fun x0 x1 x2 => (((e25 (i2 x0 x1) x2 x1).symm : (d1 (i2 x0 x1) x2 x1) = (op (i2 x0 x1) (op x2 (op x1 (i2 x0 x1))))).trans ((congrArg (fun (h : M) => (op (i2 x0 x1) (op x2 h))) (e11 x1 x0)) : (op (i2 x0 x1) (op x2 (op x1 (i2 x0 x1)))) = (op (i2 x0 x1) (op x2 x0))))
  have e247 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x0) (d1 x0 x2 x1)) = x1 := fun x0 x1 x2 => ((((e25 x0 (op x1 x0) (d1 x0 x2 x1)).symm : (d1 x0 (op x1 x0) (d1 x0 x2 x1)) = (op x0 (op (op x1 x0) (op (d1 x0 x2 x1) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op h x0)))) (e25 x0 x2 x1).symm) : (op x0 (op (op x1 x0) (op (d1 x0 x2 x1) x0))) = (op x0 (op (op x1 x0) (op (op x0 (op x2 (op x1 x0))) x0))))).trans ((e8 x0 x1 x2) : (op x0 (op (op x1 x0) (op (op x0 (op x2 (op x1 x0))) x0))) = x1))
  have e253 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x0) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 (op x1 x0) h)) (e33 x0 x2 x1).symm) : (d1 x0 (op x1 x0) (op x0 x2)) = (d1 x0 (op x1 x0) (d1 x0 (i1 x2 (op x1 x0)) x1))).trans ((e247 x0 x1 (i1 x2 (op x1 x0))) : (d1 x0 (op x1 x0) (d1 x0 (i1 x2 (op x1 x0)) x1)) = x1))
  have e268 : ∀ (x0 x2 x3 : M), (op (d1 x0 x3 (op x0 x2)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 x0 h (op x0 x2))) (fun (h : M) => ⟨(op h x0), (e253 x0 h x2)⟩) (op (d1 x0 x3 (op x0 x2)) x0) x3 (e253 x0 (d1 x0 x3 (op x0 x2)) x2)
  have e269 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 (op x0 x2)) x0) = x1 := fun x0 x1 x2 => ((e268 x0 x2 x1) : (op (d1 x0 x1 (op x0 x2)) x0) = x1)
  have e272 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x0) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 (op x1 x0) h)) (e11 x0 x2).symm) : (d1 x0 (op x1 x0) x2) = (d1 x0 (op x1 x0) (op x0 (i2 x2 x0)))).trans ((e253 x0 x1 (i2 x2 x0)) : (d1 x0 (op x1 x0) (op x0 (i2 x2 x0))) = x1))
  obtain ⟨d2, e294⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x1 x0 (op x1 x0)) := ⟨fun x0 x1 => (d1 x1 x0 (op x1 x0)), fun x0 x1 => rfl⟩
  have e296 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e294 x0 x1)) : (op (d2 x0 x1) x1) = (op (d1 x1 x0 (op x1 x0)) x1)).trans ((e269 x1 x0 x0) : (op (d1 x1 x0 (op x1 x0)) x1) = x0))
  have e334 : ∀ (x0 x1 : M), (i2 x0 (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h (d2 x0 x1))) (e296 x0 x1).symm) : (i2 x0 (d2 x0 x1)) = (i2 (op (d2 x0 x1) x1) (d2 x0 x1))).trans ((e12 (d2 x0 x1) x1) : (i2 (op (d2 x0 x1) x1) (d2 x0 x1)) = x1))
  have e393 : ∀ (x0 x1 x2 : M), (d1 (i2 x0 x1) x0 x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (i2 x0 x1) h x2)) (e11 x1 x0).symm) : (d1 (i2 x0 x1) x0 x2) = (d1 (i2 x0 x1) (op x1 (i2 x0 x1)) x2)).trans ((e272 (i2 x0 x1) x1 x2) : (d1 (i2 x0 x1) (op x1 (i2 x0 x1)) x2) = x1))
  have e407 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d2 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h x2)) (e296 x1 x0).symm) : (d1 x0 x1 x2) = (d1 x0 (op (d2 x1 x0) x0) x2)).trans ((e272 x0 (d2 x1 x0) x2) : (d1 x0 (op (d2 x1 x0) x0) x2) = (d2 x1 x0)))
  have e423 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x0 x0)) = x1 := fun x0 x1 => (((e36 x0 x1 x0).symm : (op (i2 x0 x1) (op x0 x0)) = (d1 (i2 x0 x1) x0 x1)).trans ((e393 x0 x1 x1) : (d1 (i2 x0 x1) x0 x1) = x1))
  have e447 : ∀ (x0 x1 : M), (op x0 x0) = (i2 x1 (i2 x0 x1)) := fun x0 x1 => (((e12 (i2 x0 x1) (op x0 x0)).symm : (op x0 x0) = (i2 (op (i2 x0 x1) (op x0 x0)) (i2 x0 x1))).trans ((congrArg (fun (h : M) => (i2 h (i2 x0 x1))) (e423 x0 x1)) : (i2 (op (i2 x0 x1) (op x0 x0)) (i2 x0 x1)) = (i2 x1 (i2 x0 x1))))
  have e448 : ∀ (x0 x1 : M), (d2 (i2 x0 x1) x0) = (op x0 x1) := fun x0 x1 => ((((e407 x0 (i2 x0 x1) x0).symm : (d2 (i2 x0 x1) x0) = (d1 x0 (i2 x0 x1) x0)).trans ((e25 x0 (i2 x0 x1) x0).symm : (d1 x0 (i2 x0 x1) x0) = (op x0 (op (i2 x0 x1) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e423 x0 x1)) : (op x0 (op (i2 x0 x1) (op x0 x0))) = (op x0 x1)))
  have e469 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e447 x0 x1)) : (d2 (op x0 x0) x1) = (d2 (i2 x1 (i2 x0 x1)) x1)).trans ((e448 x1 (i2 x0 x1)) : (d2 (i2 x1 (i2 x0 x1)) x1) = (op x1 (i2 x0 x1)))).trans ((e11 x1 x0) : (op x1 (i2 x0 x1)) = x0))
  have e473 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e12 x0 x0).symm : x0 = (i2 (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (i2 (op x0 x0) h)) (e469 x0 x1).symm) : (i2 (op x0 x0) x0) = (i2 (op x0 x0) (d2 (op x0 x0) x1)))).trans ((e334 (op x0 x0) x1) : (i2 (op x0 x0) (d2 (op x0 x0) x1)) = x1))
  intro ua ub
  exact (e473 ua ua).symm.trans (e473 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op x1 (op x2 (op x0 x1))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
