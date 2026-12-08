import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) x0) x1)) (op (op x3 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) x0) x1)) (op (op x3 x1) x1))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op (op c911 c910) c900) c910)) = (op c901 (op (op (op c911 c910) c901) c910)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 x0) x1) x0)) (op (op x3 x0) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 x0) x1) x0)) (op (op x3 x0) x0))) = x1)
    have s2_4 : (op c900 (op (op (op c911 c910) c900) c910)) = (op c901 (op (op (op c911 c910) c901) c910)) := (hyp : (op c900 (op (op (op c911 c910) c900) c910)) = (op c901 (op (op (op c911 c910) c901) c910)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911 c900).symm : c900 = (op c910 (op (op c900 (op (op (op c911 c910) c900) c910)) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c910) c910)))) s2_4) : (op c910 (op (op c900 (op (op (op c911 c910) c900) c910)) (op (op c900 c910) c910))) = (op c910 (op (op c901 (op (op (op c911 c910) c901) c910)) (op (op c900 c910) c910))))).trans ((s2_3 c910 c901 c911 c900) : (op c910 (op (op c901 (op (op (op c911 c910) c901) c910)) (op (op c900 c910) c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op (op x2 x1) (i1 x3 x1 x2)) x1)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op (op x2 x1) x0) x1))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op (op x2 x1) x0) x1))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op (op x2 x1) x0) x1)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op (op x2 x1) x0) x1)) x1 x2) x0 (e2 x1 x2 (op x0 (op (op (op x2 x1) x0) x1)))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op (op (op x2 x0) x1) x0)) (op (op x3 x0) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 (op (op (op x2 x0) x1) x0)) (op (op x3 x0) x0))) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op (op x1 x2) x0) x2)) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op (op (op x1 x2) x0) x2)) x2 x1) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2 x1) (op (op (op x1 x2) (i1 x3 x2 x1)) x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2 x1)) (fun (h : M) => ⟨(op h (op (op (op x1 x2) h) x2)), (e6 h x1 x2)⟩) (op (i1 x3 x2 x1) (op (op (op x1 x2) (i1 x3 x2 x1)) x2)) x3 (e6 (i1 x3 x2 x1) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op (op x1 x2) x0) x2)) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x1 x2) x0) x2)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x2) x0) x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op (op x1 x2) x0) x2)) = (d1 x0 x1 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op x0 (op (op (op x1 x2) x0) x2)) x2 x1)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op (op (op x1 x2) x0) x2)) x2 x1) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x2 x1) : (d1 (i1 x0 x1 x2) x2 x1) = (op (i1 x0 x1 x2) (op (op (op x2 x1) (i1 x0 x1 x2)) x1))).trans ((e7 x2 x1 x0) : (op (i1 x0 x1 x2) (op (op (op x2 x1) (i1 x0 x1 x2)) x1)) = x0))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (d1 x1 x2 x0) (op (op x3 x0) x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x3 x0) x0)))) (e9 x1 x2 x0).symm) : (op x0 (op (d1 x1 x2 x0) (op (op x3 x0) x0))) = (op x0 (op (op x1 (op (op (op x2 x0) x1) x0)) (op (op x3 x0) x0)))).trans ((e4 x0 x1 x2 x3) : (op x0 (op (op x1 (op (op (op x2 x0) x1) x0)) (op (op x3 x0) x0))) = x1))
  have e17 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op x0 x4) x2 x0) (op (op x3 x0) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2 x0) (op (op x3 x0) x0)), (e16 x0 h x2 x3)⟩) (op (d1 (op x0 x4) x2 x0) (op (op x3 x0) x0)) x4 (e16 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) (op (op x0 x1) x1)) = (d2 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op (d1 x0 x0 x1) (op (op x0 x1) x1)) = (d2 x0 x1))
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1 x0) (op (op x1 x0) x0)))).trans ((e16 x0 x1 x1 x1) : (op x0 (op (d1 x1 x1 x0) (op (op x1 x0) x0))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1) x0) (op (op (op x0 x1) x0) x0))).trans ((e17 x0 (op x0 x1) (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1) x0) (op (op (op x0 x1) x0) x0)) = x1))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op x0 x1) x2 x0) (op (op x3 x0) x0)) = x1 := fun x0 x1 x2 x3 => ((e17 x0 x2 x3 x1) : (op (d1 (op x0 x1) x2 x0) (op (op x3 x0) x0)) = x1)
  have e23 : ∀ (x0 x2 x3 x4 : M), (d1 (op x0 (op x4 (op (op x3 x0) x0))) x2 x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op h (op (op x3 x0) x0)))) (fun (h : M) => ⟨(d1 h x2 x0), (e16 x0 h x2 x3)⟩) (d1 (op x0 (op x4 (op (op x3 x0) x0))) x2 x0) x4 (e16 x0 (op x0 (op x4 (op (op x3 x0) x0))) x2 x3)
  have e24 : ∀ (x0 x1 x2 x3 : M), (d1 (op x0 (op x1 (op (op x2 x0) x0))) x3 x0) = x1 := fun x0 x1 x2 x3 => ((e23 x0 x3 x2 x1) : (d1 (op x0 (op x1 (op (op x2 x0) x0))) x3 x0) = x1)
  have e59 : ∀ (x0 x1 x2 : M), (d1 (op x0 (d1 x0 x1 x0)) x2 x0) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 h) x2 x0)) (e9 x0 x1 x0).symm) : (d1 (op x0 (d1 x0 x1 x0)) x2 x0) = (d1 (op x0 (op x0 (op (op (op x1 x0) x0) x0))) x2 x0)).trans ((e24 x0 x0 (op x1 x0) x2) : (d1 (op x0 (op x0 (op (op (op x1 x0) x0) x0))) x2 x0) = x0))
  have e61 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x2 x0 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op (d1 x0 x3 x2) (op (op x0 x2) x2))) x1 x2)).trans ((e24 x2 (d1 x0 x3 x2) x0 x1) : (d1 (op x2 (op (d1 x0 x3 x2) (op (op x0 x2) x2))) x1 x2) = (d1 x0 x3 x2)))
  have e65 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => ((((e24 x1 (d1 x0 x0 x1) x0 x2).symm : (d1 x0 x0 x1) = (d1 (op x1 (op (d1 x0 x0 x1) (op (op x0 x1) x1))) x2 x1)).trans ((congrArg (fun (h : M) => (d1 (op x1 h) x2 x1)) (e19 x0 x1)) : (d1 (op x1 (op (d1 x0 x0 x1) (op (op x0 x1) x1))) x2 x1) = (d1 (op x1 (d2 x0 x1)) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e20 x1 x0)) : (d1 (op x1 (d2 x0 x1)) x2 x1) = (d1 x0 x2 x1)))
  have e71 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x2 x3)) (e61 x0 x3 x2 x1).symm) : (i1 (d1 x0 x1 x2) x2 x3) = (i1 (d1 x0 x3 x2) x2 x3)).trans ((e10 x0 x3 x2) : (i1 (d1 x0 x3 x2) x2 x3) = x0))
  have e72 : ∀ (x0 x1 x2 x3 : M), (d1 (i1 x0 x1 x2) x3 x1) = x0 := fun x0 x1 x2 x3 => (((e61 (i1 x0 x1 x2) x2 x1 x3).symm : (d1 (i1 x0 x1 x2) x3 x1) = (d1 (i1 x0 x1 x2) x2 x1)).trans ((e11 x0 x1 x2) : (d1 (i1 x0 x1 x2) x2 x1) = x0))
  have e82 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (op x0 (op (op x2 x0) x0)) := fun x0 x1 x2 => (((e22 x0 (d1 x0 x1 x0) x0 x2).symm : (d1 x0 x1 x0) = (op (d1 (op x0 (d1 x0 x1 x0)) x0 x0) (op (op x2 x0) x0))).trans ((congrArg (fun (h : M) => (op h (op (op x2 x0) x0))) (e59 x0 x1 x0)) : (op (d1 (op x0 (d1 x0 x1 x0)) x0 x0) (op (op x2 x0) x0)) = (op x0 (op (op x2 x0) x0))))
  have e83 : ∀ (x0 x1 x2 : M), (i1 x0 x0 x1) = (op x0 (d1 x0 x2 x0)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x0 x1)) (e59 x0 x2 x0).symm) : (i1 x0 x0 x1) = (i1 (d1 (op x0 (d1 x0 x2 x0)) x0 x0) x0 x1)).trans ((e71 (op x0 (d1 x0 x2 x0)) x0 x0 x1) : (i1 (d1 (op x0 (d1 x0 x2 x0)) x0 x0) x0 x1) = (op x0 (d1 x0 x2 x0))))
  have e91 : ∀ (x0 x1 : M), (i1 x0 x0 x1) = (op x0 (d1 x0 x0 x0)) := fun x0 x1 => (((e83 x0 x1 x0) : (i1 x0 x0 x1) = (op x0 (d1 x0 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e65 x0 x0 x0).symm) : (op x0 (d1 x0 x0 x0)) = (op x0 (d1 x0 x0 x0))))
  have e103 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = (d1 x0 x0 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op (op x1 x0) x0))) (e72 x0 x0 x0 x0).symm) : (op x0 (op (op x1 x0) x0)) = (op (d1 (i1 x0 x0 x0) x0 x0) (op (op x1 x0) x0))).trans ((congrArg (fun (h : M) => (op (d1 h x0 x0) (op (op x1 x0) x0))) (e91 x0 x0)) : (op (d1 (i1 x0 x0 x0) x0 x0) (op (op x1 x0) x0)) = (op (d1 (op x0 (d1 x0 x0 x0)) x0 x0) (op (op x1 x0) x0)))).trans ((e22 x0 (d1 x0 x0 x0) x0 x1) : (op (d1 (op x0 (d1 x0 x0 x0)) x0 x0) (op (op x1 x0) x0)) = (d1 x0 x0 x0)))
  have e113 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d2 (d1 x1 x2 x1) x1) := fun x0 x1 x2 => (((e21 x1 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op x1 (op (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e82 x1 x2 x0).symm) : (d2 (op x1 (op (op x0 x1) x1)) x1) = (d2 (d1 x1 x2 x1) x1)))
  have e130 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 (d1 x1 x1 x1) x1) := fun x0 x1 => (((e21 x1 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op x1 (op (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e103 x1 x0)) : (d2 (op x1 (op (op x0 x1) x1)) x1) = (d2 (d1 x1 x1 x1) x1)))
  have e174 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (op (op x2 x1) x1) := fun x0 x1 x2 => (((e113 x0 x1 x1) : (op (op x0 x1) x1) = (d2 (d1 x1 x1 x1) x1)).trans ((e130 x2 x1).symm : (d2 (d1 x1 x1 x1) x1) = (op (op x2 x1) x1)))
  have e187 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) x2)) = (op x3 (op (op x1 x2) x2)) := fun x0 x1 x2 x3 => ((((e24 x2 (op x0 (op (op x1 x2) x2)) x1 x0).symm : (op x0 (op (op x1 x2) x2)) = (d1 (op x2 (op (op x0 (op (op x1 x2) x2)) (op (op x1 x2) x2))) x0 x2)).trans ((congrArg (fun (h : M) => (d1 (op x2 h) x0 x2)) (e174 x3 (op (op x1 x2) x2) x0).symm) : (d1 (op x2 (op (op x0 (op (op x1 x2) x2)) (op (op x1 x2) x2))) x0 x2) = (d1 (op x2 (op (op x3 (op (op x1 x2) x2)) (op (op x1 x2) x2))) x0 x2))).trans ((e24 x2 (op x3 (op (op x1 x2) x2)) x1 x0) : (d1 (op x2 (op (op x3 (op (op x1 x2) x2)) (op (op x1 x2) x2))) x0 x2) = (op x3 (op (op x1 x2) x2))))
  have e2504 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e24 x0 x0 x0 x0).symm : x0 = (d1 (op x0 (op x0 (op (op x0 x0) x0))) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x0 x0)) (e187 x1 x0 x0 x0).symm) : (d1 (op x0 (op x0 (op (op x0 x0) x0))) x0 x0) = (d1 (op x0 (op x1 (op (op x0 x0) x0))) x0 x0))).trans ((e24 x0 x1 x0 x0) : (d1 (op x0 (op x1 (op (op x0 x0) x0))) x0 x0) = x1))
  intro ua ub
  exact (e2504 ua ua).symm.trans (e2504 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) x0) x1)) (op (op x3 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
