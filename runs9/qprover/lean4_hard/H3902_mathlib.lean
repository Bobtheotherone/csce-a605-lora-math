import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c910) (op c900 c911)) (op c910 c900)) = (op (op (op c910 c910) (op c901 c911)) (op c910 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x1)) x0) x0) = x1)
    have s2_4 : (op (op (op c910 c910) (op c900 c911)) (op c910 c900)) = (op (op (op c910 c910) (op c901 c911)) (op c910 c901)) := (hyp : (op (op (op c910 c910) (op c900 c911)) (op c910 c900)) = (op (op (op c910 c910) (op c901 c911)) (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op (op (op (op (op c910 c910) (op c900 c911)) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s2_4) : (op (op (op (op (op c910 c910) (op c900 c911)) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c910) (op c901 c911)) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c901 c911) : (op (op (op (op (op c910 c910) (op c901 c911)) (op c910 c901)) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x1) (op (i1 x3 x1 x2) x2)) (op x1 (i1 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x1) (op x0 x2)) (op x1 x0))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x1) (op x0 x2)) (op x1 x0))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) x1 x2) x0 (e2 x1 x2 (op (op (op x1 x1) (op x0 x2)) (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x0) (op x1 x2)) (op x0 x1)) x0) x0) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op (op x0 x0) (op x1 x2)) (op x0 x1)) x0 x2) = x1 := fun x0 x1 x2 => ((e3 x1 x0 x2) : (i1 (op (op (op x0 x0) (op x1 x2)) (op x0 x1)) x0 x2) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x1) (op x0 x2)) (op x1 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x1 x2)) (op x0 x1)) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op x0 x0) (op x1 x2)) (op x0 x1)) = (d1 x1 x0 x2))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) x1 x2)).trans ((e6 x1 x0 x2) : (i1 (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) x1 x2) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e9 x1 x0 x2).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) x1) x1)).trans ((e4 x1 x0 x2) : (op (op (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) x1) x1) = x0))
  have e18 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 x1) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e17 h x1 x2)⟩) (op (d1 (op x3 x1) x1 x2) x1) x3 (e17 (op x3 x1) x1 x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (d1 x0 x1 x0) x1) x1)).trans ((e17 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (d1 (op x0 x1) x1 (op x0 x1)) x1)).trans ((e18 x1 (op x0 x1) x0) : (op (d1 (op x0 x1) x1 (op x0 x1)) x1) = x0))
  have e24 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e17 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e17 (op (op x3 x1) x1) x1 x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e24 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e30 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2 x1) = (op (op (op x2 x2) x0) (op x2 (d2 x0 x1))) := fun x0 x1 x2 => (((e9 x2 (d2 x0 x1) x1).symm : (d1 (d2 x0 x1) x2 x1) = (op (op (op x2 x2) (op (d2 x0 x1) x1)) (op x2 (d2 x0 x1)))).trans ((congrArg (fun (h : M) => (op (op (op x2 x2) h) (op x2 (d2 x0 x1)))) (e21 x0 x1)) : (op (op (op x2 x2) (op (d2 x0 x1) x1)) (op x2 (d2 x0 x1))) = (op (op (op x2 x2) x0) (op x2 (d2 x0 x1)))))
  have e33 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) (op x1 x0)) = (op (op x1 x1) (op x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e9 x1 x0 x2).symm) : (d2 (d1 x0 x1 x2) (op x1 x0)) = (d2 (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) (op x1 x0))).trans ((e22 (op (op x1 x1) (op x0 x2)) (op x1 x0)) : (d2 (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) (op x1 x0)) = (op (op x1 x1) (op x0 x2))))
  have e48 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e25 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e51 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e48 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e240 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op x1 x2)) = (op (op x0 x0) (op x1 x3)) := fun x0 x1 x2 x3 => ((((e33 x1 x0 x2).symm : (op (op x0 x0) (op x1 x2)) = (d2 (d1 x1 x0 x2) (op x0 x1))).trans ((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e48 x1 x0 x3 x2).symm) : (d2 (d1 x1 x0 x2) (op x0 x1)) = (d2 (d1 x1 x0 x3) (op x0 x1)))).trans ((e33 x1 x0 x3) : (d2 (d1 x1 x0 x3) (op x0 x1)) = (op (op x0 x0) (op x1 x3))))
  have e267 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) = (d1 x0 x0 x0) := fun x0 x1 => (((e240 (op x0 x0) x0 x0 x1).symm : (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) = (op (op (op x0 x0) (op x0 x0)) (op x0 x0))).trans ((e9 x0 x0 x0) : (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) = (d1 x0 x0 x0)))
  have e1009 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 x1)) (op x0 x2)) = (d1 x0 x0 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x0 x2))) (e240 x0 x0 x0 x1).symm) : (op (op (op x0 x0) (op x0 x1)) (op x0 x2)) = (op (op (op x0 x0) (op x0 x0)) (op x0 x2))).trans ((e267 x0 x2) : (op (op (op x0 x0) (op x0 x0)) (op x0 x2)) = (d1 x0 x0 x0)))
  have e5487 : ∀ (x0 x1 : M), (d1 (d2 (op x0 x0) x1) x0 x1) = (d1 x0 x0 x0) := fun x0 x1 => ((((e30 (op x0 x0) x1 x0) : (d1 (d2 (op x0 x0) x1) x0 x1) = (op (op (op x0 x0) (op x0 x0)) (op x0 (d2 (op x0 x0) x1)))).trans ((e240 (op x0 x0) x0 (d2 (op x0 x0) x1) x0) : (op (op (op x0 x0) (op x0 x0)) (op x0 (d2 (op x0 x0) x1))) = (op (op (op x0 x0) (op x0 x0)) (op x0 x0)))).trans ((e1009 x0 x0 x0) : (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) = (d1 x0 x0 x0)))
  have e5604 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x0 := fun x0 x1 => ((((e51 (d2 (op x0 x0) x1) x0 x1 x0).symm : (d2 (op x0 x0) x1) = (i1 (d1 (d2 (op x0 x0) x1) x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e5487 x0 x1)) : (i1 (d1 (d2 (op x0 x0) x1) x0 x1) x0 x0) = (i1 (d1 x0 x0 x0) x0 x0))).trans ((e51 x0 x0 x0 x0) : (i1 (d1 x0 x0 x0) x0 x0) = x0))
  have e5626 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => (((e21 (op x0 x0) x1).symm : (op x0 x0) = (op (d2 (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e5604 x0 x1)) : (op (d2 (op x0 x0) x1) x1) = (op x0 x1)))
  have e5844 : ∀ (x0 x1 x2 : M), (d1 x0 x0 x0) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((((e1009 x0 x0 x1).symm : (d1 x0 x0 x0) = (op (op (op x0 x0) (op x0 x0)) (op x0 x1))).trans ((congrArg (fun (h : M) => (op h (op x0 x1))) (e5626 (op x0 x0) (op x1 x2))) : (op (op (op x0 x0) (op x0 x0)) (op x0 x1)) = (op (op (op x0 x0) (op x1 x2)) (op x0 x1)))).trans ((e9 x0 x1 x2) : (op (op (op x0 x0) (op x1 x2)) (op x0 x1)) = (d1 x1 x0 x2)))
  have e6431 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e51 x0 x1 x0 x0).symm : x0 = (i1 (d1 x0 x1 x0) x1 x0)).trans ((congrArg (fun (h : M) => (i1 h x1 x0)) (e5844 x1 x0 x0).symm) : (i1 (d1 x0 x1 x0) x1 x0) = (i1 (d1 x1 x1 x1) x1 x0))).trans ((e51 x1 x1 x1 x0) : (i1 (d1 x1 x1 x1) x1 x0) = x1))
  intro ua ub
  exact (e6431 ua ua).symm.trans (e6431 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x1) (op x0 x2)) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
