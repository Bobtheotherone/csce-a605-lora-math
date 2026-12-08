import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op x2 (op x3 (op x1 x2)))))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op x2 (op x3 (op x1 x2))))))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x2))))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x2))))))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op c910 (op c910 (op c910 (op (op c900 c910) (op c900 (op c900 (op c910 c900)))))))).trans ((congrArg (fun (h : M) => (op c910 (op c910 (op c910 (op h (op c900 (op c900 (op c910 c900)))))))) s2_4) : (op c910 (op c910 (op c910 (op (op c900 c910) (op c900 (op c900 (op c910 c900))))))) = (op c910 (op c910 (op c910 (op (op c901 c910) (op c900 (op c900 (op c910 c900))))))))).trans ((s2_3 c910 c901 c900 c900) : (op c910 (op c910 (op c910 (op (op c901 c910) (op c900 (op c900 (op c910 c900))))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have j6 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c911 (op c910 c900))) = (op c901 (op c911 (op c910 c901))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x2))))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x2))))))) = x1)
    have s6_8 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
    have s6_18 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 x3))))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 h)))))) (s6_8 x3 (op x0 x2)).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 x3))))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op (i1 x3 (op x0 x2)) (op x0 x2)))))))).trans ((s6_7 x0 x1 x2 (i1 x3 (op x0 x2))) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op (i1 x3 (op x0 x2)) (op x0 x2))))))) = x1))
    have s6_35 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x0 x1))) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 h)))) (s6_18 (op x2 x0) x1 x0 x0).symm) : (op x0 (op x0 (op x0 x1))) = (op x0 (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) (op x0 x0))))))))).trans ((s6_18 x0 x2 (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) (op x0 x0)))) : (op x0 (op x0 (op x0 (op (op x2 x0) (op (op x2 x0) (op (op x2 x0) (op (op x1 (op x2 x0)) (op x0 x0)))))))) = x2))
    exact (((s6_35 c900 c900 c900).symm : c900 = (op c900 (op c900 (op c900 c900)))).trans ((s6_35 c900 c900 c901) : (op c900 (op c900 (op c900 c900))) = c901))
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i3 x3 x1 x2) (op x2 (op x1 (i3 x3 x1 x2)))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x2 (op x1 x0)))) (fun a b h => j6 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x2 (op x1 x0)))) (fun a b h => j6 x1 x2 a b h) x3)⟩
  have e7 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x2 (op x1 x0))) x1 x2) = x0 := fun x0 x1 x2 => j6 x1 x2 (i3 (op x0 (op x2 (op x1 x0))) x1 x2) x0 (e6 x1 x2 (op x0 (op x2 (op x1 x0))))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x2))))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x2))))))) = x1)
  have e14 : ∀ (x0 x1 x2 : M), (i3 (op x0 (op x1 (op x2 x0))) x2 x1) = x0 := fun x0 x1 x2 => ((e7 x0 x2 x1) : (i3 (op x0 (op x1 (op x2 x0))) x2 x1) = x0)
  have e23 : ∀ (x1 x2 x3 : M), (op (i3 x3 x2 x1) (op x1 (op x2 (i3 x3 x2 x1)))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i3 h x2 x1)) (fun (h : M) => ⟨(op h (op x1 (op x2 h))), (e14 h x1 x2)⟩) (op (i3 x3 x2 x1) (op x1 (op x2 (i3 x3 x2 x1)))) x3 (e14 (i3 x3 x2 x1) x1 x2)
  obtain ⟨d1, e24⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op x1 (op x2 x0))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (op x2 x0))), fun x0 x1 x2 => rfl⟩
  have e25 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e24 x0 x1 x2).symm : (op x0 (op x1 (op x2 x0))) = (d1 x0 x1 x2))
  have e27 : ∀ (x0 x1 x2 : M), (d1 (i3 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e24 (i3 x0 x1 x2) x2 x1) : (d1 (i3 x0 x1 x2) x2 x1) = (op (i3 x0 x1 x2) (op x2 (op x1 (i3 x0 x1 x2))))).trans ((e23 x2 x1 x0) : (op (i3 x0 x1 x2) (op x2 (op x1 (i3 x0 x1 x2)))) = x0))
  have e290 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x2 x3 x0))))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op (op x1 x0) h))))) (e25 x2 x3 x0).symm) : (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x2 x3 x0))))) = (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x2)))))))).trans ((e8 x0 x1 x2 x3) : (op x0 (op x0 (op x0 (op (op x1 x0) (op x2 (op x3 (op x0 x2))))))) = x1))
  have e291 : ∀ (x0 x2 x3 x4 : M), (op x0 (op x0 (op (op (op x0 x4) x0) (d1 x2 x3 x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op x0 (op (op h x0) (d1 x2 x3 x0)))), (e290 x0 h x2 x3)⟩) (op x0 (op x0 (op (op (op x0 x4) x0) (d1 x2 x3 x0)))) x4 (e290 x0 (op x0 x4) x2 x3)
  obtain ⟨d2, e292⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op x1 (op (op x0 x1) (d1 x0 x0 x1)))) := ⟨fun x0 x1 => (op x1 (op x1 (op (op x0 x1) (d1 x0 x0 x1)))), fun x0 x1 => rfl⟩
  have e294 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e292 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0)))))).trans ((e290 x0 x1 x1 x1) : (op x0 (op x0 (op x0 (op (op x1 x0) (d1 x1 x1 x0))))) = x1))
  have e296 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0)))) = x1 := fun x0 x1 x2 x3 => ((e291 x0 x2 x3 x1) : (op x0 (op x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0)))) = x1)
  obtain ⟨d5, e481⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op x1 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x1 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e482 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 x1))) = (d5 x1 x0) := fun x0 x1 => ((e481 x1 x0).symm : (op x0 (op x0 (op x0 x1))) = (d5 x1 x0))
  have e585 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d5 (d2 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e294 x0 x1).symm) : (op x0 (op x0 x1)) = (op x0 (op x0 (op x0 (d2 x1 x0))))).trans ((e482 x0 (d2 x1 x0)) : (op x0 (op x0 (op x0 (d2 x1 x0)))) = (d5 (d2 x1 x0) x0)))
  have e593 : ∀ (x0 x1 : M), (op x0 (d5 x1 x0)) = (d5 (op x0 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e482 x0 x1).symm) : (op x0 (d5 x1 x0)) = (op x0 (op x0 (op x0 (op x0 x1))))).trans ((e482 x0 (op x0 x1)) : (op x0 (op x0 (op x0 (op x0 x1)))) = (d5 (op x0 x1) x0)))
  have e983 : ∀ (x0 x1 x2 x3 : M), (d5 (d2 (op (op (op x0 x1) x0) (d1 x2 x3 x0)) x0) x0) = x1 := fun x0 x1 x2 x3 => (((e585 x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0))).symm : (d5 (d2 (op (op (op x0 x1) x0) (d1 x2 x3 x0)) x0) x0) = (op x0 (op x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0))))).trans ((e296 x0 x1 x2 x3) : (op x0 (op x0 (op (op (op x0 x1) x0) (d1 x2 x3 x0)))) = x1))
  have e990 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (d5 (d2 x4 x0) x0)) x0) (d1 x2 x3 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d5 (d2 h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 h) x0) (d1 x2 x3 x0)), (e983 x0 h x2 x3)⟩) (op (op (op x0 (d5 (d2 x4 x0) x0)) x0) (d1 x2 x3 x0)) x4 (e983 x0 (d5 (d2 x4 x0) x0) x2 x3)
  have e995 : ∀ (x0 x1 x2 x3 : M), (op (op (d5 x0 x1) x1) (d1 x2 x3 x1)) = x0 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op (d5 h x1) x1) (d1 x2 x3 x1))) (e294 x1 x0).symm) : (op (op (d5 x0 x1) x1) (d1 x2 x3 x1)) = (op (op (d5 (op x1 (d2 x0 x1)) x1) x1) (d1 x2 x3 x1))).trans ((congrArg (fun (h : M) => (op (op h x1) (d1 x2 x3 x1))) (e593 x1 (d2 x0 x1)).symm) : (op (op (d5 (op x1 (d2 x0 x1)) x1) x1) (d1 x2 x3 x1)) = (op (op (op x1 (d5 (d2 x0 x1) x1)) x1) (d1 x2 x3 x1)))).trans ((e990 x1 x2 x3 x0) : (op (op (op x1 (d5 (d2 x0 x1) x1)) x1) (d1 x2 x3 x1)) = x0))
  have e1098 : ∀ (x0 x1 x2 : M), (op (op (d5 x0 x1) x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (d5 x0 x1) x1) h)) (e27 x2 x1 x0).symm) : (op (op (d5 x0 x1) x1) x2) = (op (op (d5 x0 x1) x1) (d1 (i3 x2 x1 x0) x0 x1))).trans ((e995 x0 x1 (i3 x2 x1 x0) x0) : (op (op (d5 x0 x1) x1) (d1 (i3 x2 x1 x0) x0 x1)) = x0))
  have e1459 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e294 (op (d5 x1 x0) x0) x0).symm : x0 = (op (op (d5 x1 x0) x0) (d2 x0 (op (d5 x1 x0) x0)))).trans ((e1098 x1 x0 (d2 x0 (op (d5 x1 x0) x0))) : (op (op (d5 x1 x0) x0) (d2 x0 (op (d5 x1 x0) x0))) = x1))
  intro ua ub
  exact (e1459 ua ua).symm.trans (e1459 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x1 (op (op x0 x1) (op x2 (op x3 (op x1 x2)))))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
