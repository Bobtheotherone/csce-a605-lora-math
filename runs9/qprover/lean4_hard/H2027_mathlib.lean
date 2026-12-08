import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x0)) (op x2 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x0)) (op x2 x3))) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 (op c900 c900)) = (op c901 (op c901 c901)) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x3))) x0) x0) = x1)
    have s2_4 : (op c900 (op c900 c900)) = (op c901 (op c901 c901)) := (hyp : (op c900 (op c900 c900)) = (op c901 (op c901 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op c900 (op (op c900 (op c900 c900)) (op c900 c900))) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op c900 (op h (op c900 c900))) c900) c900)) s2_4) : (op (op (op c900 (op (op c900 (op c900 c900)) (op c900 c900))) c900) c900) = (op (op (op c900 (op (op c901 (op c901 c901)) (op c900 c900))) c900) c900))).trans ((s2_3 c900 c901 c900 c900) : (op (op (op c900 (op (op c901 (op c901 c901)) (op c900 c900))) c900) c900) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (op (i1 x1) (i1 x1))) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x0))) (fun a b h => j2 a b h) x1)⟩
  have j6 : ∀ (c910 c900 c901 : M), (op (op c900 c900) c910) = (op (op c901 c901) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s6_7 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x3))) x0) x0) = x1)
    have s6_8 : ∀ (x0 : M), (op (i1 x0) (op (i1 x0) (i1 x0))) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (op (i1 x0) (i1 x0))) = x0)
    have s6_12 : (op (op c900 c900) c910) = (op (op c901 c901) c910) := (hyp : (op (op c900 c900) c910) = (op (op c901 c901) c910))
    have s6_13 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x2 x3))) x0) x0) = (i1 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op h (op x2 x3))) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 (op x1 (op x2 x3))) x0) x0) = (op (op (op x0 (op (op (i1 x1) (op (i1 x1) (i1 x1))) (op x2 x3))) x0) x0)).trans ((s6_7 x0 (i1 x1) x2 x3) : (op (op (op x0 (op (op (i1 x1) (op (i1 x1) (i1 x1))) (op x2 x3))) x0) x0) = (i1 x1)))
    have s6_15 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (i1 (i1 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (s6_8 x1).symm) : (op (op (op x0 x1) x0) x0) = (op (op (op x0 (op (i1 x1) (op (i1 x1) (i1 x1)))) x0) x0)).trans ((s6_13 x0 (i1 x1) (i1 x1) (i1 x1)) : (op (op (op x0 (op (i1 x1) (op (i1 x1) (i1 x1)))) x0) x0) = (i1 (i1 x1))))
    have s6_16 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) x0) x0)) (s6_8 x2).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op x1 (op (i1 x2) (op (i1 x2) (i1 x2))))) x0) x0)).trans ((s6_13 x0 x1 (i1 x2) (op (i1 x2) (i1 x2))) : (op (op (op x0 (op x1 (op (i1 x2) (op (i1 x2) (i1 x2))))) x0) x0) = (i1 x1)))
    have s6_26 : ∀ (x0 x1 : M), (i1 (i1 (op x0 x1))) = (i1 x0) := fun x0 x1 => (((s6_15 x0 (op x0 x1)).symm : (i1 (i1 (op x0 x1))) = (op (op (op x0 (op x0 x1)) x0) x0)).trans ((s6_16 x0 x0 x1) : (op (op (op x0 (op x0 x1)) x0) x0) = (i1 x0)))
    have s6_27 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x0 := fun x0 x1 => ((((((s6_8 (i1 (op x0 x1))).symm : (i1 (op x0 x1)) = (op (i1 (i1 (op x0 x1))) (op (i1 (i1 (op x0 x1))) (i1 (i1 (op x0 x1)))))).trans ((congrArg (fun (h : M) => (op h (op (i1 (i1 (op x0 x1))) (i1 (i1 (op x0 x1)))))) (s6_26 x0 x1)) : (op (i1 (i1 (op x0 x1))) (op (i1 (i1 (op x0 x1))) (i1 (i1 (op x0 x1))))) = (op (i1 x0) (op (i1 (i1 (op x0 x1))) (i1 (i1 (op x0 x1))))))).trans ((congrArg (fun (h : M) => (op (i1 x0) (op h (i1 (i1 (op x0 x1)))))) (s6_26 x0 x1)) : (op (i1 x0) (op (i1 (i1 (op x0 x1))) (i1 (i1 (op x0 x1))))) = (op (i1 x0) (op (i1 x0) (i1 (i1 (op x0 x1))))))).trans ((congrArg (fun (h : M) => (op (i1 x0) (op (i1 x0) h))) (s6_26 x0 x1)) : (op (i1 x0) (op (i1 x0) (i1 (i1 (op x0 x1))))) = (op (i1 x0) (op (i1 x0) (i1 x0))))).trans ((s6_8 x0) : (op (i1 x0) (op (i1 x0) (i1 x0))) = x0))
    have s6_34 : (op c900 c900) = (op c901 c901) := ((((s6_27 (op c900 c900) c910).symm : (op c900 c900) = (i1 (op (op c900 c900) c910))).trans ((congrArg (fun (h : M) => (i1 h)) s6_12) : (i1 (op (op c900 c900) c910)) = (i1 (op (op c901 c901) c910)))).trans ((s6_27 (op c901 c901) c910) : (i1 (op (op c901 c901) c910)) = (op c901 c901)))
    have s6_39 : c900 = c901 := ((((s6_27 c900 c900).symm : c900 = (i1 (op c900 c900))).trans ((congrArg (fun (h : M) => (i1 h)) s6_34) : (i1 (op c900 c900)) = (i1 (op c901 c901)))).trans ((s6_27 c901 c901) : (i1 (op c901 c901)) = c901))
    exact (s6_39 : c900 = c901)
  obtain ⟨i3, e6⟩ : ∃ i3 : M → M → M, ∀ (x1 x2 : M), (op (op (i3 x2 x1) (i3 x2 x1)) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 x0) x1)) (fun a b h => j6 x1 a b h) x2)⟩
  have e10 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x3))) x0) x0) = x1)
  have e15 : ∀ (x0 x1 : M), (op (op (i3 x0 x1) (i3 x0 x1)) x1) = x0 := fun x0 x1 => ((e6 x1 x0) : (op (op (i3 x0 x1) (i3 x0 x1)) x1) = x0)
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e21 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0) := fun x0 => ((e20 x0).symm : (op x0 (op x0 x0)) = (d1 x0))
  have e750 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (d1 x1) (op x2 x3))) x0) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op h (op x2 x3))) x0) x0)) (e21 x1).symm) : (op (op (op x0 (op (d1 x1) (op x2 x3))) x0) x0) = (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x3))) x0) x0)).trans ((e10 x0 x1 x2 x3) : (op (op (op x0 (op (op x1 (op x1 x1)) (op x2 x3))) x0) x0) = x1))
  have e763 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op (op (op x0 x4) x0) x0)) (op x2 x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (d1 h) (op x2 x3)), (e750 x0 h x2 x3)⟩) (op (d1 (op (op (op x0 x4) x0) x0)) (op x2 x3)) x4 (e750 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  obtain ⟨d5, e764⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (d1 x0) (op x0 x0)) := ⟨fun x0 => (op (d1 x0) (op x0 x0)), fun x0 => rfl⟩
  have e767 : ∀ (x0 x1 : M), (d5 (op (op (op x0 x1) x0) x0)) = x1 := fun x0 x1 => (((e764 (op (op (op x0 x1) x0) x0)) : (d5 (op (op (op x0 x1) x0) x0)) = (op (d1 (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)))).trans ((e763 x0 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0) x1) : (op (d1 (op (op (op x0 x1) x0) x0)) (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0))) = x1))
  have e892 : ∀ (x0 x1 x2 : M), (op (d1 x0) (op x1 x2)) = (d5 x0) := fun x0 x1 x2 => (((e767 x0 (op (d1 x0) (op x1 x2))).symm : (op (d1 x0) (op x1 x2)) = (d5 (op (op (op x0 (op (d1 x0) (op x1 x2))) x0) x0))).trans ((congrArg (fun (h : M) => (d5 h)) (e750 x0 x0 x1 x2)) : (d5 (op (op (op x0 (op (d1 x0) (op x1 x2))) x0) x0)) = (d5 x0)))
  have e1592 : ∀ (x0 x1 : M), (op (d1 x0) x1) = (d5 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0) h)) (e15 x1 x0).symm) : (op (d1 x0) x1) = (op (d1 x0) (op (op (i3 x1 x0) (i3 x1 x0)) x0))).trans ((e892 x0 (op (i3 x1 x0) (i3 x1 x0)) x0) : (op (d1 x0) (op (op (i3 x1 x0) (i3 x1 x0)) x0)) = (d5 x0)))
  have e1694 : ∀ (x0 x1 : M), (d5 (op (op (d5 x0) (d1 x0)) (d1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (op (op h (d1 x0)) (d1 x0)))) (e1592 x0 x1).symm) : (d5 (op (op (d5 x0) (d1 x0)) (d1 x0))) = (d5 (op (op (op (d1 x0) x1) (d1 x0)) (d1 x0)))).trans ((e767 (d1 x0) x1) : (d5 (op (op (op (d1 x0) x1) (d1 x0)) (d1 x0))) = x1))
  intro ua ub
  exact (e1694 ua ua).symm.trans (e1694 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 (op x0 x0)) (op x2 x3))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
