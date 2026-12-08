import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) x1) (op x0 (op x1 x0)))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) x1) (op x0 (op x1 x0)))) x1)) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op (op (op c911 c910) c910) (op c900 (op c910 c900)))) = (op c901 (op (op (op c911 c910) c910) (op c901 (op c910 c901)))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op (op x2 x0) x0) (op x1 (op x0 x1)))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op (op x2 x0) x0) (op x1 (op x0 x1)))) x0)) = x1)
    have s2_4 : (op c900 (op (op (op c911 c910) c910) (op c900 (op c910 c900)))) = (op c901 (op (op (op c911 c910) c910) (op c901 (op c910 c901)))) := (hyp : (op c900 (op (op (op c911 c910) c910) (op c900 (op c910 c900)))) = (op c901 (op (op (op c911 c910) c910) (op c901 (op c910 c901)))))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c911).symm : c900 = (op c910 (op (op c900 (op (op (op c911 c910) c910) (op c900 (op c910 c900)))) c910))).trans ((congrArg (fun (h : M) => (op c910 (op h c910))) s2_4) : (op c910 (op (op c900 (op (op (op c911 c910) c910) (op c900 (op c910 c900)))) c910)) = (op c910 (op (op c901 (op (op (op c911 c910) c910) (op c901 (op c910 c901)))) c910)))).trans ((s2_3 c910 c901 c911) : (op c910 (op (op c901 (op (op (op c911 c910) c910) (op c901 (op c910 c901)))) c910)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op (op (op x2 x1) x1) (op (i1 x3 x1 x2) (op x1 (i1 x3 x1 x2))))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op (op x2 x1) x1) (op x0 (op x1 x0))))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op (op x2 x1) x1) (op x0 (op x1 x0))))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op (op x2 x1) x1) (op x0 (op x1 x0)))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op (op (op x2 x1) x1) (op x0 (op x1 x0)))) x1 x2) x0 (e2 x1 x2 (op x0 (op (op (op x2 x1) x1) (op x0 (op x1 x0)))))
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op (op x2 x0) x0) (op x1 (op x0 x1)))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op (op x2 x0) x0) (op x1 (op x0 x1)))) x0)) = x1)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op (op (op x1 x2) x2) (op x0 (op x2 x0)))) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op (op (op x1 x2) x2) (op x0 (op x2 x0)))) x2 x1) = x0)
  have e7 : ∀ (x1 x2 x3 : M), (op (i1 x3 x2 x1) (op (op (op x1 x2) x2) (op (i1 x3 x2 x1) (op x2 (i1 x3 x2 x1))))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h x2 x1)) (fun (h : M) => ⟨(op h (op (op (op x1 x2) x2) (op h (op x2 h)))), (e6 h x1 x2)⟩) (op (i1 x3 x2 x1) (op (op (op x1 x2) x2) (op (i1 x3 x2 x1) (op x2 (i1 x3 x2 x1))))) x3 (e6 (i1 x3 x2 x1) x1 x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op (op x1 x2) x2) (op x0 (op x2 x0)))) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x1 x2) x2) (op x0 (op x2 x0)))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x2) x2) (op x0 (op x2 x0)))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op (op x1 x2) x2) (op x0 (op x2 x0)))) = (d1 x0 x1 x2))
  have e11 : ∀ (x0 x1 x2 : M), (d1 (i1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((e8 (i1 x0 x1 x2) x2 x1) : (d1 (i1 x0 x1 x2) x2 x1) = (op (i1 x0 x1 x2) (op (op (op x2 x1) x1) (op (i1 x0 x1 x2) (op x1 (i1 x0 x1 x2)))))).trans ((e7 x2 x1 x0) : (op (i1 x0 x1 x2) (op (op (op x2 x1) x1) (op (i1 x0 x1 x2) (op x1 (i1 x0 x1 x2))))) = x0))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2 x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e9 x1 x2 x0).symm) : (op x0 (op (d1 x1 x2 x0) x0)) = (op x0 (op (op x1 (op (op (op x2 x0) x0) (op x1 (op x0 x1)))) x0))).trans ((e4 x0 x1 x2) : (op x0 (op (op x1 (op (op (op x2 x0) x0) (op x1 (op x0 x1)))) x0)) = x1))
  have e15 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e14 x0 h x2)⟩) (op (d1 (op x0 x3) x2 x0) x0) x3 (e14 x0 (op x0 x3) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d2 x0 x1))
  have e18 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1 x0) x0))).trans ((e14 x0 x1 x1) : (op x0 (op (d1 x1 x1 x0) x0)) = x1))
  have e19 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1) x0) x0)).trans ((e15 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1) x0) x0) = x1))
  have e20 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e15 x0 x2 x1) : (op (d1 (op x0 x1) x2 x0) x0) = x1)
  have e21 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 x0)) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(d1 h x2 x0), (e14 x0 h x2)⟩) (d1 (op x0 (op x3 x0)) x2 x0) x3 (e14 x0 (op x0 (op x3 x0)) x2)
  have e22 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x0)) x2 x0) = x1 := fun x0 x1 x2 => ((e21 x0 x2 x1) : (d1 (op x0 (op x1 x0)) x2 x0) = x1)
  have e23 : ∀ (x0 x1 x2 : M), (i1 x0 x1 x2) = (op x1 (op x0 x1)) := fun x0 x1 x2 => (((e14 x1 (i1 x0 x1 x2) x2).symm : (i1 x0 x1 x2) = (op x1 (op (d1 (i1 x0 x1 x2) x2 x1) x1))).trans ((congrArg (fun (h : M) => (op x1 (op h x1))) (e11 x0 x1 x2)) : (op x1 (op (d1 (i1 x0 x1 x2) x2 x1) x1)) = (op x1 (op x0 x1))))
  have e35 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x0 x1))) (e17 x0 x1).symm) : (d2 (d2 x0 x1) (d1 x0 x0 x1)) = (d2 (op (d1 x0 x0 x1) x1) (d1 x0 x0 x1))).trans ((e19 (d1 x0 x0 x1) x1) : (d2 (op (d1 x0 x0 x1) x1) (d1 x0 x0 x1)) = x1))
  have e41 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 x0) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 x0) x2 x1))) (e20 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 x0) x2 x1)) = (d2 (op (d1 (op x1 x0) x2 x1) x1) (d1 (op x1 x0) x2 x1))).trans ((e19 (d1 (op x1 x0) x2 x1) x1) : (d2 (op (d1 (op x1 x0) x2 x1) x1) (d1 (op x1 x0) x2 x1)) = x1))
  have e45 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e14 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op (d1 x0 x3 x2) x2)) x1 x2)).trans ((e22 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op (d1 x0 x3 x2) x2)) x1 x2) = (d1 x0 x3 x2)))
  have e60 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op x1 x2) x2) (i1 x2 x0 x3))) = (d1 x0 x1 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x2) x2) h))) (e23 x2 x0 x3)) : (op x0 (op (op (op x1 x2) x2) (i1 x2 x0 x3))) = (op x0 (op (op (op x1 x2) x2) (op x0 (op x2 x0))))).trans ((e9 x0 x1 x2) : (op x0 (op (op (op x1 x2) x2) (op x0 (op x2 x0)))) = (d1 x0 x1 x2)))
  have e71 : ∀ (x0 x2 x3 : M), (d1 (op (d2 x0 x3) x0) x2 (d2 x0 x3)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op h x0) x2 h), (e41 x0 h x2)⟩) (d1 (op (d2 x0 x3) x0) x2 (d2 x0 x3)) x3 (e41 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e72⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x0 x1) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 x1) x0 x0), fun x0 x1 => rfl⟩
  have e73 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0 x0) = (d3 x0 x1) := fun x0 x1 => ((e72 x0 x1).symm : (d1 (op x0 x1) x0 x0) = (d3 x0 x1))
  have e74 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e72 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x1 x0) x1 x1))).trans ((e41 x0 x1 x1) : (d2 x0 (d1 (op x1 x0) x1 x1)) = x1))
  have e75 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e72 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1))).trans ((e71 x0 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e80 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e74 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e18 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e84 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((e75 (d2 x0 x1) (d1 x0 x0 x1)).symm : (d1 x0 x0 x1) = (d3 (d2 (d2 x0 x1) (d1 x0 x0 x1)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e35 x0 x1)) : (d3 (d2 (d2 x0 x1) (d1 x0 x0 x1)) (d2 x0 x1)) = (d3 x1 (d2 x0 x1))))
  have e87 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((e73 x0 (d2 x1 x0)).symm : (d3 x0 (d2 x1 x0)) = (d1 (op x0 (d2 x1 x0)) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e18 x0 x1)) : (d1 (op x0 (d2 x1 x0)) x0 x0) = (d1 x1 x0 x0)))
  have e105 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d1 x0 x1 x1) := fun x0 x1 => (((e84 x0 x1) : (d1 x0 x0 x1) = (d3 x1 (d2 x0 x1))).trans ((e87 x1 x0) : (d3 x1 (d2 x0 x1)) = (d1 x0 x1 x1)))
  have e106 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((e105 x0 x1).symm : (d1 x0 x1 x1) = (d1 x0 x0 x1)).trans ((e45 x0 x0 x1 x2) : (d1 x0 x0 x1) = (d1 x0 x2 x1)))
  have e364 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) (i1 x2 x0 x3))) = (d1 x0 x2 x2) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op x0 (op (op h x2) (i1 x2 x0 x3)))) (e80 x2 x1).symm) : (op x0 (op (op x1 x2) (i1 x2 x0 x3))) = (op x0 (op (op (op (d3 x2 x1) x2) x2) (i1 x2 x0 x3)))).trans ((e60 x0 (d3 x2 x1) x2 x3) : (op x0 (op (op (op (d3 x2 x1) x2) x2) (i1 x2 x0 x3))) = (d1 x0 (d3 x2 x1) x2))).trans ((e106 x0 x2 (d3 x2 x1)).symm : (d1 x0 (d3 x2 x1) x2) = (d1 x0 x2 x2)))
  have e391 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x1) = (op x0 (op x2 (i1 x1 x0 x3))) := fun x0 x1 x2 x3 => (((e364 x0 (d3 x1 x2) x1 x3).symm : (d1 x0 x1 x1) = (op x0 (op (op (d3 x1 x2) x1) (i1 x1 x0 x3)))).trans ((congrArg (fun (h : M) => (op x0 (op h (i1 x1 x0 x3)))) (e80 x1 x2)) : (op x0 (op (op (d3 x1 x2) x1) (i1 x1 x0 x3))) = (op x0 (op x2 (i1 x1 x0 x3)))))
  have e429 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x0 x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e80 (i1 x2 x0 x0) x1).symm) : (op x0 x1) = (op x0 (op (d3 (i1 x2 x0 x0) x1) (i1 x2 x0 x0)))).trans ((e391 x0 x2 (d3 (i1 x2 x0 x0) x1) x0).symm : (op x0 (op (d3 (i1 x2 x0 x0) x1) (i1 x2 x0 x0))) = (d1 x0 x2 x2)))
  have e473 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = x2 := fun x0 x1 x2 => (((e429 x0 (d2 x2 x0) x1).symm : (d1 x0 x1 x1) = (op x0 (d2 x2 x0))).trans ((e18 x0 x2) : (op x0 (d2 x2 x0)) = x2))
  intro ua ub
  exact (e473 ua ua ua).symm.trans (e473 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) x1) (op x0 (op x1 x0)))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
