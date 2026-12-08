import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op (op x3 x2) (op x0 (op x2 (op (op x1 x2) x2)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op (op x3 x2) (op x0 (op x2 (op (op x1 x2) x2))))) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op c900 (op c911 (op (op c910 c911) c911))) = (op c901 (op c911 (op (op c910 c911) c911))) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x2 x1) (op x3 (op x1 (op (op x0 x1) x1))))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 x1) (op (op x2 x1) (op x3 (op x1 (op (op x0 x1) x1))))) = x3)
    have s2_4 : (op c900 (op c911 (op (op c910 c911) c911))) = (op c901 (op c911 (op (op c910 c911) c911))) := (hyp : (op c900 (op c911 (op (op c910 c911) c911))) = (op c901 (op c911 (op (op c910 c911) c911))))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c911 c900 c900).symm : c900 = (op (op c910 c911) (op (op c900 c911) (op c900 (op c911 (op (op c910 c911) c911)))))).trans ((congrArg (fun (h : M) => (op (op c910 c911) (op (op c900 c911) h))) s2_4) : (op (op c910 c911) (op (op c900 c911) (op c900 (op c911 (op (op c910 c911) c911))))) = (op (op c910 c911) (op (op c900 c911) (op c901 (op c911 (op (op c910 c911) c911))))))).trans ((s2_3 c910 c911 c900 c901) : (op (op c910 c911) (op (op c900 c911) (op c901 (op c911 (op (op c910 c911) c911))))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (i1 x3 x1 x2) (op x2 (op (op x1 x2) x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x2 (op (op x1 x2) x2)))) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x2 (op (op x1 x2) x2)))) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x2 (op (op x1 x2) x2))) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op x0 (op x2 (op (op x1 x2) x2))) x1 x2) x0 (e2 x1 x2 (op x0 (op x2 (op (op x1 x2) x2))))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x2 x1) (op x3 (op x1 (op (op x0 x1) x1))))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 x1) (op (op x2 x1) (op x3 (op x1 (op (op x0 x1) x1))))) = x3)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 (op (op x2 x1) x1))) x2 x1) = x0 := fun x0 x1 x2 => ((e3 x0 x2 x1) : (i1 (op x0 (op x1 (op (op x2 x1) x1))) x2 x1) = x0)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op x1 (op (op x2 x1) x1))) := ⟨fun x0 x1 x2 => (op x0 (op x1 (op (op x2 x1) x1))), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x1) x1))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e10 x0 x1 x2).symm : (op x0 (op x1 (op (op x2 x1) x1))) = (d1 x0 x1 x2))
  have e12 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x2 x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x2 x1)) (e10 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x2 x1) = (i1 (op x0 (op x1 (op (op x2 x1) x1))) x2 x1)).trans ((e6 x0 x1 x2) : (i1 (op x0 (op x1 (op (op x2 x1) x1))) x2 x1) = x0))
  have e18 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x2 x1) (d1 x3 x1 x0))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) (op (op x2 x1) h))) (e11 x3 x1 x0).symm) : (op (op x0 x1) (op (op x2 x1) (d1 x3 x1 x0))) = (op (op x0 x1) (op (op x2 x1) (op x3 (op x1 (op (op x0 x1) x1)))))).trans ((e4 x0 x1 x2 x3) : (op (op x0 x1) (op (op x2 x1) (op x3 (op x1 (op (op x0 x1) x1))))) = x3))
  have e19 : ∀ (x0 x1 x2 x4 : M), (op (op x2 x1) (d1 (op (op x0 x1) x4) x1 x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op x0 x1) h)) (fun (h : M) => ⟨(op (op x2 x1) (d1 h x1 x0)), (e18 x0 x1 x2 h)⟩) (op (op x2 x1) (d1 (op (op x0 x1) x4) x1 x0)) x4 (e18 x0 x1 x2 (op (op x0 x1) x4))
  have e24 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (d1 (op (op x2 x1) x3) x1 x2)) = x3 := fun x0 x1 x2 x3 => ((e19 x2 x1 x0 x3) : (op (op x0 x1) (d1 (op (op x2 x1) x3) x1 x2)) = x3)
  have e25 : ∀ (x0 x1 x2 x4 : M), (d1 (op (op x0 x1) (op (op x2 x1) x4)) x1 x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op x0 x1) (op (op x2 x1) h))) (fun (h : M) => ⟨(d1 h x1 x0), (e18 x0 x1 x2 h)⟩) (d1 (op (op x0 x1) (op (op x2 x1) x4)) x1 x0) x4 (e18 x0 x1 x2 (op (op x0 x1) (op (op x2 x1) x4)))
  have e26 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 x1) (op (op x2 x1) x3)) x1 x0) = x3 := fun x0 x1 x2 x3 => ((e25 x0 x1 x2 x3) : (d1 (op (op x0 x1) (op (op x2 x1) x3)) x1 x0) = x3)
  have e92 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e26 x0 x1 x3 x2).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (op (op x0 x1) (op (op x3 x1) x2)) x1 x0))).trans ((e24 x0 x1 x0 (op (op x3 x1) x2)) : (op (op x0 x1) (d1 (op (op x0 x1) (op (op x3 x1) x2)) x1 x0)) = (op (op x3 x1) x2)))
  have e93 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op x0 x1) x2 x3) = (d1 (op x4 x1) x2 x3) := fun x0 x1 x2 x3 x4 => ((((e11 (op x0 x1) x2 x3).symm : (d1 (op x0 x1) x2 x3) = (op (op x0 x1) (op x2 (op (op x3 x2) x2)))).trans ((e92 x0 x1 (op x2 (op (op x3 x2) x2)) x4) : (op (op x0 x1) (op x2 (op (op x3 x2) x2))) = (op (op x4 x1) (op x2 (op (op x3 x2) x2))))).trans ((e11 (op x4 x1) x2 x3) : (op (op x4 x1) (op x2 (op (op x3 x2) x2))) = (d1 (op x4 x1) x2 x3)))
  have e96 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => ((((e11 x0 x1 x2).symm : (d1 x0 x1 x2) = (op x0 (op x1 (op (op x2 x1) x1)))).trans ((congrArg (fun (h : M) => (op x0 (op x1 h))) (e92 x3 x1 x1 x2).symm) : (op x0 (op x1 (op (op x2 x1) x1))) = (op x0 (op x1 (op (op x3 x1) x1))))).trans ((e11 x0 x1 x3) : (op x0 (op x1 (op (op x3 x1) x1))) = (d1 x0 x1 x3)))
  have e114 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x3 x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x3 x1)) (e96 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x3 x1) = (i1 (d1 x0 x1 x3) x3 x1)).trans ((e12 x0 x1 x3) : (i1 (d1 x0 x1 x3) x3 x1) = x0))
  have e9856 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e114 (op x0 x1) x0 x0 x0).symm : (op x0 x1) = (i1 (d1 (op x0 x1) x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e93 x2 x1 x0 x0 x0).symm) : (i1 (d1 (op x0 x1) x0 x0) x0 x0) = (i1 (d1 (op x2 x1) x0 x0) x0 x0))).trans ((e114 (op x2 x1) x0 x0 x0) : (i1 (d1 (op x2 x1) x0 x0) x0 x0) = (op x2 x1)))
  have e9960 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x3 x1 x2) := fun x0 x1 x2 x3 => ((((e11 x0 x1 x2).symm : (d1 x0 x1 x2) = (op x0 (op x1 (op (op x2 x1) x1)))).trans ((e9856 x0 (op x1 (op (op x2 x1) x1)) x3) : (op x0 (op x1 (op (op x2 x1) x1))) = (op x3 (op x1 (op (op x2 x1) x1))))).trans ((e11 x3 x1 x2) : (op x3 (op x1 (op (op x2 x1) x1))) = (d1 x3 x1 x2)))
  have e10255 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = x3 := fun x0 x1 x2 x3 => (((e9960 (op (op x2 x1) (op (op x0 x1) x3)) x1 x2 x0).symm : (d1 x0 x1 x2) = (d1 (op (op x2 x1) (op (op x0 x1) x3)) x1 x2)).trans ((e26 x2 x1 x0 x3) : (d1 (op (op x2 x1) (op (op x0 x1) x3)) x1 x2) = x3))
  intro ua ub
  exact (e10255 ua ua ua ua).symm.trans (e10255 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x1) x0) (op x1 x3)) (op x1 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x2 x1 x3)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) x1) x0) (op x1 x3)) (op x1 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
