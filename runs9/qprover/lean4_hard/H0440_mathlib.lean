import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) (op x1 x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) (op x1 x3)) x1) x1) := e0
  have j2 : ∀ (c910 c911 c900 c901 : M), (op (op c910 (op c910 (op c911 c900))) c900) = (op (op c910 (op c910 (op c911 c901))) c901) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 (op x1 x2))) x2) (op x0 x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op x0 (op x1 x2))) x2) (op x0 x3)) x0) x0) = x2)
    have s2_4 : (op (op c910 (op c910 (op c911 c900))) c900) = (op (op c910 (op c910 (op c911 c901))) c901) := (hyp : (op (op c910 (op c910 (op c911 c900))) c900) = (op (op c910 (op c910 (op c911 c901))) c901))
    have s2_5 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 x1)) x2) (op x0 x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 (op x0 h)) x2) (op x0 x3)) x0) x0)) (s2_3 x2 x0 x1 x0).symm) : (op (op (op (op (op x0 (op x0 x1)) x2) (op x0 x3)) x0) x0) = (op (op (op (op (op x0 (op x0 (op (op (op (op (op x2 (op x2 (op x0 x1))) x1) (op x2 x0)) x2) x2))) x2) (op x0 x3)) x0) x0)).trans ((s2_3 x0 (op (op (op (op x2 (op x2 (op x0 x1))) x1) (op x2 x0)) x2) x2 x3) : (op (op (op (op (op x0 (op x0 (op (op (op (op (op x2 (op x2 (op x0 x1))) x1) (op x2 x0)) x2) x2))) x2) (op x0 x3)) x0) x0) = x2))
    have s2_6 : c900 = c901 := ((((s2_5 c910 (op c911 c900) c900 c900).symm : c900 = (op (op (op (op (op c910 (op c910 (op c911 c900))) c900) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op h (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op (op c910 (op c910 (op c911 c900))) c900) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 (op c910 (op c911 c901))) c901) (op c910 c900)) c910) c910))).trans ((s2_5 c910 (op c911 c901) c901 c900) : (op (op (op (op (op c910 (op c910 (op c911 c901))) c901) (op c910 c900)) c910) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op x1 (op x1 (op x2 (i1 x3 x1 x2)))) (i1 x3 x1 x2)) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 (op x1 (op x2 x0))) x0)) (fun a b h => j2 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 (op x1 (op x2 x0))) x0)) (fun a b h => j2 x1 x2 a b h) x3)⟩
  have e3 : ∀ (x0 x1 x2 : M), (i1 (op (op x1 (op x1 (op x2 x0))) x0) x1 x2) = x0 := fun x0 x1 x2 => j2 x1 x2 (i1 (op (op x1 (op x1 (op x2 x0))) x0) x1 x2) x0 (e2 x1 x2 (op (op x1 (op x1 (op x2 x0))) x0))
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 (op x1 x2))) x2) (op x0 x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op x0 (op x1 x2))) x2) (op x0 x3)) x0) x0) = x2)
  have e6 : ∀ (x0 x1 x2 : M), (i1 (op (op x0 (op x0 (op x1 x2))) x2) x0 x1) = x2 := fun x0 x1 x2 => ((e3 x2 x0 x1) : (i1 (op (op x0 (op x0 (op x1 x2))) x2) x0 x1) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x1 (op x2 x0))) x0) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 (op x2 x0))) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 (op x1 x2))) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op x0 (op x0 (op x1 x2))) x2) = (d1 x2 x0 x1))
  have e10 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 h x1 x2)) (e8 x0 x1 x2)) : (i1 (d1 x0 x1 x2) x1 x2) = (i1 (op (op x1 (op x1 (op x2 x0))) x0) x1 x2)).trans ((e6 x1 x2 x0) : (i1 (op (op x1 (op x1 (op x2 x0))) x0) x1 x2) = x0))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op (op (d1 x0 x1 x2) (op x1 x3)) x1) x1) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h (op x1 x3)) x1) x1)) (e9 x1 x2 x0).symm) : (op (op (op (d1 x0 x1 x2) (op x1 x3)) x1) x1) = (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) (op x1 x3)) x1) x1)).trans ((e4 x1 x2 x0 x3) : (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) (op x1 x3)) x1) x1) = x0))
  have e23 : ∀ (x1 x2 x3 x4 : M), (op (d1 (op (op x4 x1) x1) x1 x2) (op x1 x3)) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(op (d1 h x1 x2) (op x1 x3)), (e16 h x1 x2 x3)⟩) (op (d1 (op (op x4 x1) x1) x1 x2) (op x1 x3)) x4 (e16 (op (op x4 x1) x1) x1 x2 x3)
  have e28 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op (op x0 x1) x1) x1 x2) (op x1 x3)) = x0 := fun x0 x1 x2 x3 => ((e23 x1 x2 x3 x0) : (op (d1 (op (op x0 x1) x1) x1 x2) (op x1 x3)) = x0)
  have e29 : ∀ (x1 x2 x3 x4 : M), (d1 (op (op (op x4 (op x1 x3)) x1) x1) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op h (op x1 x3)) x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e16 h x1 x2 x3)⟩) (d1 (op (op (op x4 (op x1 x3)) x1) x1) x1 x2) x4 (e16 (op (op (op x4 (op x1 x3)) x1) x1) x1 x2 x3)
  have e30 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 (op x1 x2)) x1) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => ((e29 x1 x3 x2 x0) : (d1 (op (op (op x0 (op x1 x2)) x1) x1) x1 x3) = x0)
  have e122 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x0 x1 x3 x0).symm) : (d1 x0 x1 x2) = (d1 (op (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1) x1 x2)).trans ((e30 (d1 x0 x1 x3) x1 x0 x2) : (d1 (op (op (op (d1 x0 x1 x3) (op x1 x0)) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e136 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e30 x0 x1 x3 x0).symm) : (op x0 (op x1 x2)) = (op (d1 (op (op (op x0 (op x1 x3)) x1) x1) x1 x0) (op x1 x2))).trans ((e28 (op x0 (op x1 x3)) x1 x0 x2) : (op (d1 (op (op (op x0 (op x1 x3)) x1) x1) x1 x0) (op x1 x2)) = (op x0 (op x1 x3))))
  have e137 : ∀ (x0 x1 x2 x3 : M), (i1 (d1 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x1 x3)) (e122 x0 x1 x3 x2).symm) : (i1 (d1 x0 x1 x2) x1 x3) = (i1 (d1 x0 x1 x3) x1 x3)).trans ((e10 x0 x1 x3) : (i1 (d1 x0 x1 x3) x1 x3) = x0))
  have e152 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (op (op x1 (op x1 x3)) x0) := fun x0 x1 x2 x3 => (((e9 x1 x2 x0).symm : (d1 x0 x1 x2) = (op (op x1 (op x1 (op x2 x0))) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e136 x1 x1 (op x2 x0) x3)) : (op (op x1 (op x1 (op x2 x0))) x0) = (op (op x1 (op x1 x3)) x0)))
  have e416 : ∀ (x0 x1 x2 x3 : M), (i1 (op (op x0 (op x0 x1)) x2) x0 x3) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (i1 h x0 x3)) (e152 x2 x0 x0 x1).symm) : (i1 (op (op x0 (op x0 x1)) x2) x0 x3) = (i1 (d1 x2 x0 x0) x0 x3)).trans ((e137 x2 x0 x0 x3) : (i1 (d1 x2 x0 x0) x0 x3) = x2))
  have e702 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e416 x0 x0 (op x0 x1) x0).symm : (op x0 x1) = (i1 (op (op x0 (op x0 x0)) (op x0 x1)) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e136 (op x0 (op x0 x0)) x0 x2 x1).symm) : (i1 (op (op x0 (op x0 x0)) (op x0 x1)) x0 x0) = (i1 (op (op x0 (op x0 x0)) (op x0 x2)) x0 x0))).trans ((e416 x0 x0 (op x0 x2) x0) : (i1 (op (op x0 (op x0 x0)) (op x0 x2)) x0 x0) = (op x0 x2)))
  have e746 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e416 x0 x0 x0 x0).symm : x0 = (i1 (op (op x0 (op x0 x0)) x0) x0 x0)).trans ((congrArg (fun (h : M) => (i1 h x0 x0)) (e702 (op x0 (op x0 x0)) x1 x0).symm) : (i1 (op (op x0 (op x0 x0)) x0) x0 x0) = (i1 (op (op x0 (op x0 x0)) x1) x0 x0))).trans ((e416 x0 x0 x1 x0) : (i1 (op (op x0 (op x0 x0)) x1) x0 x0) = x1))
  intro ua ub
  exact (e746 ua ua).symm.trans (e746 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 (op x2 x0))) x0) (op x1 x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
