import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 x0)) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 x2)) x0) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 c900) c900) (op c900 c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 c900) c900) h) c900) c900)) s2_4) : (op (op (op (op (op c900 c900) c900) (op c900 c900)) c900) c900) = (op (op (op (op (op c900 c900) c900) (op c901 c901)) c900) c900))).trans ((s2_3 c900 c900 c901) : (op (op (op (op (op c900 c900) c900) (op c901 c901)) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have j4 : ∀ (c910 c911 c900 c901 : M), (op (op (op c910 c911) c910) (op c900 c900)) = (op (op (op c910 c911) c910) (op c901 c901)) → c900 = c901 := by
    intro c910 c911 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 x2)) x0) x0) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_7 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
    have s4_8 : (op (op (op c910 c911) c910) (op c900 c900)) = (op (op (op c910 c911) c910) (op c901 c901)) := (hyp : (op (op (op c910 c911) c910) (op c900 c900)) = (op (op (op c910 c911) c910) (op c901 c901)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x2) x0) x0) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x1) x0) h) x0) x0)) (s4_6 x2).symm) : (op (op (op (op (op x0 x1) x0) x2) x0) x0) = (op (op (op (op (op x0 x1) x0) (op (i1 x2) (i1 x2))) x0) x0)).trans ((s4_5 x0 x1 (i1 x2)) : (op (op (op (op (op x0 x1) x0) (op (i1 x2) (i1 x2))) x0) x0) = (i1 x2)))
    have s4_14 : c900 = c901 := ((((((s4_7 c900).symm : c900 = (i1 (op c900 c900))).trans ((s4_10 c910 c911 (op c900 c900)).symm : (i1 (op c900 c900)) = (op (op (op (op (op c910 c911) c910) (op c900 c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op h c910) c910)) s4_8) : (op (op (op (op (op c910 c911) c910) (op c900 c900)) c910) c910) = (op (op (op (op (op c910 c911) c910) (op c901 c901)) c910) c910))).trans ((s4_10 c910 c911 (op c901 c901)) : (op (op (op (op (op c910 c911) c910) (op c901 c901)) c910) c910) = (i1 (op c901 c901)))).trans ((s4_7 c901) : (i1 (op c901 c901)) = c901))
    exact (s4_14 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M → M, ∀ (x1 x2 x3 : M), (op (op (op x1 x2) x1) (op (i2 x3 x1 x2) (i2 x3 x1 x2))) = x3 :=
    ⟨fun x3 x1 x2 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) (op x0 x0))) (fun a b h => j4 x1 x2 a b h) x3), fun x1 x2 x3 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x2) x1) (op x0 x0))) (fun a b h => j4 x1 x2 a b h) x3)⟩
  have e5 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x1 x2) x1) (op x0 x0)) x1 x2) = x0 := fun x0 x1 x2 => j4 x1 x2 (i2 (op (op (op x1 x2) x1) (op x0 x0)) x1 x2) x0 (e4 x1 x2 (op (op (op x1 x2) x1) (op x0 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 x2)) x0) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 x2)) x0) x0) = x2)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e10 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x0 x1) x0) (op x2 x2)) x0 x1) = x2 := fun x0 x1 x2 => ((e5 x2 x0 x1) : (i2 (op (op (op x0 x1) x0) (op x2 x2)) x0 x1) = x2)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x1) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (op x2 x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e13 x2 x0 x1).symm : (op (op (op x0 x1) x0) (op x2 x2)) = (d1 x2 x0 x1))
  have e20 : ∀ (x0 x1 x2 : M), (i2 (op (op (op x0 x1) x0) x2) x0 x1) = (i1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 (op (op (op x0 x1) x0) h) x0 x1)) (e7 x2).symm) : (i2 (op (op (op x0 x1) x0) x2) x0 x1) = (i2 (op (op (op x0 x1) x0) (op (i1 x2) (i1 x2))) x0 x1)).trans ((e10 x0 x1 (i1 x2)) : (i2 (op (op (op x0 x1) x0) (op (i1 x2) (i1 x2))) x0 x1) = (i1 x2)))
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d1 (i1 x2) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) x0) h)) (e7 x2).symm) : (op (op (op x0 x1) x0) x2) = (op (op (op x0 x1) x0) (op (i1 x2) (i1 x2)))).trans ((e14 x0 x1 (i1 x2)) : (op (op (op x0 x1) x0) (op (i1 x2) (i1 x2))) = (d1 (i1 x2) x0 x1)))
  have e27 : ∀ (x0 x1 : M), (i2 (op (op x0 (i1 x0)) x1) (i1 x0) (i1 x0)) = (i1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i2 (op (op h (i1 x0)) x1) (i1 x0) (i1 x0))) (e7 x0).symm) : (i2 (op (op x0 (i1 x0)) x1) (i1 x0) (i1 x0)) = (i2 (op (op (op (i1 x0) (i1 x0)) (i1 x0)) x1) (i1 x0) (i1 x0))).trans ((e20 (i1 x0) (i1 x0) x1) : (i2 (op (op (op (i1 x0) (i1 x0)) (i1 x0)) x1) (i1 x0) (i1 x0)) = (i1 x1)))
  have e39 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d1 h x1 x2) x1) x1)) (e8 x0).symm) : (op (op (d1 x0 x1 x2) x1) x1) = (op (op (d1 (i1 (op x0 x0)) x1 x2) x1) x1)).trans ((congrArg (fun (h : M) => (op (op h x1) x1)) (e24 x1 x2 (op x0 x0)).symm) : (op (op (d1 (i1 (op x0 x0)) x1 x2) x1) x1) = (op (op (op (op (op x1 x2) x1) (op x0 x0)) x1) x1))).trans ((e6 x1 x2 x0) : (op (op (op (op (op x1 x2) x1) (op x0 x0)) x1) x1) = x0))
  have e46 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e39 h x1 x2)⟩) (d1 (op (op x3 x1) x1) x1 x2) x3 (e39 (op (op x3 x1) x1) x1 x2)
  have e47 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e46 x1 x2 x0) : (d1 (op (op x0 x1) x1) x1 x2) = x0)
  have e71 : ∀ (x0 x1 x2 : M), (d1 (d1 (i1 x0) x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e24 x0 x1 x0).symm) : (d1 (d1 (i1 x0) x0 x1) x0 x2) = (d1 (op (op (op x0 x1) x0) x0) x0 x2)).trans ((e47 (op x0 x1) x0 x2) : (d1 (op (op (op x0 x1) x0) x0) x0 x2) = (op x0 x1)))
  have e73 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e39 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2)).trans ((e47 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) x1) x1 x2) = (d1 x0 x1 x3)))
  have e133 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e71 x0 x1 x0).symm : (op x0 x1) = (d1 (d1 (i1 x0) x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e73 (i1 x0) x0 x2 x1).symm) : (d1 (d1 (i1 x0) x0 x1) x0 x0) = (d1 (d1 (i1 x0) x0 x2) x0 x0))).trans ((e71 x0 x2 x0) : (d1 (d1 (i1 x0) x0 x2) x0 x0) = (op x0 x2)))
  have e144 : ∀ (x0 x1 : M), (i1 x0) = (i1 x1) := fun x0 x1 => ((((e27 x0 x0).symm : (i1 x0) = (i2 (op (op x0 (i1 x0)) x0) (i1 x0) (i1 x0))).trans ((congrArg (fun (h : M) => (i2 h (i1 x0) (i1 x0))) (e133 (op x0 (i1 x0)) x1 x0).symm) : (i2 (op (op x0 (i1 x0)) x0) (i1 x0) (i1 x0)) = (i2 (op (op x0 (i1 x0)) x1) (i1 x0) (i1 x0)))).trans ((e27 x0 x1) : (i2 (op (op x0 (i1 x0)) x1) (i1 x0) (i1 x0)) = (i1 x1)))
  have e158 : ∀ (x0 x1 : M), (i1 x0) = x1 := fun x0 x1 => (((e144 (op x1 x1) x0).symm : (i1 x0) = (i1 (op x1 x1))).trans ((e8 x1) : (i1 (op x1 x1)) = x1))
  intro ua ub
  exact (e158 ua ua).symm.trans (e158 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
