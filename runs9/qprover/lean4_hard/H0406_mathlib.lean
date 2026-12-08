import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) x1) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) x1) (op (op x2 x1) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x1) x0) (op (op x2 x0) x0))) = x1)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op c900 (op (op (op c900 c900) c900) (op (op c900 c900) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op (op h c900) (op (op c900 c900) c900)))) s2_4) : (op c900 (op (op (op c900 c900) c900) (op (op c900 c900) c900))) = (op c900 (op (op (op c901 c901) c900) (op (op c900 c900) c900))))).trans ((s2_3 c900 c901 c900) : (op c900 (op (op (op c901 c901) c900) (op (op c900 c900) c900))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x1) x0) (op (op x2 x0) x0))) = x1)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_8 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s4_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (i1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) (op (op x2 x0) x0)))) (s4_6 x1).symm) : (op x0 (op (op x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op (op (i1 x1) (i1 x1)) x0) (op (op x2 x0) x0)))).trans ((s4_5 x0 (i1 x1) x2) : (op x0 (op (op (op (i1 x1) (i1 x1)) x0) (op (op x2 x0) x0))) = (i1 x1)))
    have s4_13 : (i1 c900) = (i1 c901) := ((((s4_9 c910 c900 c900).symm : (i1 c900) = (op c910 (op (op c900 c910) (op (op c900 c910) c910)))).trans ((congrArg (fun (h : M) => (op c910 (op h (op (op c900 c910) c910)))) s4_8) : (op c910 (op (op c900 c910) (op (op c900 c910) c910))) = (op c910 (op (op c901 c910) (op (op c900 c910) c910))))).trans ((s4_9 c910 c901 c900) : (op c910 (op (op c901 c910) (op (op c900 c910) c910))) = (i1 c901)))
    have s4_16 : c900 = c901 := (((((s4_6 c900).symm : c900 = (op (i1 c900) (i1 c900))).trans ((congrArg (fun (h : M) => (op h (i1 c900))) s4_13) : (op (i1 c900) (i1 c900)) = (op (i1 c901) (i1 c900)))).trans ((congrArg (fun (h : M) => (op (i1 c901) h)) s4_13) : (op (i1 c901) (i1 c900)) = (op (i1 c901) (i1 c901)))).trans ((s4_6 c901) : (op (i1 c901) (i1 c901)) = c901))
    exact (s4_16 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x1) x0) (op (op x2 x0) x0))) = x1)
  have e13 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  obtain ⟨d1, e50⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x0) x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e52 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e50 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op (op x1 x1) x0) (op (op x1 x0) x0)))).trans ((e10 x0 x1 x1) : (op x0 (op (op (op x1 x1) x0) (op (op x1 x0) x0))) = x1))
  have e61 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x1) x0) (op h x0)))) (e13 x2 x0).symm) : (op x0 (op (op (op x1 x1) x0) (op x2 x0))) = (op x0 (op (op (op x1 x1) x0) (op (op (i2 x2 x0) x0) x0)))).trans ((e10 x0 x1 (i2 x2 x0)) : (op x0 (op (op (op x1 x1) x0) (op (op (i2 x2 x0) x0) x0))) = x1))
  have e155 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x1) x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x1) x0) h))) (e13 x2 x0).symm) : (op x0 (op (op (op x1 x1) x0) x2)) = (op x0 (op (op (op x1 x1) x0) (op (i2 x2 x0) x0)))).trans ((e61 x0 x1 (i2 x2 x0)) : (op x0 (op (op (op x1 x1) x0) (op (i2 x2 x0) x0))) = x1))
  have e186 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e52 (op (op x2 x2) x0) x1).symm) : (op x0 x1) = (op x0 (op (op (op x2 x2) x0) (d1 x1 (op (op x2 x2) x0))))).trans ((e155 x0 x2 (d1 x1 (op (op x2 x2) x0))) : (op x0 (op (op (op x2 x2) x0) (d1 x1 (op (op x2 x2) x0)))) = x2))
  intro ua ub
  exact (e186 ua ua ua).symm.trans (e186 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x0) x1) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
