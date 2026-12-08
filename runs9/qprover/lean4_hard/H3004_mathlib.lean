import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x1 (op x2 x1))) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x1 (op x2 x1))) (op x1 x0)) x1) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c910 c900) = (op c910 c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 (op x2 x0))) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x0 (op x2 x0))) (op x0 x1)) x0) x0) = x1)
    have s2_4 : (op c910 c900) = (op c910 c901) := (hyp : (op c910 c900) = (op c910 c901))
    have s2_5 : c900 = c901 := (((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op (op c910 c900) (op c910 (op c900 c910))) (op c910 c900)) c910) c910)).trans ((congrArg (fun (h : M) => (op (op (op (op h (op c910 (op c900 c910))) (op c910 c900)) c910) c910)) s2_4) : (op (op (op (op (op c910 c900) (op c910 (op c900 c910))) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) (op c910 (op c900 c910))) (op c910 c900)) c910) c910))).trans ((congrArg (fun (h : M) => (op (op (op (op (op c910 c901) (op c910 (op c900 c910))) h) c910) c910)) s2_4) : (op (op (op (op (op c910 c901) (op c910 (op c900 c910))) (op c910 c900)) c910) c910) = (op (op (op (op (op c910 c901) (op c910 (op c900 c910))) (op c910 c901)) c910) c910))).trans ((s2_3 c910 c901 c900) : (op (op (op (op (op c910 c901) (op c910 (op c900 c910))) (op c910 c901)) c910) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op x1 (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x1 x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x1 x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x1 x0) x1) x0 (e2 x1 (op x1 x0))
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 (op x2 x0))) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x0 (op x2 x0))) (op x0 x1)) x0) x0) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
    have s4_7 : ∀ (x0 x1 : M), (i1 (op x0 x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op x0 x1) x0) = x1)
    have s4_8 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s4_10 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 (op x2 x1))) x0) x1) x1) = (i1 x0 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (op x0 (op x1 (op x2 x1))) h) x1) x1)) (s4_6 x1 x0).symm) : (op (op (op (op x0 (op x1 (op x2 x1))) x0) x1) x1) = (op (op (op (op x0 (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1)).trans ((congrArg (fun (h : M) => (op (op (op (op h (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1)) (s4_6 x1 x0).symm) : (op (op (op (op x0 (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1) = (op (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1))).trans ((s4_5 x1 (i1 x0 x1) x2) : (op (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1) = (i1 x0 x1)))
    have s4_21 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x2) x2) = (i1 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) x2) x2)) (s4_6 x2 x1).symm) : (op (op (op (op x0 x1) x0) x2) x2) = (op (op (op (op x0 (op x2 (i1 x1 x2))) x0) x2) x2)).trans ((congrArg (fun (h : M) => (op (op (op (op x0 (op x2 h)) x0) x2) x2)) (s4_10 x1 x2 x0).symm) : (op (op (op (op x0 (op x2 (i1 x1 x2))) x0) x2) x2) = (op (op (op (op x0 (op x2 (op (op (op (op x1 (op x2 (op x0 x2))) x1) x2) x2))) x0) x2) x2))).trans ((s4_10 x0 x2 (op (op (op x1 (op x2 (op x0 x2))) x1) x2)) : (op (op (op (op x0 (op x2 (op (op (op (op x1 (op x2 (op x0 x2))) x1) x2) x2))) x0) x2) x2) = (i1 x0 x2)))
    have s4_23 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x2) x2)) (s4_6 x1 x0).symm) : (op (op (op x0 x1) x2) x2) = (op (op (op (op x1 (i1 x0 x1)) x1) x2) x2)).trans ((s4_21 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) x1) x2) x2) = (i1 x1 x2)))
    have s4_33 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = (i1 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (s4_23 x0 x0 x1).symm) : (op (i1 x0 x1) x1) = (op (op (op (op x0 x0) x1) x1) x1)).trans ((s4_23 (op x0 x0) x1 x1) : (op (op (op (op x0 x0) x1) x1) x1) = (i1 x1 x1)))
    have s4_35 : ∀ (x0 x1 : M), (op x0 x1) = (i1 x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (s4_7 x1 x0).symm) : (op x0 x1) = (op (i1 (op x1 x0) x1) x1)).trans ((s4_33 (op x1 x0) x1) : (op (i1 (op x1 x0) x1) x1) = (i1 x1 x1)))
    have s4_41 : c900 = c901 := ((((((s4_6 c900 c900).symm : c900 = (op c900 (i1 c900 c900))).trans ((congrArg (fun (h : M) => (op c900 h)) (s4_35 c910 c900).symm) : (op c900 (i1 c900 c900)) = (op c900 (op c910 c900)))).trans (s4_8 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))).trans ((congrArg (fun (h : M) => (op c901 h)) (s4_35 c910 c901)) : (op c901 (op c910 c901)) = (op c901 (i1 c901 c901)))).trans ((s4_6 c901 c901) : (op c901 (i1 c901 c901)) = c901))
    exact (s4_41 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 (i2 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x0)) x1) x0 (e4 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 (op x2 x0))) (op x0 x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op x0 x1) (op x0 (op x2 x0))) (op x0 x1)) x0) x0) = x1)
  have e7 : ∀ (x0 x1 : M), (op x0 (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op x0 (i1 x1 x0)) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x0)) x1) = x0)
  obtain ⟨d1, e20⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) (op x1 (op x0 x1))) (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x1 (op x0 x1))) (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e20 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) (op x1 (op x0 x1))) (op x1 x0)) x1) x1)).trans ((e6 x1 x0 x0) : (op (op (op (op (op x1 x0) (op x1 (op x0 x1))) (op x1 x0)) x1) x1) = x0))
  have e31 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 (op x2 x1))) x0) x1) x1) = (i1 x0 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (op x0 (op x1 (op x2 x1))) h) x1) x1)) (e7 x1 x0).symm) : (op (op (op (op x0 (op x1 (op x2 x1))) x0) x1) x1) = (op (op (op (op x0 (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1)).trans ((congrArg (fun (h : M) => (op (op (op (op h (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1)) (e7 x1 x0).symm) : (op (op (op (op x0 (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1) = (op (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1))).trans ((e6 x1 (i1 x0 x1) x2) : (op (op (op (op (op x1 (i1 x0 x1)) (op x1 (op x2 x1))) (op x1 (i1 x0 x1))) x1) x1) = (i1 x0 x1)))
  have e191 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) x2) x2) = (i1 x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) x2) x2)) (e7 x2 x1).symm) : (op (op (op (op x0 x1) x0) x2) x2) = (op (op (op (op x0 (op x2 (i1 x1 x2))) x0) x2) x2)).trans ((congrArg (fun (h : M) => (op (op (op (op x0 (op x2 h)) x0) x2) x2)) (e31 x1 x2 x0).symm) : (op (op (op (op x0 (op x2 (i1 x1 x2))) x0) x2) x2) = (op (op (op (op x0 (op x2 (op (op (op (op x1 (op x2 (op x0 x2))) x1) x2) x2))) x0) x2) x2))).trans ((e31 x0 x2 (op (op (op x1 (op x2 (op x0 x2))) x1) x2)) : (op (op (op (op x0 (op x2 (op (op (op (op x1 (op x2 (op x0 x2))) x1) x2) x2))) x0) x2) x2) = (i1 x0 x2)))
  have e193 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x2) = (i1 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x2) x2)) (e7 x1 x0).symm) : (op (op (op x0 x1) x2) x2) = (op (op (op (op x1 (i1 x0 x1)) x1) x2) x2)).trans ((e191 x1 (i1 x0 x1) x2) : (op (op (op (op x1 (i1 x0 x1)) x1) x2) x2) = (i1 x1 x2)))
  have e216 : ∀ (x0 x1 x2 : M), (i2 x0 (op (op x1 x0) x2)) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (i2 h (op (op x1 x0) x2))) (e7 x2 x0).symm) : (i2 x0 (op (op x1 x0) x2)) = (i2 (op x2 (i1 x0 x2)) (op (op x1 x0) x2))).trans ((congrArg (fun (h : M) => (i2 (op x2 h) (op (op x1 x0) x2))) (e193 x1 x0 x2).symm) : (i2 (op x2 (i1 x0 x2)) (op (op x1 x0) x2)) = (i2 (op x2 (op (op (op x1 x0) x2) x2)) (op (op x1 x0) x2)))).trans ((e10 x2 (op (op x1 x0) x2)) : (i2 (op x2 (op (op (op x1 x0) x2) x2)) (op (op x1 x0) x2)) = x2))
  have e239 : ∀ (x0 x1 x2 : M), (i2 x0 (op x1 x2)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i2 x0 (op h x2))) (e22 x1 x0).symm) : (i2 x0 (op x1 x2)) = (i2 x0 (op (op (d1 x1 x0) x0) x2))).trans ((e216 x0 (d1 x1 x0) x2) : (i2 x0 (op (op (d1 x1 x0) x0) x2)) = x2))
  have e282 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e10 x0 (op x0 x1)).symm : x0 = (i2 (op x0 (op (op x0 x1) x0)) (op x0 x1))).trans ((e239 (op x0 (op (op x0 x1) x0)) x0 x1) : (i2 (op x0 (op (op x0 x1) x0)) (op x0 x1)) = x1))
  intro ua ub
  exact (e282 ua ua).symm.trans (e282 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x0) (op x1 (op x2 x1))) (op x1 x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
