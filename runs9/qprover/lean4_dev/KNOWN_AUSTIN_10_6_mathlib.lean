import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x2 (op x0 x0)) x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x2 (op x0 x0)) x2)) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900).symm : c900 = (op (op c900 c900) (op (op c900 (op c900 c900)) c900))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op (op c900 h) c900))) s2_4) : (op (op c900 c900) (op (op c900 (op c900 c900)) c900)) = (op (op c900 c900) (op (op c900 (op c901 c901)) c900)))).trans ((s2_3 c900 c900 c901) : (op (op c900 c900) (op (op c900 (op c901 c901)) c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) = x2)
    have s4_6 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
    have s4_9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 x2)) x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 (op x2 x2)) x1))) (s4_6 x0).symm) : (op x0 (op (op x1 (op x2 x2)) x1)) = (op (op (i1 x0) (i1 x0)) (op (op x1 (op x2 x2)) x1))).trans ((s4_5 (i1 x0) x1 x2) : (op (op (i1 x0) (i1 x0)) (op (op x1 (op x2 x2)) x1)) = x2))
    have s4_13 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (s4_9 (op (op (op x0 (op x1 x1)) x0) (op x2 x2)) x0 x1).symm) : (op x0 x1) = (op x0 (op (op (op (op x0 (op x1 x1)) x0) (op x2 x2)) (op (op x0 (op x1 x1)) x0)))).trans ((s4_9 x0 (op (op x0 (op x1 x1)) x0) x2) : (op x0 (op (op (op (op x0 (op x1 x1)) x0) (op x2 x2)) (op (op x0 (op x1 x1)) x0))) = x2))
    exact (((s4_13 c900 c900 c900).symm : c900 = (op c900 c900)).trans ((s4_13 c900 c900 c901) : (op c900 c900) = c901))
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e10 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 x0) (op (op x1 (op x2 x2)) x1)) = x2)
  have e11 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e13 : ∀ (x0 x1 : M), (op (i2 x0 x1) x1) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) x1) = x0)
  obtain ⟨d2, e49⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (op x0 (op x0 x0)) x0) := ⟨fun x0 => (op (op x0 (op x0 x0)) x0), fun x0 => rfl⟩
  have e51 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e49 x1)) : (op (op x0 x0) (d2 x1)) = (op (op x0 x0) (op (op x1 (op x1 x1)) x1))).trans ((e10 x0 x1 x1) : (op (op x0 x0) (op (op x1 (op x1 x1)) x1)) = x1))
  have e69 : ∀ (x0 x1 : M), (op x0 (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1))) (e11 x0).symm) : (op x0 (d2 x1)) = (op (op (i1 x0) (i1 x0)) (d2 x1))).trans ((e51 (i1 x0) x1) : (op (op (i1 x0) (i1 x0)) (d2 x1)) = x1))
  have e103 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e13 x0 (d2 x1)).symm : x0 = (op (i2 x0 (d2 x1)) (d2 x1))).trans ((e69 (i2 x0 (d2 x1)) x1) : (op (i2 x0 (d2 x1)) (d2 x1)) = x1))
  intro ua ub
  exact (e103 ua ua).symm.trans (e103 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x2 (op x0 x0)) x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
