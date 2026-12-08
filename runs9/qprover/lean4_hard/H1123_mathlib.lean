import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op x1 (op x1 x0)) x0)) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op x1 (op x1 x0)) x0)) (op x2 x1))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op (op c910 (op c910 c900)) c900)) = (op c901 (op (op c910 (op c910 c901)) c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op (op x0 (op x0 x1)) x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op (op x0 (op x0 x1)) x1)) (op x2 x0))) = x1)
    have s2_4 : (op c900 (op (op c910 (op c910 c900)) c900)) = (op c901 (op (op c910 (op c910 c901)) c901)) := (hyp : (op c900 (op (op c910 (op c910 c900)) c900)) = (op c901 (op (op c910 (op c910 c901)) c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 c910) (op (op c900 (op (op c910 (op c910 c900)) c900)) (op c900 c910)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) (op h (op c900 c910)))) s2_4) : (op (op c910 c910) (op (op c900 (op (op c910 (op c910 c900)) c900)) (op c900 c910))) = (op (op c910 c910) (op (op c901 (op (op c910 (op c910 c901)) c901)) (op c900 c910))))).trans ((s2_3 c910 c901 c900) : (op (op c910 c910) (op (op c901 (op (op c910 (op c910 c901)) c901)) (op c900 c910))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (op x1 (op x1 (i1 x2 x1))) (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op (op x1 (op x1 x0)) x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op (op x1 (op x1 x0)) x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op (op x0 (op x0 x1)) x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op (op x0 (op x0 x1)) x1)) (op x2 x0))) = x1)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (op x1 (op x1 (i1 x0 x1))) (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (op x1 (op x1 (i1 x0 x1))) (i1 x0 x1))) = x0)
    have s4_8 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s4_11 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x1 (op x2 x0))) = (i1 x1 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x2 x0)))) (s4_6 x1 x0).symm) : (op (op x0 x0) (op x1 (op x2 x0))) = (op (op x0 x0) (op (op (i1 x1 x0) (op (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0))) (op x2 x0)))).trans ((s4_5 x0 (i1 x1 x0) x2) : (op (op x0 x0) (op (op (i1 x1 x0) (op (op x0 (op x0 (i1 x1 x0))) (i1 x1 x0))) (op x2 x0))) = (i1 x1 x0)))
    have s4_12 : (i1 c900 c910) = (i1 c901 c910) := ((((s4_11 c910 c900 c910).symm : (i1 c900 c910) = (op (op c910 c910) (op c900 (op c910 c910)))).trans ((congrArg (fun (h : M) => (op (op c910 c910) h)) s4_8) : (op (op c910 c910) (op c900 (op c910 c910))) = (op (op c910 c910) (op c901 (op c910 c910))))).trans ((s4_11 c910 c901 c910) : (op (op c910 c910) (op c901 (op c910 c910))) = (i1 c901 c910)))
    have s4_20 : c900 = c901 := ((((((s4_6 c900 c910).symm : c900 = (op (i1 c900 c910) (op (op c910 (op c910 (i1 c900 c910))) (i1 c900 c910)))).trans ((congrArg (fun (h : M) => (op h (op (op c910 (op c910 (i1 c900 c910))) (i1 c900 c910)))) s4_12) : (op (i1 c900 c910) (op (op c910 (op c910 (i1 c900 c910))) (i1 c900 c910))) = (op (i1 c901 c910) (op (op c910 (op c910 (i1 c900 c910))) (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op (op c910 (op c910 h)) (i1 c900 c910)))) s4_12) : (op (i1 c901 c910) (op (op c910 (op c910 (i1 c900 c910))) (i1 c900 c910))) = (op (i1 c901 c910) (op (op c910 (op c910 (i1 c901 c910))) (i1 c900 c910))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c910) (op (op c910 (op c910 (i1 c901 c910))) h))) s4_12) : (op (i1 c901 c910) (op (op c910 (op c910 (i1 c901 c910))) (i1 c900 c910))) = (op (i1 c901 c910) (op (op c910 (op c910 (i1 c901 c910))) (i1 c901 c910))))).trans ((s4_6 c901 c910) : (op (i1 c901 c910) (op (op c910 (op c910 (i1 c901 c910))) (i1 c901 c910))) = c901))
    exact (s4_20 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op x0 (op x1 x1)) x1) x0 (e4 x1 (op x0 (op x1 x1)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x1 (op (op x0 (op x0 x1)) x1)) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x1 (op (op x0 (op x0 x1)) x1)) (op x2 x0))) = x1)
  have e10 : ∀ (x0 x1 : M), (i2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op x0 (op x1 x1)) x1) = x0)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 (op x1 x0)) x0)) := ⟨fun x0 x1 => (op x0 (op (op x1 (op x1 x0)) x0)), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op x0 (op (op x1 (op x1 x0)) x0)) = (d1 x0 x1) := fun x0 x1 => ((e14 x0 x1).symm : (op x0 (op (op x1 (op x1 x0)) x0)) = (d1 x0 x1))
  have e23 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d1 x1 x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x2 x0)))) (e15 x1 x0).symm) : (op (op x0 x0) (op (d1 x1 x0) (op x2 x0))) = (op (op x0 x0) (op (op x1 (op (op x0 (op x0 x1)) x1)) (op x2 x0)))).trans ((e6 x0 x1 x2) : (op (op x0 x0) (op (op x1 (op (op x0 (op x0 x1)) x1)) (op x2 x0))) = x1))
  have e24 : ∀ (x0 x2 x3 : M), (op (d1 (op (op x0 x0) x3) x0) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (d1 h x0) (op x2 x0)), (e23 x0 h x2)⟩) (op (d1 (op (op x0 x0) x3) x0) (op x2 x0)) x3 (e23 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d2, e25⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op x0 x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op x0 x1)), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e25 x1 x0)) : (op (op x0 x0) (d2 x1 x0)) = (op (op x0 x0) (op (d1 x1 x0) (op x1 x0)))).trans ((e23 x0 x1 x1) : (op (op x0 x0) (op (d1 x1 x0) (op x1 x0))) = x1))
  have e28 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e25 (op (op x0 x0) x1) x0) : (d2 (op (op x0 x0) x1) x0) = (op (d1 (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) x0))).trans ((e24 x0 (op (op x0 x0) x1) x1) : (op (d1 (op (op x0 x0) x1) x0) (op (op (op x0 x0) x1) x0)) = x1))
  have e29 : ∀ (x0 x1 x2 : M), (op (d1 (op (op x0 x0) x1) x0) (op x2 x0)) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (op (d1 (op (op x0 x0) x1) x0) (op x2 x0)) = x1)
  have e42 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x2 x1)) = (d2 x0 x1) := fun x0 x1 x2 => (((e28 x1 (op (d1 x0 x1) (op x2 x1))).symm : (op (d1 x0 x1) (op x2 x1)) = (d2 (op (op x1 x1) (op (d1 x0 x1) (op x2 x1))) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e23 x1 x0 x2)) : (d2 (op (op x1 x1) (op (d1 x0 x1) (op x2 x1))) x1) = (d2 x0 x1)))
  have e54 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = (i2 x1 x0) := fun x0 x1 => (((e10 (d1 (op (op x0 x0) x1) x0) x0).symm : (d1 (op (op x0 x0) x1) x0) = (i2 (op (d1 (op (op x0 x0) x1) x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (i2 h x0)) (e29 x0 x1 x0)) : (i2 (op (d1 (op (op x0 x0) x1) x0) (op x0 x0)) x0) = (i2 x1 x0)))
  have e88 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h (op x2 x1))) (e54 x1 x0).symm) : (op (i2 x0 x1) (op x2 x1)) = (op (d1 (op (op x1 x1) x0) x1) (op x2 x1))).trans ((e42 (op (op x1 x1) x0) x1 x2) : (op (d1 (op (op x1 x1) x0) x1) (op x2 x1)) = (d2 (op (op x1 x1) x0) x1))).trans ((e28 x1 x0) : (d2 (op (op x1 x1) x0) x1) = x0))
  have e89 : ∀ (x1 x2 x3 : M), (i2 (op x3 (op x2 x1)) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x2 x1))) (fun (h : M) => ⟨(i2 h x1), (e88 h x1 x2)⟩) (i2 (op x3 (op x2 x1)) x1) x3 (e88 (op x3 (op x2 x1)) x1 x2)
  have e90 : ∀ (x0 x1 x2 : M), (i2 (op x0 (op x1 x2)) x2) = x0 := fun x0 x1 x2 => ((e89 x2 x1 x0) : (i2 (op x0 (op x1 x2)) x2) = x0)
  have e95 : ∀ (x0 x1 x2 : M), (op (i2 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 (d2 x1 x2)) h)) (e27 x2 x1).symm) : (op (i2 x0 (d2 x1 x2)) x1) = (op (i2 x0 (d2 x1 x2)) (op (op x2 x2) (d2 x1 x2)))).trans ((e88 x0 (d2 x1 x2) (op x2 x2)) : (op (i2 x0 (d2 x1 x2)) (op (op x2 x2) (d2 x1 x2))) = x0))
  have e100 : ∀ (x0 x1 : M), (i2 (d1 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i2 h x0)) (e15 x0 x1).symm) : (i2 (d1 x0 x1) x0) = (i2 (op x0 (op (op x1 (op x1 x0)) x0)) x0)).trans ((e90 x0 (op x1 (op x1 x0)) x0) : (i2 (op x0 (op (op x1 (op x1 x0)) x0)) x0) = x0))
  have e111 : ∀ (x0 x1 x2 : M), (op (i2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i2 x0 x1) h)) (e95 x2 x1 x0).symm) : (op (i2 x0 x1) x2) = (op (i2 x0 x1) (op (i2 x2 (d2 x1 x0)) x1))).trans ((e88 x0 x1 (i2 x2 (d2 x1 x0))) : (op (i2 x0 x1) (op (i2 x2 (d2 x1 x0)) x1)) = x0))
  have e124 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e100 x0 x2).symm) : (op x0 x1) = (op (i2 (d1 x0 x2) x0) x1)).trans ((e111 (d1 x0 x2) x0 x1) : (op (i2 (d1 x0 x2) x0) x1) = (d1 x0 x2)))
  have e141 : ∀ (x0 x1 x2 : M), (d1 (op x0 x0) x1) = x2 := fun x0 x1 x2 => (((e124 (op x0 x0) (d2 x2 x0) x1).symm : (d1 (op x0 x0) x1) = (op (op x0 x0) (d2 x2 x0))).trans ((e27 x0 x2) : (op (op x0 x0) (d2 x2 x0)) = x2))
  intro ua ub
  exact (e141 ua ua ua).symm.trans (e141 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op x1 (op x1 x0)) x0)) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
