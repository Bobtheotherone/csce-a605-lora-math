import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op (op x2 x3) (op (op x0 (op x3 x0)) (op x2 x2))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op (op x2 x3) (op (op x0 (op x3 x0)) (op x2 x2)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x1 x2) (op (op x3 (op x2 x3)) (op x1 x1)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 x1) (op (op x1 x2) (op (op x3 (op x2 x3)) (op x1 x1)))) = x3)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c900 c910 c900).symm : c900 = (op (op c900 c900) (op (op c900 c910) (op (op c900 (op c910 c900)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op (op c900 c910) (op h (op c900 c900))))) s2_4) : (op (op c900 c900) (op (op c900 c910) (op (op c900 (op c910 c900)) (op c900 c900)))) = (op (op c900 c900) (op (op c900 c910) (op (op c901 (op c910 c901)) (op c900 c900)))))).trans ((s2_3 c900 c900 c910 c901) : (op (op c900 c900) (op (op c900 c910) (op (op c901 (op c910 c901)) (op c900 c900)))) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have j4 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c910)) = (op c901 (op c910 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x1 x2) (op (op x3 (op x2 x3)) (op x1 x1)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 x1) (op (op x1 x2) (op (op x3 (op x2 x3)) (op x1 x1)))) = x3)
    have s4_6 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
    have s4_8 : (op c900 (op c910 c910)) = (op c901 (op c910 c910)) := (hyp : (op c900 (op c910 c910)) = (op c901 (op c910 c910)))
    have s4_14 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x1 x2) (op x3 (op x1 x1)))) = (i1 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) (op (op x1 x2) (op h (op x1 x1))))) (s4_6 x3 x2).symm) : (op (op x0 x1) (op (op x1 x2) (op x3 (op x1 x1)))) = (op (op x0 x1) (op (op x1 x2) (op (op (i1 x3 x2) (op x2 (i1 x3 x2))) (op x1 x1))))).trans ((s4_5 x0 x1 x2 (i1 x3 x2)) : (op (op x0 x1) (op (op x1 x2) (op (op (i1 x3 x2) (op x2 (i1 x3 x2))) (op x1 x1)))) = (i1 x3 x2)))
    have s4_24 : ∀ (x0 : M), (i1 c900 x0) = (i1 c901 x0) := fun x0 => ((((s4_14 x0 c910 x0 c900).symm : (i1 c900 x0) = (op (op x0 c910) (op (op c910 x0) (op c900 (op c910 c910))))).trans ((congrArg (fun (h : M) => (op (op x0 c910) (op (op c910 x0) h))) s4_8) : (op (op x0 c910) (op (op c910 x0) (op c900 (op c910 c910)))) = (op (op x0 c910) (op (op c910 x0) (op c901 (op c910 c910)))))).trans ((s4_14 x0 c910 x0 c901) : (op (op x0 c910) (op (op c910 x0) (op c901 (op c910 c910)))) = (i1 c901 x0)))
    have s4_29 : c900 = c901 := (((((s4_6 c900 c900).symm : c900 = (op (i1 c900 c900) (op c900 (i1 c900 c900)))).trans ((congrArg (fun (h : M) => (op h (op c900 (i1 c900 c900)))) (s4_24 c900)) : (op (i1 c900 c900) (op c900 (i1 c900 c900))) = (op (i1 c901 c900) (op c900 (i1 c900 c900))))).trans ((congrArg (fun (h : M) => (op (i1 c901 c900) (op c900 h))) (s4_24 c900)) : (op (i1 c901 c900) (op c900 (i1 c900 c900))) = (op (i1 c901 c900) (op c900 (i1 c901 c900))))).trans ((s4_6 c901 c900) : (op (i1 c901 c900) (op c900 (i1 c901 c900))) = c901))
    exact (s4_29 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (i2 x2 x1) (op x1 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x1))) (fun a b h => j4 x1 a b h) x2)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op x1 x2) (op (op x3 (op x2 x3)) (op x1 x1)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 x1) (op (op x1 x2) (op (op x3 (op x2 x3)) (op x1 x1)))) = x3)
  have e9 : ∀ (x0 x1 : M), (op (i2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => ((e4 x1 x0) : (op (i2 x0 x1) (op x1 x1)) = x0)
  obtain ⟨d1, e17⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x0) (op (op x0 (op x0 x0)) (op x1 x1))) := ⟨fun x0 x1 => (op (op x1 x0) (op (op x0 (op x0 x0)) (op x1 x1))), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e17 x2 x1)) : (op (op x0 x1) (d1 x2 x1)) = (op (op x0 x1) (op (op x1 x2) (op (op x2 (op x2 x2)) (op x1 x1))))).trans ((e6 x0 x1 x2 x2) : (op (op x0 x1) (op (op x1 x2) (op (op x2 (op x2 x2)) (op x1 x1)))) = x2))
  have e39 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (op x2 x2)))) (e9 x0 x2).symm) : (op x0 (d1 x1 (op x2 x2))) = (op (op (i2 x0 x2) (op x2 x2)) (d1 x1 (op x2 x2)))).trans ((e19 (i2 x0 x2) (op x2 x2) x1) : (op (op (i2 x0 x2) (op x2 x2)) (d1 x1 (op x2 x2))) = x1))
  have e54 : ∀ (x0 x2 x3 : M), (d1 (op x0 x3) (op x2 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d1 h (op x2 x2)), (e39 x0 h x2)⟩) (d1 (op x0 x3) (op x2 x2)) x3 (e39 x0 (op x0 x3) x2)
  obtain ⟨d2, e55⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 x0 (op x0 x0)) := ⟨fun x0 => (d1 x0 (op x0 x0)), fun x0 => rfl⟩
  have e57 : ∀ (x0 x1 : M), (op x0 (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e55 x1)) : (op x0 (d2 x1)) = (op x0 (d1 x1 (op x1 x1)))).trans ((e39 x0 x1 x1) : (op x0 (d1 x1 (op x1 x1))) = x1))
  have e58 : ∀ (x0 x1 : M), (d2 (op x0 x1)) = x1 := fun x0 x1 => (((e55 (op x0 x1)) : (d2 (op x0 x1)) = (d1 (op x0 x1) (op (op x0 x1) (op x0 x1)))).trans ((e54 x0 (op x0 x1) x1) : (d1 (op x0 x1) (op (op x0 x1) (op x0 x1))) = x1))
  have e87 : ∀ (x0 x1 : M), (d2 x0) = (op x1 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h)) (e9 x0 x1).symm) : (d2 x0) = (d2 (op (i2 x0 x1) (op x1 x1)))).trans ((e58 (i2 x0 x1) (op x1 x1)) : (d2 (op (i2 x0 x1) (op x1 x1))) = (op x1 x1)))
  have e95 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e57 (i2 x1 x0) x0).symm : x0 = (op (i2 x1 x0) (d2 x0))).trans ((congrArg (fun (h : M) => (op (i2 x1 x0) h)) (e87 x0 x0)) : (op (i2 x1 x0) (d2 x0)) = (op (i2 x1 x0) (op x0 x0)))).trans ((e9 x1 x0) : (op (i2 x1 x0) (op x0 x0)) = x1))
  intro ua ub
  exact (e95 ua ua).symm.trans (e95 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x2) (op (op x2 x3) (op (op x0 (op x3 x0)) (op x2 x2))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
