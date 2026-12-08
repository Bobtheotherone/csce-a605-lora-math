import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x1 x0)) x1) (op x1 (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x1 x0)) x1) (op x1 (op x2 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x0 x1)) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 (op x0 x1)) x0) (op x0 (op x2 x0)))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op (op c900 (op c910 c900)) c910) (op c910 (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op h c910) (op c910 (op c900 c910))))) s2_4) : (op c910 (op (op (op c900 (op c910 c900)) c910) (op c910 (op c900 c910)))) = (op c910 (op (op (op c901 (op c910 c901)) c910) (op c910 (op c900 c910)))))).trans ((s2_3 c910 c901 c900) : (op c910 (op (op (op c901 (op c910 c901)) c910) (op c910 (op c900 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have j4 : ∀ (c910 c900 c901 : M), (op (op c900 (op c910 c900)) c910) = (op (op c901 (op c910 c901)) c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s4_5 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x0 x1)) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 (op x0 x1)) x0) (op x0 (op x2 x0)))) = x1)
    have s4_8 : (op (op c900 (op c910 c900)) c910) = (op (op c901 (op c910 c901)) c910) := (hyp : (op (op c900 (op c910 c900)) c910) = (op (op c901 (op c910 c901)) c910))
    have s4_16 : c900 = c901 := ((((s4_5 c910 c900 c900).symm : c900 = (op c910 (op (op (op c900 (op c910 c900)) c910) (op c910 (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op h (op c910 (op c900 c910))))) s4_8) : (op c910 (op (op (op c900 (op c910 c900)) c910) (op c910 (op c900 c910)))) = (op c910 (op (op (op c901 (op c910 c901)) c910) (op c910 (op c900 c910)))))).trans ((s4_5 c910 c901 c900) : (op c910 (op (op (op c901 (op c910 c901)) c910) (op c910 (op c900 c910)))) = c901))
    exact (s4_16 : c900 = c901)
  obtain ⟨i2, e4⟩ : ∃ i2 : M → M → M, ∀ (x1 x2 : M), (op (op (i2 x2 x1) (op x1 (i2 x2 x1))) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) x1)) (fun a b h => j4 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x0 (op x1 x0)) x1)) (fun a b h => j4 x1 a b h) x2)⟩
  have e5 : ∀ (x0 x1 : M), (i2 (op (op x0 (op x1 x0)) x1) x1) = x0 := fun x0 x1 => j4 x1 (i2 (op (op x0 (op x1 x0)) x1) x1) x0 (e4 x1 (op (op x0 (op x1 x0)) x1))
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 (op x0 x1)) x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 (op x0 x1)) x0) (op x0 (op x2 x0)))) = x1)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e10 : ∀ (x0 x1 : M), (i2 (op (op x0 (op x1 x0)) x1) x1) = x0 := fun x0 x1 => ((e5 x0 x1) : (i2 (op (op x0 (op x1 x0)) x1) x1) = x0)
  have e13 : ∀ (x1 x2 : M), (op (op (i2 x2 x1) (op x1 (i2 x2 x1))) x1) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i2 h x1)) (fun (h : M) => ⟨(op (op h (op x1 h)) x1), (e10 h x1)⟩) (op (op (i2 x2 x1) (op x1 (i2 x2 x1))) x1) x2 (e10 (i2 x2 x1) x1)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x0)) x1) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) x1), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) x1) = (d1 x0 x1) := fun x0 x1 => ((e14 x0 x1).symm : (op (op x0 (op x1 x0)) x1) = (d1 x0 x1))
  have e17 : ∀ (x0 x1 : M), (d1 (i2 x0 x1) x1) = x0 := fun x0 x1 => (((e14 (i2 x0 x1) x1) : (d1 (i2 x0 x1) x1) = (op (op (i2 x0 x1) (op x1 (i2 x0 x1))) x1)).trans ((e13 x1 x0) : (op (op (i2 x0 x1) (op x1 (i2 x0 x1))) x1) = x0))
  have e24 : ∀ (x0 x1 : M), (i1 (op x0 (d1 x1 x0)) (op x1 (op x0 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (op x1 (op x0 x1)))) (e15 x1 x0).symm) : (i1 (op x0 (d1 x1 x0)) (op x1 (op x0 x1))) = (i1 (op x0 (op (op x1 (op x0 x1)) x0)) (op x1 (op x0 x1)))).trans ((e8 x0 (op x1 (op x0 x1))) : (i1 (op x0 (op (op x1 (op x0 x1)) x0)) (op x1 (op x0 x1))) = x0))
  have e30 : ∀ (x0 x1 : M), (i1 (op x0 x1) (op (i2 x1 x0) (op x0 (i2 x1 x0)))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (op (i2 x1 x0) (op x0 (i2 x1 x0))))) (e17 x1 x0).symm) : (i1 (op x0 x1) (op (i2 x1 x0) (op x0 (i2 x1 x0)))) = (i1 (op x0 (d1 (i2 x1 x0) x0)) (op (i2 x1 x0) (op x0 (i2 x1 x0))))).trans ((e24 x0 (i2 x1 x0)) : (i1 (op x0 (d1 (i2 x1 x0) x0)) (op (i2 x1 x0) (op x0 (i2 x1 x0)))) = x0))
  have e34 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op x0 (op x2 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x0 (op x2 x0))))) (e15 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op x0 (op x2 x0)))) = (op x0 (op (op (op x1 (op x0 x1)) x0) (op x0 (op x2 x0))))).trans ((e6 x0 x1 x2) : (op x0 (op (op (op x1 (op x0 x1)) x0) (op x0 (op x2 x0)))) = x1))
  obtain ⟨d2, e36⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op (d1 x0 x1) (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e36 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op x0 (op x1 x0))))).trans ((e34 x0 x1 x1) : (op x0 (op (d1 x1 x0) (op x0 (op x1 x0)))) = x1))
  have e44 : ∀ (x0 x1 x2 : M), (op (i1 x0 x1) (op (d1 x2 (i1 x0 x1)) x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (i1 x0 x1) (op (d1 x2 (i1 x0 x1)) h))) (e7 x0 x1).symm) : (op (i1 x0 x1) (op (d1 x2 (i1 x0 x1)) x0)) = (op (i1 x0 x1) (op (d1 x2 (i1 x0 x1)) (op (i1 x0 x1) (op x1 (i1 x0 x1)))))).trans ((e34 (i1 x0 x1) x2 x1) : (op (i1 x0 x1) (op (d1 x2 (i1 x0 x1)) (op (i1 x0 x1) (op x1 (i1 x0 x1))))) = x2))
  have e145 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op x0 x2))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op (d1 x1 h) (op x0 x2)))) (e30 x0 x2).symm) : (op x0 (op (d1 x1 x0) (op x0 x2))) = (op x0 (op (d1 x1 (i1 (op x0 x2) (op (i2 x2 x0) (op x0 (i2 x2 x0))))) (op x0 x2)))).trans ((congrArg (fun (h : M) => (op h (op (d1 x1 (i1 (op x0 x2) (op (i2 x2 x0) (op x0 (i2 x2 x0))))) (op x0 x2)))) (e30 x0 x2).symm) : (op x0 (op (d1 x1 (i1 (op x0 x2) (op (i2 x2 x0) (op x0 (i2 x2 x0))))) (op x0 x2))) = (op (i1 (op x0 x2) (op (i2 x2 x0) (op x0 (i2 x2 x0)))) (op (d1 x1 (i1 (op x0 x2) (op (i2 x2 x0) (op x0 (i2 x2 x0))))) (op x0 x2))))).trans ((e44 (op x0 x2) (op (i2 x2 x0) (op x0 (i2 x2 x0))) x1) : (op (i1 (op x0 x2) (op (i2 x2 x0) (op x0 (i2 x2 x0)))) (op (d1 x1 (i1 (op x0 x2) (op (i2 x2 x0) (op x0 (i2 x2 x0))))) (op x0 x2))) = x1))
  have e229 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (d1 x1 x0) h))) (e38 x0 x2).symm) : (op x0 (op (d1 x1 x0) x2)) = (op x0 (op (d1 x1 x0) (op x0 (d2 x2 x0))))).trans ((e145 x0 x1 (d2 x2 x0)) : (op x0 (op (d1 x1 x0) (op x0 (d2 x2 x0)))) = x1))
  have e302 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e38 (d1 x2 x0) x1).symm) : (op x0 x1) = (op x0 (op (d1 x2 x0) (d2 x1 (d1 x2 x0))))).trans ((e229 x0 x2 (d2 x1 (d1 x2 x0))) : (op x0 (op (d1 x2 x0) (d2 x1 (d1 x2 x0)))) = x2))
  intro ua ub
  exact (e302 ua ua ua).symm.trans (e302 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 (op x1 x0)) x1) (op x1 (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
