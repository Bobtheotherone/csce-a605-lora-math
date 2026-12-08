import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) x1) (op x1 (op (op x0 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) x1) (op x1 (op (op x0 x1) (op x2 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 c910) = (op c901 c910) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x1)
    have s2_4 : (op c900 c910) = (op c901 c910) := (hyp : (op c900 c910) = (op c901 c910))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 c910) c910) (op c910 (op (op c900 c910) (op c900 c910))))).trans ((congrArg (fun (h : M) => (op (op (op c910 c910) c910) (op c910 (op h (op c900 c910))))) s2_4) : (op (op (op c910 c910) c910) (op c910 (op (op c900 c910) (op c900 c910)))) = (op (op (op c910 c910) c910) (op c910 (op (op c901 c910) (op c900 c910)))))).trans ((s2_3 c910 c901 c900) : (op (op (op c910 c910) c910) (op c910 (op (op c901 c910) (op c900 c910)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) x1) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x1)) (fun a b h => j2 x1 a b h) x2)⟩
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 x0) x0) (op x0 (op (op x1 x0) (op x2 x0)))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op (op x0 x0) x0) x3) x0) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) x0) h)) (fun (h : M) => ⟨(op x0 (op (op h x0) (op x2 x0))), (e4 x0 h x2)⟩) (op x0 (op (op (op (op (op x0 x0) x0) x3) x0) (op x2 x0))) x3 (e4 x0 (op (op (op x0 x0) x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 x1) (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op (op x0 x1) (op x0 x1))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) (op x1 x0))) = (d1 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op x0 (op (op x1 x0) (op x1 x0))) = (d1 x1 x0))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op (op x0 x0) x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op (op x0 x0) x0) x1) x0) : (d1 (op (op (op x0 x0) x0) x1) x0) = (op x0 (op (op (op (op (op x0 x0) x0) x1) x0) (op (op (op (op x0 x0) x0) x1) x0)))).trans ((e9 x0 (op (op (op x0 x0) x0) x1) x1) : (op x0 (op (op (op (op (op x0 x0) x0) x1) x0) (op (op (op (op x0 x0) x0) x1) x0))) = x1))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op (op (op x0 x0) x0) x1) x0) (op x2 x0))) = x1 := fun x0 x1 x2 => ((e9 x0 x2 x1) : (op x0 (op (op (op (op (op x0 x0) x0) x1) x0) (op x2 x0))) = x1)
  have e26 : ∀ (x0 x2 : M), (op (op (op x0 x0) x0) (d1 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(op (op (op x0 x0) x0) h), (e13 x0 h)⟩) (op (op (op x0 x0) x0) (d1 x2 x0)) x2 (e13 x0 (d1 x2 x0))
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x1) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 x1) x1) x0), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op (op x0 x0) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e27 x1 x0).symm : (op (op (op x0 x0) x0) x1) = (d2 x1 x0))
  have e30 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e27 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (op (op x1 x1) x1) (d1 x0 x1))).trans ((e26 x1 x0) : (op (op (op x1 x1) x1) (d1 x0 x1)) = x0))
  have e36 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 (i1 x1 x0) x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e5 x1 x0).symm) : (op x0 (op x1 x1)) = (op x0 (op x1 (op (i1 x1 x0) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h (op (i1 x1 x0) x0)))) (e5 x1 x0).symm) : (op x0 (op x1 (op (i1 x1 x0) x0))) = (op x0 (op (op (i1 x1 x0) x0) (op (i1 x1 x0) x0))))).trans ((e11 x0 (i1 x1 x0)) : (op x0 (op (op (i1 x1 x0) x0) (op (i1 x1 x0) x0))) = (d1 (i1 x1 x0) x0)))
  have e106 : ∀ (x0 x1 x2 : M), (op x0 (op (op (d2 x1 x0) x0) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op h x0) (op x2 x0)))) (e28 x0 x1).symm) : (op x0 (op (op (d2 x1 x0) x0) (op x2 x0))) = (op x0 (op (op (op (op (op x0 x0) x0) x1) x0) (op x2 x0)))).trans ((e14 x0 x1 x2) : (op x0 (op (op (op (op (op x0 x0) x0) x1) x0) (op x2 x0))) = x1))
  have e107 : ∀ (x0 x2 x3 : M), (op (op (d2 (op x0 x3) x0) x0) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (d2 h x0) x0) (op x2 x0)), (e106 x0 h x2)⟩) (op (op (d2 (op x0 x3) x0) x0) (op x2 x0)) x3 (e106 x0 (op x0 x3) x2)
  have e112 : ∀ (x0 x1 x2 : M), (op (op (d2 (op x0 x1) x0) x0) (op x2 x0)) = x1 := fun x0 x1 x2 => ((e107 x0 x2 x1) : (op (op (d2 (op x0 x1) x0) x0) (op x2 x0)) = x1)
  have e187 : ∀ (x0 x1 x2 : M), (op x0 x0) = (op x0 (op x1 x2)) := fun x0 x1 x2 => (((((e112 x2 (op x0 x0) x1).symm : (op x0 x0) = (op (op (d2 (op x2 (op x0 x0)) x2) x2) (op x1 x2))).trans ((congrArg (fun (h : M) => (op (op (d2 h x2) x2) (op x1 x2))) (e36 x2 x0)) : (op (op (d2 (op x2 (op x0 x0)) x2) x2) (op x1 x2)) = (op (op (d2 (d1 (i1 x0 x2) x2) x2) x2) (op x1 x2)))).trans ((congrArg (fun (h : M) => (op (op h x2) (op x1 x2))) (e30 (i1 x0 x2) x2)) : (op (op (d2 (d1 (i1 x0 x2) x2) x2) x2) (op x1 x2)) = (op (op (i1 x0 x2) x2) (op x1 x2)))).trans ((congrArg (fun (h : M) => (op h (op x1 x2))) (e5 x0 x2)) : (op (op (i1 x0 x2) x2) (op x1 x2)) = (op x0 (op x1 x2))))
  have e291 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e187 x0 (op (d2 x1 x0) x0) (op x0 x0)) : (op x0 x0) = (op x0 (op (op (d2 x1 x0) x0) (op x0 x0)))).trans ((e106 x0 x1 x0) : (op x0 (op (op (d2 x1 x0) x0) (op x0 x0))) = x1))
  intro ua ub
  exact (e291 ua ua).symm.trans (e291 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) x1) (op x1 (op (op x0 x1) (op x2 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
