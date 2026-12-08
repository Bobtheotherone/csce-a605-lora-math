import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) x0) (op x1 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) x0) (op x1 x2)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c910 c910) c910) c900) = (op (op (op c910 c910) c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) x1) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) x1) (op x0 x2)) = x1)
    have s2_4 : (op (op (op c910 c910) c910) c900) = (op (op (op c910 c910) c910) c901) := (hyp : (op (op (op c910 c910) c910) c900) = (op (op (op c910 c910) c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op (op c910 c910) c910) c900) (op c910 c900))).trans ((congrArg (fun (h : M) => (op h (op c910 c900))) s2_4) : (op (op (op (op c910 c910) c910) c900) (op c910 c900)) = (op (op (op (op c910 c910) c910) c901) (op c910 c900)))).trans ((s2_3 c910 c901 c900) : (op (op (op (op c910 c910) c910) c901) (op c910 c900)) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op x1 x1) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x1 x1) x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x1 x1) x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op x1 x1) x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op x1 x1) x1) x0) x1) x0 (e2 x1 (op (op (op x1 x1) x1) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x0) x1) (op x0 x2)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 x0) x0) x1) (op x0 x2)) = x1)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x0) x0) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op (op x0 x0) x0) x1) x0) = x1)
  have e8 : ∀ (x0 x2 : M), (op (op (op x0 x0) x0) (i1 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 h x0)) (fun (h : M) => ⟨(op (op (op x0 x0) x0) h), (e6 x0 h)⟩) (op (op (op x0 x0) x0) (i1 x2 x0)) x2 (e6 x0 (i1 x2 x0))
  obtain ⟨d1, e9⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x1) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 x1) x1) x0), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (op (op x0 x0) x0) x1) = (d1 x1 x0) := fun x0 x1 => ((e9 x1 x0).symm : (op (op (op x0 x0) x0) x1) = (d1 x1 x0))
  have e11 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e9 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op (op x1 x1) x1) x0) x1)).trans ((e6 x1 x0) : (i1 (op (op (op x1 x1) x1) x0) x1) = x0))
  have e12 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e9 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (op x1 x1) x1) (i1 x0 x1))).trans ((e8 x1 x0) : (op (op (op x1 x1) x1) (i1 x0 x1)) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e10 x1 x0).symm) : (op (d1 x0 x1) (op x1 x2)) = (op (op (op (op x1 x1) x1) x0) (op x1 x2))).trans ((e4 x1 x0 x2) : (op (op (op (op x1 x1) x1) x0) (op x1 x2)) = x0))
  have e20 : ∀ (x0 x1 x2 : M), (op (d1 x0 (op (op x1 x1) x1)) (d1 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 (op (op x1 x1) x1)) h)) (e10 x1 x2).symm) : (op (d1 x0 (op (op x1 x1) x1)) (d1 x2 x1)) = (op (d1 x0 (op (op x1 x1) x1)) (op (op (op x1 x1) x1) x2))).trans ((e16 x0 (op (op x1 x1) x1) x2) : (op (d1 x0 (op (op x1 x1) x1)) (op (op (op x1 x1) x1) x2)) = x0))
  have e62 : ∀ (x1 x2 x3 : M), (d1 (op x3 (d1 x2 x1)) (op (op x1 x1) x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (d1 x2 x1))) (fun (h : M) => ⟨(d1 h (op (op x1 x1) x1)), (e20 h x1 x2)⟩) (d1 (op x3 (d1 x2 x1)) (op (op x1 x1) x1)) x3 (e20 (op x3 (d1 x2 x1)) x1 x2)
  obtain ⟨d2, e63⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x0 (op (op x1 x1) x1)) := ⟨fun x0 x1 => (d1 x0 (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e65 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (d1 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x2 x1))) (e63 x0 x1)) : (op (d2 x0 x1) (d1 x2 x1)) = (op (d1 x0 (op (op x1 x1) x1)) (d1 x2 x1))).trans ((e20 x0 x1 x2) : (op (d1 x0 (op (op x1 x1) x1)) (d1 x2 x1)) = x0))
  have e66 : ∀ (x0 x1 x2 : M), (d2 (op x0 (d1 x1 x2)) x2) = x0 := fun x0 x1 x2 => (((e63 (op x0 (d1 x1 x2)) x2) : (d2 (op x0 (d1 x1 x2)) x2) = (d1 (op x0 (d1 x1 x2)) (op (op x2 x2) x2))).trans ((e62 x2 x1 x0) : (d1 (op x0 (d1 x1 x2)) (op (op x2 x2) x2)) = x0))
  have e77 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e12 x2 x1).symm) : (op (d2 x0 x1) x2) = (op (d2 x0 x1) (d1 (i1 x2 x1) x1))).trans ((e65 x0 x1 (i1 x2 x1)) : (op (d2 x0 x1) (d1 (i1 x2 x1) x1)) = x0))
  have e86 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op x0 h) x2)) (e12 x1 x2).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 (d1 (i1 x1 x2) x2)) x2)).trans ((e66 x0 (i1 x1 x2) x2) : (d2 (op x0 (d1 (i1 x1 x2) x2)) x2) = x0))
  have e114 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e86 x0 x2 x0).symm) : (op x0 x1) = (op (d2 (op x0 x2) x0) x1)).trans ((e77 (op x0 x2) x0 x1) : (op (d2 (op x0 x2) x0) x1) = (op x0 x2)))
  have e120 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e10 x1 x0).symm : (d1 x0 x1) = (op (op (op x1 x1) x1) x0)).trans ((e114 (op (op x1 x1) x1) x0 x2) : (op (op (op x1 x1) x1) x0) = (op (op (op x1 x1) x1) x2))).trans ((e10 x1 x2) : (op (op (op x1 x1) x1) x2) = (d1 x2 x1)))
  have e138 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e11 x0 x0).symm : x0 = (i1 (d1 x0 x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e120 x1 x0 x0).symm) : (i1 (d1 x0 x0) x0) = (i1 (d1 x1 x0) x0))).trans ((e11 x1 x0) : (i1 (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e138 ua ua).symm.trans (e138 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 x1) x1) x0) (op x1 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
