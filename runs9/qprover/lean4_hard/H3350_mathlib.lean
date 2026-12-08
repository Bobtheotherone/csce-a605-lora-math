import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op (op x0 x1) x0) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op (op x0 x1) x0) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c900 c910) c900) c900) = (op (op (op c901 c910) c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op (op x2 x0) x2) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op (op (op x2 x0) x2) x2)) x0) = x2)
    have s2_4 : (op (op (op c900 c910) c900) c900) = (op (op (op c901 c910) c901) c901) := (hyp : (op (op (op c900 c910) c900) c900) = (op (op (op c901 c910) c901) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 (op c910 c900)) (op (op (op c900 c910) c900) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 c900)) h) c910)) s2_4) : (op (op (op c910 (op c910 c900)) (op (op (op c900 c910) c900) c900)) c910) = (op (op (op c910 (op c910 c900)) (op (op (op c901 c910) c901) c901)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 (op c910 c900)) (op (op (op c901 c910) c901) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) x1) (i1 x2 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x1) x0) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x1) x0) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op x0 x1) x0) x0) x1) x0 (e2 x1 (op (op (op x0 x1) x0) x0))
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op (op x2 x0) x2) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op (op (op x2 x0) x2) x2)) x0) = x2)
  have e6 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x1) x0) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op (op x0 x1) x0) x0) x1) = x0)
  have e7 : ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) x1) (i1 x2 x1)) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op (op h x1) h) h), (e6 h x1)⟩) (op (op (op (i1 x2 x1) x1) (i1 x2 x1)) (i1 x2 x1)) x2 (e6 (i1 x2 x1) x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) x0) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op (op x0 x1) x0) x0) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e8 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op (op x0 x1) x0) x0) x1)).trans ((e6 x0 x1) : (i1 (op (op (op x0 x1) x0) x0) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e8 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1))).trans ((e7 x1 x0) : (op (op (op (i1 x0 x1) x1) (i1 x0 x1)) (i1 x0 x1)) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e9 x2 x0).symm) : (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = (op (op (op x0 (op x0 x1)) (op (op (op x2 x0) x2) x2)) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op (op (op x2 x0) x2) x2)) x0) = x2))
  have e16 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h x0)), (e15 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) x3 (e15 x0 x1 (op x3 x0))
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (op x1 x0)) (d1 x0 x1)) x1)).trans ((e15 x1 x0 x0) : (op (op (op x1 (op x1 x0)) (d1 x0 x1)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1))).trans ((e16 x1 (op x0 x1) x0) : (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1)) = x0))
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e16 x0 x1 x2) : (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = x2)
  have e22 : ∀ (x0 x1 x3 : M), (d1 (op (op (op x0 (op x0 x1)) x3) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (fun (h : M) => ⟨(d1 h x0), (e15 x0 x1 h)⟩) (d1 (op (op (op x0 (op x0 x1)) x3) x0) x0) x3 (e15 x0 x1 (op (op (op x0 (op x0 x1)) x3) x0))
  have e23 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e22 x0 x1 x2) : (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0) = x2)
  have e24 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e11 x2 x0).symm) : (op (op (op x0 (op x0 x1)) x2) x0) = (op (op (op x0 (op x0 x1)) (d1 (i1 x2 x0) x0)) x0)).trans ((e15 x0 x1 (i1 x2 x0)) : (op (op (op x0 (op x0 x1)) (d1 (i1 x2 x0) x0)) x0) = (i1 x2 x0)))
  have e32 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d2 (d1 x0 x1) x0) := fun x0 x1 => (((e20 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d2 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1)) : (d2 (op (op (op x0 x1) x0) x0) x0) = (d2 (d1 x0 x1) x0)))
  have e50 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 x2 (d1 (op x2 x0) x0)) := fun x0 x1 x2 => (((e20 (op x0 (op x0 x1)) (d1 (op x2 x0) x0)).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x2 x0) x0))) (e21 x0 x1 x2)) : (d2 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0)) = (d2 x2 (d1 (op x2 x0) x0))))
  have e56 : ∀ (x0 x1 : M), (d1 (d1 x0 (op x0 x1)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0)) (e9 x0 (op x0 x1)).symm) : (d1 (d1 x0 (op x0 x1)) x0) = (d1 (op (op (op x0 (op x0 x1)) x0) x0) x0)).trans ((e23 x0 x1 x0) : (d1 (op (op (op x0 (op x0 x1)) x0) x0) x0) = x0))
  have e65 : ∀ (x0 x1 : M), (d1 x0 (op x0 x1)) = (i1 x0 x0) := fun x0 x1 => (((e10 (d1 x0 (op x0 x1)) x0).symm : (d1 x0 (op x0 x1)) = (i1 (d1 (d1 x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e56 x0 x1)) : (i1 (d1 (d1 x0 (op x0 x1)) x0) x0) = (i1 x0 x0)))
  have e77 : ∀ (x0 x1 : M), (i1 (d2 x0 x1) (d2 x0 x1)) = (d1 (d2 x0 x1) x0) := fun x0 x1 => (((e65 (d2 x0 x1) x1).symm : (i1 (d2 x0 x1) (d2 x0 x1)) = (d1 (d2 x0 x1) (op (d2 x0 x1) x1))).trans ((congrArg (fun (h : M) => (d1 (d2 x0 x1) h)) (e19 x0 x1)) : (d1 (d2 x0 x1) (op (d2 x0 x1) x1)) = (d1 (d2 x0 x1) x0)))
  have e89 : ∀ (x0 x1 : M), (d2 (d2 (d1 x0 x1) x0) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e32 x0 x1).symm) : (d2 (d2 (d1 x0 x1) x0) x0) = (d2 (op (op x0 x1) x0) x0)).trans ((e20 (op x0 x1) x0) : (d2 (op (op x0 x1) x0) x0) = (op x0 x1)))
  have e101 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d2 (d2 (i1 x0 x0) x0) x0) := fun x0 x1 => (((e89 x0 (op x0 x1)).symm : (op x0 (op x0 x1)) = (d2 (d2 (d1 x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 (d2 h x0) x0)) (e65 x0 x1)) : (d2 (d2 (d1 x0 (op x0 x1)) x0) x0) = (d2 (d2 (i1 x0 x0) x0) x0)))
  have e103 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d2 (i1 x2 x0) x0) := fun x0 x1 x2 => (((e20 (op (op x0 (op x0 x1)) x2) x0).symm : (op (op x0 (op x0 x1)) x2) = (d2 (op (op (op x0 (op x0 x1)) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e24 x0 x1 x2)) : (d2 (op (op (op x0 (op x0 x1)) x2) x0) x0) = (d2 (i1 x2 x0) x0)))
  have e139 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x2) x1)) (e50 x1 x0 x0).symm) : (op (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (op (op (op x1 (op x1 x0)) x2) x1)).trans ((e24 x1 x0 x2) : (op (op (op x1 (op x1 x0)) x2) x1) = (i1 x2 x1)))
  have e208 : ∀ (x0 x1 x2 : M), (op (d2 x0 (d1 (op x0 x1) x1)) x2) = (d2 (i1 x2 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e50 x1 x0 x0).symm) : (op (d2 x0 (d1 (op x0 x1) x1)) x2) = (op (op x1 (op x1 x0)) x2)).trans ((e103 x1 x0 x2) : (op (op x1 (op x1 x0)) x2) = (d2 (i1 x2 x1) x1)))
  have e542 : ∀ (x0 x1 x2 : M), (i1 (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (i1 x0 x1) := fun x0 x1 x2 => ((((((e139 x0 x1 (op (d2 x0 (d1 (op x0 x1) x1)) x2)).symm : (i1 (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (op (op (d2 x0 (d1 (op x0 x1) x1)) (op (d2 x0 (d1 (op x0 x1) x1)) x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e101 (d2 x0 (d1 (op x0 x1) x1)) x2)) : (op (op (d2 x0 (d1 (op x0 x1) x1)) (op (d2 x0 (d1 (op x0 x1) x1)) x2)) x1) = (op (d2 (d2 (i1 (d2 x0 (d1 (op x0 x1) x1)) (d2 x0 (d1 (op x0 x1) x1))) (d2 x0 (d1 (op x0 x1) x1))) (d2 x0 (d1 (op x0 x1) x1))) x1))).trans ((congrArg (fun (h : M) => (op (d2 (d2 h (d2 x0 (d1 (op x0 x1) x1))) (d2 x0 (d1 (op x0 x1) x1))) x1)) (e77 x0 (d1 (op x0 x1) x1))) : (op (d2 (d2 (i1 (d2 x0 (d1 (op x0 x1) x1)) (d2 x0 (d1 (op x0 x1) x1))) (d2 x0 (d1 (op x0 x1) x1))) (d2 x0 (d1 (op x0 x1) x1))) x1) = (op (d2 (d2 (d1 (d2 x0 (d1 (op x0 x1) x1)) x0) (d2 x0 (d1 (op x0 x1) x1))) (d2 x0 (d1 (op x0 x1) x1))) x1))).trans ((congrArg (fun (h : M) => (op h x1)) (e89 (d2 x0 (d1 (op x0 x1) x1)) x0)) : (op (d2 (d2 (d1 (d2 x0 (d1 (op x0 x1) x1)) x0) (d2 x0 (d1 (op x0 x1) x1))) (d2 x0 (d1 (op x0 x1) x1))) x1) = (op (op (d2 x0 (d1 (op x0 x1) x1)) x0) x1))).trans ((e139 x0 x1 x0) : (op (op (d2 x0 (d1 (op x0 x1) x1)) x0) x1) = (i1 x0 x1)))
  have e2031 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 (d2 (i1 x2 x1) x1) x1) := fun x0 x1 x2 => (((e542 x0 x1 x2).symm : (i1 x0 x1) = (i1 (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e208 x0 x1 x2)) : (i1 (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (i1 (d2 (i1 x2 x1) x1) x1)))
  have e2032 : ∀ (x0 x1 x2 : M), (i1 (d2 (i1 x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((e2031 (d1 x2 x1) x1 x0).symm : (i1 (d2 (i1 x0 x1) x1) x1) = (i1 (d1 x2 x1) x1)).trans ((e10 x2 x1) : (i1 (d1 x2 x1) x1) = x2))
  intro ua ub
  exact (e2032 ua ua ua).symm.trans (e2032 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op (op x0 x1) x0) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
