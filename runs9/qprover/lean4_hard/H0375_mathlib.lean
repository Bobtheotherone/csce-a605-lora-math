import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op (op x0 x0) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op (op x0 x0) x1) x0)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op (op c900 c900) c910) c900) = (op (op (op c901 c901) c910) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op (op x2 x2) x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op (op (op x2 x2) x0) x2)) x0) = x2)
    have s2_4 : (op (op (op c900 c900) c910) c900) = (op (op (op c901 c901) c910) c901) := (hyp : (op (op (op c900 c900) c910) c900) = (op (op (op c901 c901) c910) c901))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op (op c910 (op c910 c900)) (op (op (op c900 c900) c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op (op c910 (op c910 c900)) h) c910)) s2_4) : (op (op (op c910 (op c910 c900)) (op (op (op c900 c900) c910) c900)) c910) = (op (op (op c910 (op c910 c900)) (op (op (op c901 c901) c910) c901)) c910))).trans ((s2_3 c910 c900 c901) : (op (op (op c910 (op c910 c900)) (op (op (op c901 c901) c910) c901)) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) (i1 x2 x1)) x1) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op (op x0 x0) x1) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op (op x0 x0) x1) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x0) x1) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op (op x0 x0) x1) x0) x1) x0 (e2 x1 (op (op (op x0 x0) x1) x0))
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op (op x2 x2) x0) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op (op (op x2 x2) x0) x2)) x0) = x2)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op (op x0 x0) x1) x0) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op (op (op x0 x0) x1) x0) x1) = x0)
  have e11 : ∀ (x1 x2 : M), (op (op (op (i1 x2 x1) (i1 x2 x1)) x1) (i1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op (op (op h h) x1) h), (e8 h x1)⟩) (op (op (op (i1 x2 x1) (i1 x2 x1)) x1) (i1 x2 x1)) x2 (e8 (i1 x2 x1) x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x0) x1) x0) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) x0), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op (op (op x0 x0) x1) x0) = (d1 x0 x1))
  have e14 : ∀ (x0 x1 : M), (i1 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e12 x0 x1)) : (i1 (d1 x0 x1) x1) = (i1 (op (op (op x0 x0) x1) x0) x1)).trans ((e8 x0 x1) : (i1 (op (op (op x0 x0) x1) x0) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (i1 x0 x1) x1) = x0 := fun x0 x1 => (((e12 (i1 x0 x1) x1) : (d1 (i1 x0 x1) x1) = (op (op (op (i1 x0 x1) (i1 x0 x1)) x1) (i1 x0 x1))).trans ((e11 x1 x0) : (op (op (op (i1 x0 x1) (i1 x0 x1)) x1) (i1 x0 x1)) = x0))
  have e19 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e13 x2 x0).symm) : (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = (op (op (op x0 (op x0 x1)) (op (op (op x2 x2) x0) x2)) x0)).trans ((e6 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op (op (op x2 x2) x0) x2)) x0) = x2))
  have e20 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h x0)), (e19 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) x3 (e19 x0 x1 (op x3 x0))
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e22 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (d1 x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e21 x1 x0).symm : (op (op x0 (op x0 x1)) (d1 x1 x0)) = (d2 x1 x0))
  have e23 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e21 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (op x1 x0)) (d1 x0 x1)) x1)).trans ((e19 x1 x0 x0) : (op (op (op x1 (op x1 x0)) (d1 x0 x1)) x1) = x0))
  have e24 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e21 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1))).trans ((e20 x1 (op x0 x1) x0) : (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1)) = x0))
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e20 x0 x1 x2) : (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = x2)
  have e28 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) x2) x0) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e15 x2 x0).symm) : (op (op (op x0 (op x0 x1)) x2) x0) = (op (op (op x0 (op x0 x1)) (d1 (i1 x2 x0) x0)) x0)).trans ((e19 x0 x1 (i1 x2 x0)) : (op (op (op x0 (op x0 x1)) (d1 (i1 x2 x0) x0)) x0) = (i1 x2 x0)))
  have e44 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1)) = (op x1 (op x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1))) (e22 x1 x0).symm) : (d2 (d2 x0 x1) (d1 x0 x1)) = (d2 (op (op x1 (op x1 x0)) (d1 x0 x1)) (d1 x0 x1))).trans ((e24 (op x1 (op x1 x0)) (d1 x0 x1)) : (d2 (op (op x1 (op x1 x0)) (d1 x0 x1)) (d1 x0 x1)) = (op x1 (op x1 x0))))
  have e55 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 x2 (d1 (op x2 x0) x0)) := fun x0 x1 x2 => (((e24 (op x0 (op x0 x1)) (d1 (op x2 x0) x0)).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x2 x0) x0))) (e25 x0 x1 x2)) : (d2 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0)) = (d2 x2 (d1 (op x2 x0) x0))))
  have e84 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d2 (i1 x2 x0) x0) := fun x0 x1 x2 => (((e24 (op (op x0 (op x0 x1)) x2) x0).symm : (op (op x0 (op x0 x1)) x2) = (d2 (op (op (op x0 (op x0 x1)) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e28 x0 x1 x2)) : (d2 (op (op (op x0 (op x0 x1)) x2) x0) x0) = (d2 (i1 x2 x0) x0)))
  have e107 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e44 x1 x0).symm : (op x0 (op x0 x1)) = (d2 (d2 x1 x0) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (d2 (d2 x1 x0) (d1 h x0))) (e23 x1 x0).symm) : (d2 (d2 x1 x0) (d1 x1 x0)) = (d2 (d2 x1 x0) (d1 (op (d2 x1 x0) x0) x0)))).trans ((e55 x0 x2 (d2 x1 x0)).symm : (d2 (d2 x1 x0) (d1 (op (d2 x1 x0) x0) x0)) = (op x0 (op x0 x2))))
  have e113 : ∀ (x0 x1 x2 : M), (op (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (i1 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x2) x1)) (e55 x1 x0 x0).symm) : (op (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (op (op (op x1 (op x1 x0)) x2) x1)).trans ((e28 x1 x0 x2) : (op (op (op x1 (op x1 x0)) x2) x1) = (i1 x2 x1)))
  have e123 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (op (d2 x0 x1) x2)) = (op (d2 x0 x1) x0) := fun x0 x1 x2 => (((e107 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) (op (d2 x0 x1) x2)) = (op (d2 x0 x1) (op (d2 x0 x1) x1))).trans ((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e23 x0 x1)) : (op (d2 x0 x1) (op (d2 x0 x1) x1)) = (op (d2 x0 x1) x0)))
  have e152 : ∀ (x0 x1 x2 : M), (op (d2 x0 (d1 (op x0 x1) x1)) x2) = (d2 (i1 x2 x1) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e55 x1 x0 x0).symm) : (op (d2 x0 (d1 (op x0 x1) x1)) x2) = (op (op x1 (op x1 x0)) x2)).trans ((e84 x1 x0 x2) : (op (op x1 (op x1 x0)) x2) = (d2 (i1 x2 x1) x1)))
  have e421 : ∀ (x0 x1 x2 : M), (i1 (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (i1 x0 x1) := fun x0 x1 x2 => ((((e113 x0 x1 (op (d2 x0 (d1 (op x0 x1) x1)) x2)).symm : (i1 (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (op (op (d2 x0 (d1 (op x0 x1) x1)) (op (d2 x0 (d1 (op x0 x1) x1)) x2)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e123 x0 (d1 (op x0 x1) x1) x2)) : (op (op (d2 x0 (d1 (op x0 x1) x1)) (op (d2 x0 (d1 (op x0 x1) x1)) x2)) x1) = (op (op (d2 x0 (d1 (op x0 x1) x1)) x0) x1))).trans ((e113 x0 x1 x0) : (op (op (d2 x0 (d1 (op x0 x1) x1)) x0) x1) = (i1 x0 x1)))
  have e1241 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (i1 (d2 (i1 x2 x1) x1) x1) := fun x0 x1 x2 => (((e421 x0 x1 x2).symm : (i1 x0 x1) = (i1 (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1)).trans ((congrArg (fun (h : M) => (i1 h x1)) (e152 x0 x1 x2)) : (i1 (op (d2 x0 (d1 (op x0 x1) x1)) x2) x1) = (i1 (d2 (i1 x2 x1) x1) x1)))
  have e1242 : ∀ (x0 x1 x2 : M), (i1 (d2 (i1 x0 x1) x1) x1) = x2 := fun x0 x1 x2 => (((e1241 (d1 x2 x1) x1 x0).symm : (i1 (d2 (i1 x0 x1) x1) x1) = (i1 (d1 x2 x1) x1)).trans ((e14 x2 x1) : (i1 (d1 x2 x1) x1) = x2))
  intro ua ub
  exact (e1242 ua ua ua).symm.trans (e1242 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op (op x0 x0) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
