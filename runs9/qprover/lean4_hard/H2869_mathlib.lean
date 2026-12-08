import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) (op (op x0 x0) x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) (op (op x0 x0) x3)) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x0)) (op (op x2 x2) x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) (op x0 x0)) (op (op x2 x2) x3)) x0) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_7 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op (op (op c900 c900) (op c900 c900)) (op (op c900 c900) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op (op c900 c900) (op c900 c900)) (op h c900)) c900) c900)) s2_4) : (op (op (op (op (op c900 c900) (op c900 c900)) (op (op c900 c900) c900)) c900) c900) = (op (op (op (op (op c900 c900) (op c900 c900)) (op (op c901 c901) c900)) c900) c900))).trans ((s2_3 c900 c900 c901 c900) : (op (op (op (op (op c900 c900) (op c900 c900)) (op (op c901 c901) c900)) c900) c900) = c901))
    exact (s2_7 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) (op x0 x0)) (op (op x2 x2) x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 x1) (op x0 x0)) (op (op x2 x2) x3)) x0) x0) = x2)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e15 : ∀ (x0 x1 x3 x4 : M), (op (op (op (op x0 x1) (op x0 x0)) (op (op (op x4 x0) (op x4 x0)) x3)) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) (op x0 x0)) (op (op h h) x3)) x0), (e6 x0 x1 h x3)⟩) (op (op (op (op x0 x1) (op x0 x0)) (op (op (op x4 x0) (op x4 x0)) x3)) x0) x4 (e6 x0 x1 (op x4 x0) x3)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) (op x1 x1)) (op (op x0 x0) x0)) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x1 x1)) (op (op x0 x0) x0)) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e16 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) (op x1 x1)) (op (op x0 x0) x0)) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op (op x1 x0) (op x1 x1)) (op (op x0 x0) x0)) x1) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e16 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) (op x1 x1)) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1)).trans ((e15 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) (op x1 x1)) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1) = x0))
  have e20 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) (op x0 x0)) (op (op (op x2 x0) (op x2 x0)) x3)) x0) = x2 := fun x0 x1 x2 x3 => ((e15 x0 x1 x3 x2) : (op (op (op (op x0 x1) (op x0 x0)) (op (op (op x2 x0) (op x2 x0)) x3)) x0) = x2)
  have e21 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 x1) (op x0 x0)) (op (op (op (op x4 x0) x0) (op (op x4 x0) x0)) x3)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op x0 x1) (op x0 x0)) (op (op h h) x3)), (e6 x0 x1 h x3)⟩) (op (op (op x0 x1) (op x0 x0)) (op (op (op (op x4 x0) x0) (op (op x4 x0) x0)) x3)) x4 (e6 x0 x1 (op (op x4 x0) x0) x3)
  obtain ⟨d2, e22⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) (op x1 x1)) (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) (op x1 x1)) (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x0 x0)) (op (op x1 x1) x1)) = (d2 x1 x0) := fun x0 x1 => ((e22 x1 x0).symm : (op (op (op x0 x1) (op x0 x0)) (op (op x1 x1) x1)) = (d2 x1 x0))
  have e25 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e22 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op x1 (op (op x0 x1) x1)) (op x1 x1)) (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1)))).trans ((e21 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op (op x1 (op (op x0 x1) x1)) (op x1 x1)) (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))) = x0))
  have e53 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e18 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e25 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e60 : ∀ (x0 : M), (d1 (i1 x0) (i1 x0)) = (d2 x0 (i1 x0)) := fun x0 => (((e53 (i1 x0) (i1 x0)).symm : (d1 (i1 x0) (i1 x0)) = (d2 (op (i1 x0) (i1 x0)) (i1 x0))).trans ((congrArg (fun (h : M) => (d2 h (i1 x0))) (e7 x0)) : (d2 (op (i1 x0) (i1 x0)) (i1 x0)) = (d2 x0 (i1 x0))))
  have e91 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) (op x0 x0)) (d2 x0 x0)) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) (op x0 x0)) h) x0)) (e23 x0 x0).symm) : (op (op (op (op x0 x1) (op x0 x0)) (d2 x0 x0)) x0) = (op (op (op (op x0 x1) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) x0))) x0)).trans ((e20 x0 x1 x0 (op (op x0 x0) x0)) : (op (op (op (op x0 x1) (op x0 x0)) (op (op (op x0 x0) (op x0 x0)) (op (op x0 x0) x0))) x0) = x0))
  have e98 : ∀ (x0 : M), (op (op (op x0 x0) (d2 (i1 x0) (i1 x0))) (i1 x0)) = (i1 x0) := fun x0 => ((((congrArg (fun (h : M) => (op (op (op x0 h) (d2 (i1 x0) (i1 x0))) (i1 x0))) (e7 x0).symm) : (op (op (op x0 x0) (d2 (i1 x0) (i1 x0))) (i1 x0)) = (op (op (op x0 (op (i1 x0) (i1 x0))) (d2 (i1 x0) (i1 x0))) (i1 x0))).trans ((congrArg (fun (h : M) => (op (op (op h (op (i1 x0) (i1 x0))) (d2 (i1 x0) (i1 x0))) (i1 x0))) (e7 x0).symm) : (op (op (op x0 (op (i1 x0) (i1 x0))) (d2 (i1 x0) (i1 x0))) (i1 x0)) = (op (op (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) (d2 (i1 x0) (i1 x0))) (i1 x0)))).trans ((e91 (i1 x0) (i1 x0)) : (op (op (op (op (i1 x0) (i1 x0)) (op (i1 x0) (i1 x0))) (d2 (i1 x0) (i1 x0))) (i1 x0)) = (i1 x0)))
  have e101 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x0 x0)) (d2 x0 x0)) = (d1 x0 x0) := fun x0 x1 => (((e19 (op (op (op x0 x1) (op x0 x0)) (d2 x0 x0)) x0).symm : (op (op (op x0 x1) (op x0 x0)) (d2 x0 x0)) = (d1 (op (op (op (op x0 x1) (op x0 x0)) (d2 x0 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e91 x0 x1)) : (d1 (op (op (op (op x0 x1) (op x0 x0)) (d2 x0 x0)) x0) x0) = (d1 x0 x0)))
  have e108 : ∀ (x0 : M), (op (op x0 x0) (d2 (i1 x0) (i1 x0))) = (d2 x0 (i1 x0)) := fun x0 => ((((e19 (op (op x0 x0) (d2 (i1 x0) (i1 x0))) (i1 x0)).symm : (op (op x0 x0) (d2 (i1 x0) (i1 x0))) = (d1 (op (op (op x0 x0) (d2 (i1 x0) (i1 x0))) (i1 x0)) (i1 x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0))) (e98 x0)) : (d1 (op (op (op x0 x0) (d2 (i1 x0) (i1 x0))) (i1 x0)) (i1 x0)) = (d1 (i1 x0) (i1 x0)))).trans ((e60 x0) : (d1 (i1 x0) (i1 x0)) = (d2 x0 (i1 x0))))
  have e116 : ∀ (x0 : M), (d1 (d2 x0 (i1 x0)) (d2 (i1 x0) (i1 x0))) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d1 h (d2 (i1 x0) (i1 x0)))) (e108 x0).symm) : (d1 (d2 x0 (i1 x0)) (d2 (i1 x0) (i1 x0))) = (d1 (op (op x0 x0) (d2 (i1 x0) (i1 x0))) (d2 (i1 x0) (i1 x0)))).trans ((e19 (op x0 x0) (d2 (i1 x0) (i1 x0))) : (d1 (op (op x0 x0) (d2 (i1 x0) (i1 x0))) (d2 (i1 x0) (i1 x0))) = (op x0 x0)))
  have e128 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d1 (d1 x0 x0) (d2 x0 x0)) := fun x0 x1 => (((e19 (op (op x0 x1) (op x0 x0)) (d2 x0 x0)).symm : (op (op x0 x1) (op x0 x0)) = (d1 (op (op (op x0 x1) (op x0 x0)) (d2 x0 x0)) (d2 x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (d2 x0 x0))) (e101 x0 x1)) : (d1 (op (op (op x0 x1) (op x0 x0)) (d2 x0 x0)) (d2 x0 x0)) = (d1 (d1 x0 x0) (d2 x0 x0))))
  have e162 : ∀ (x0 x1 : M), (op (op (i1 x0) x1) x0) = (op x0 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op (i1 x0) x1) h)) (e7 x0).symm) : (op (op (i1 x0) x1) x0) = (op (op (i1 x0) x1) (op (i1 x0) (i1 x0)))).trans ((e128 (i1 x0) x1) : (op (op (i1 x0) x1) (op (i1 x0) (i1 x0))) = (d1 (d1 (i1 x0) (i1 x0)) (d2 (i1 x0) (i1 x0))))).trans ((congrArg (fun (h : M) => (d1 h (d2 (i1 x0) (i1 x0)))) (e60 x0)) : (d1 (d1 (i1 x0) (i1 x0)) (d2 (i1 x0) (i1 x0))) = (d1 (d2 x0 (i1 x0)) (d2 (i1 x0) (i1 x0))))).trans ((e116 x0) : (d1 (d2 x0 (i1 x0)) (d2 (i1 x0) (i1 x0))) = (op x0 x0)))
  have e180 : ∀ (x0 x1 : M), (op (i1 x0) x1) = x0 := fun x0 x1 => ((((e19 (op (i1 x0) x1) x0).symm : (op (i1 x0) x1) = (d1 (op (op (i1 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e162 x0 x1)) : (d1 (op (op (i1 x0) x1) x0) x0) = (d1 (op x0 x0) x0))).trans ((e19 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e190 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => (((e180 (op x0 x0) x1).symm : (op x0 x0) = (op (i1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e8 x0)) : (op (i1 (op x0 x0)) x1) = (op x0 x1)))
  have e216 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) (op x0 x0)) (op (op x0 x1) (op x0 x0))) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x0) x0)) (e190 (op (op x0 x1) (op x0 x0)) (op (op x2 x2) x0))) : (op (op (op (op (op x0 x1) (op x0 x0)) (op (op x0 x1) (op x0 x0))) x0) x0) = (op (op (op (op (op x0 x1) (op x0 x0)) (op (op x2 x2) x0)) x0) x0)).trans ((e6 x0 x1 x2 x0) : (op (op (op (op (op x0 x1) (op x0 x0)) (op (op x2 x2) x0)) x0) x0) = x2))
  intro ua ub
  exact (e216 ua ua ua).symm.trans (e216 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x2) (op x1 x1)) (op (op x0 x0) x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
