import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x2 x2) x1)) (op (op x0 (op x3 x0)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x2 x2) x1)) (op (op x0 (op x3 x0)) x1)) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x0) (op (op x1 x1) x0)) (op (op x2 (op x3 x2)) x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x0) (op (op x1 x1) x0)) (op (op x2 (op x3 x2)) x0)) = x2)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c910).symm : c900 = (op (op (op c900 c900) (op (op c900 c900) c900)) (op (op c900 (op c910 c900)) c900))).trans ((congrArg (fun (h : M) => (op (op (op c900 c900) (op (op c900 c900) c900)) (op h c900))) s2_4) : (op (op (op c900 c900) (op (op c900 c900) c900)) (op (op c900 (op c910 c900)) c900)) = (op (op (op c900 c900) (op (op c900 c900) c900)) (op (op c901 (op c910 c901)) c900)))).trans ((s2_3 c900 c900 c901 c910) : (op (op (op c900 c900) (op (op c900 c900) c900)) (op (op c901 (op c910 c901)) c900)) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x0) (op (op x1 x1) x0)) (op (op x2 (op x3 x2)) x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x0) (op (op x1 x1) x0)) (op (op x2 (op x3 x2)) x0)) = x2)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e14 : ∀ (x0 x1 x2 x3 : M), (i1 x0 x1) = (op (op (op x2 x2) (op (op x3 x3) x2)) (op x0 x2)) := fun x0 x1 x2 x3 => (((e4 x2 x3 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (op (op x2 x2) (op (op x3 x3) x2)) (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) x2))).trans ((congrArg (fun (h : M) => (op (op (op x2 x2) (op (op x3 x3) x2)) (op h x2))) (e5 x0 x1)) : (op (op (op x2 x2) (op (op x3 x3) x2)) (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) x2)) = (op (op (op x2 x2) (op (op x3 x3) x2)) (op x0 x2))))
  have e24 : ∀ (x0 x1 x2 : M), (i1 (op x0 (op x1 x0)) x2) = x0 := fun x0 x1 x2 => (((e14 (op x0 (op x1 x0)) x2 x0 x0) : (i1 (op x0 (op x1 x0)) x2) = (op (op (op x0 x0) (op (op x0 x0) x0)) (op (op x0 (op x1 x0)) x0))).trans ((e4 x0 x0 x0 x1) : (op (op (op x0 x0) (op (op x0 x0) x0)) (op (op x0 (op x1 x0)) x0)) = x0))
  obtain ⟨d1, e32⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e34 : ∀ (x0 x1 : M), (i1 (d1 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h x1)) (e32 x0)) : (i1 (d1 x0) x1) = (i1 (op x0 (op x0 x0)) x1)).trans ((e24 x0 x0 x1) : (i1 (op x0 (op x0 x0)) x1) = x0))
  have e44 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e34 x0 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op x1 (i1 (d1 x0) x1)))).trans ((congrArg (fun (h : M) => (op h (op x1 (i1 (d1 x0) x1)))) (e34 x0 x1).symm) : (op x0 (op x1 (i1 (d1 x0) x1))) = (op (i1 (d1 x0) x1) (op x1 (i1 (d1 x0) x1))))).trans ((e5 (d1 x0) x1) : (op (i1 (d1 x0) x1) (op x1 (i1 (d1 x0) x1))) = (d1 x0)))
  have e46 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x1 x1) x0)) (op (d1 x2) x0)) = x2 := fun x0 x1 x2 => (((e14 (d1 x2) x0 x0 x1).symm : (op (op (op x0 x0) (op (op x1 x1) x0)) (op (d1 x2) x0)) = (i1 (d1 x2) x0)).trans ((e34 x2 x0) : (i1 (d1 x2) x0) = x2))
  have e626 : ∀ (x0 x1 x3 : M), (op (d1 (op (op (op x0 x0) (op (op x1 x1) x0)) x3)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) (op (op x1 x1) x0)) h)) (fun (h : M) => ⟨(op (d1 h) x0), (e46 x0 x1 h)⟩) (op (d1 (op (op (op x0 x0) (op (op x1 x1) x0)) x3)) x0) x3 (e46 x0 x1 (op (op (op x0 x0) (op (op x1 x1) x0)) x3))
  have e627 : ∀ (x0 x1 x2 : M), (op (d1 (op (op (op x0 x0) (op (op x1 x1) x0)) x2)) x0) = x2 := fun x0 x1 x2 => ((e626 x0 x1 x2) : (op (d1 (op (op (op x0 x0) (op (op x1 x1) x0)) x2)) x0) = x2)
  obtain ⟨d2, e678⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x1) (op (op x0 x0) x1)) x0) := ⟨fun x0 x1 => (op (op (op x1 x1) (op (op x0 x0) x1)) x0), fun x0 x1 => rfl⟩
  have e679 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op (op x1 x1) x0)) x1) = (d2 x1 x0) := fun x0 x1 => ((e678 x1 x0).symm : (op (op (op x0 x0) (op (op x1 x1) x0)) x1) = (d2 x1 x0))
  have e680 : ∀ (x0 x1 : M), (op (d1 (d2 x0 x1)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 h) x1)) (e678 x0 x1)) : (op (d1 (d2 x0 x1)) x1) = (op (d1 (op (op (op x1 x1) (op (op x0 x0) x1)) x0)) x1)).trans ((e627 x1 x0 x0) : (op (d1 (op (op (op x1 x1) (op (op x0 x0) x1)) x0)) x1) = x0))
  have e686 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e627 x0 x0 x1).symm) : (op x0 x1) = (op x0 (op (d1 (op (op (op x0 x0) (op (op x0 x0) x0)) x1)) x0))).trans ((e44 x0 (d1 (op (op (op x0 x0) (op (op x0 x0) x0)) x1))) : (op x0 (op (d1 (op (op (op x0 x0) (op (op x0 x0) x0)) x1)) x0)) = (d1 x0)))
  have e842 : ∀ (x0 x1 : M), (d1 (d1 (d2 x0 x1))) = x0 := fun x0 x1 => (((e686 (d1 (d2 x0 x1)) x1).symm : (d1 (d1 (d2 x0 x1))) = (op (d1 (d2 x0 x1)) x1)).trans ((e680 x0 x1) : (op (d1 (d2 x0 x1)) x1) = x0))
  have e872 : ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 (d1 x1))) := fun x0 x1 => (((((((e679 x1 x0).symm : (d2 x0 x1) = (op (op (op x1 x1) (op (op x0 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (op (op h (op (op x0 x0) x1)) x0)) (e686 x1 x1)) : (op (op (op x1 x1) (op (op x0 x0) x1)) x0) = (op (op (d1 x1) (op (op x0 x0) x1)) x0))).trans ((congrArg (fun (h : M) => (op (op (d1 x1) (op h x1)) x0)) (e686 x0 x0)) : (op (op (d1 x1) (op (op x0 x0) x1)) x0) = (op (op (d1 x1) (op (d1 x0) x1)) x0))).trans ((congrArg (fun (h : M) => (op (op (d1 x1) h) x0)) (e686 (d1 x0) x1)) : (op (op (d1 x1) (op (d1 x0) x1)) x0) = (op (op (d1 x1) (d1 (d1 x0))) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e686 (d1 x1) (d1 (d1 x0)))) : (op (op (d1 x1) (d1 (d1 x0))) x0) = (op (d1 (d1 x1)) x0))).trans ((e686 (d1 (d1 x1)) x0) : (op (d1 (d1 x1)) x0) = (d1 (d1 (d1 x1)))))
  have e877 : ∀ (x0 x1 : M), (d1 (d1 (d1 (d1 (d1 x0))))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 h))) (e872 x1 x0).symm) : (d1 (d1 (d1 (d1 (d1 x0))))) = (d1 (d1 (d2 x1 x0)))).trans ((e842 x1 x0) : (d1 (d1 (d2 x1 x0))) = x1))
  intro ua ub
  exact (e877 ua ua).symm.trans (e877 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x2 x2) x1)) (op (op x0 (op x3 x0)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
