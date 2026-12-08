import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x1 x1) (op (op x0 (op x2 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x1 x1) (op (op x0 (op x2 x0)) (op x1 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op x1 (op x2 x1)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x0 x0) (op (op x1 (op x2 x1)) (op x0 x0)))) = x1)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c910).symm : c900 = (op (op c900 c900) (op (op c900 c900) (op (op c900 (op c910 c900)) (op c900 c900))))).trans ((congrArg (fun (h : M) => (op (op c900 c900) (op (op c900 c900) (op h (op c900 c900))))) s2_4) : (op (op c900 c900) (op (op c900 c900) (op (op c900 (op c910 c900)) (op c900 c900)))) = (op (op c900 c900) (op (op c900 c900) (op (op c901 (op c910 c901)) (op c900 c900)))))).trans ((s2_3 c900 c901 c910) : (op (op c900 c900) (op (op c900 c900) (op (op c901 (op c910 c901)) (op c900 c900)))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (op x0 x0) (op (op x1 (op x2 x1)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op (op x0 x0) (op (op x1 (op x2 x1)) (op x0 x0)))) = x1)
  have e5 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e6 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  have e9 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (op (op (op x0 x0) x3) (op x2 (op (op x0 x0) x3))) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (op x0 x0) (op (op h (op x2 h)) (op x0 x0))), (e4 x0 h x2)⟩) (op (op x0 x0) (op (op (op (op x0 x0) x3) (op x2 (op (op x0 x0) x3))) (op x0 x0))) x3 (e4 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op (op x0 (op x0 x0)) (op x1 x1))) := ⟨fun x0 x1 => (op (op x1 x1) (op (op x0 (op x0 x0)) (op x1 x1))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op x1 (op x1 x1)) (op x0 x0))) = (d1 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op (op x0 x0) (op (op x1 (op x1 x1)) (op x0 x0))) = (d1 x1 x0))
  have e12 : ∀ (x0 x1 : M), (op (op x0 x0) (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x1 x0)) : (op (op x0 x0) (d1 x1 x0)) = (op (op x0 x0) (op (op x0 x0) (op (op x1 (op x1 x1)) (op x0 x0))))).trans ((e4 x0 x1 x1) : (op (op x0 x0) (op (op x0 x0) (op (op x1 (op x1 x1)) (op x0 x0)))) = x1))
  have e13 : ∀ (x0 x1 : M), (d1 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x0) x1) x0) : (d1 (op (op x0 x0) x1) x0) = (op (op x0 x0) (op (op (op (op x0 x0) x1) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) (op x0 x0)))).trans ((e9 x0 (op (op x0 x0) x1) x1) : (op (op x0 x0) (op (op (op (op x0 x0) x1) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) (op x0 x0))) = x1))
  have e20 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (op (op x2 x2) (op (op x2 x2) (op x0 (op x2 x2)))) := fun x0 x1 x2 => (((e4 x2 (i1 x0 x1) x1).symm : (i1 x0 x1) = (op (op x2 x2) (op (op x2 x2) (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op x2 x2))))).trans ((congrArg (fun (h : M) => (op (op x2 x2) (op (op x2 x2) (op h (op x2 x2))))) (e5 x0 x1)) : (op (op x2 x2) (op (op x2 x2) (op (op (i1 x0 x1) (op x1 (i1 x0 x1))) (op x2 x2)))) = (op (op x2 x2) (op (op x2 x2) (op x0 (op x2 x2))))))
  have e28 : ∀ (x0 x1 : M), (op x0 x0) = (i1 (d1 x1 x0) (op x1 (op x1 x1))) := fun x0 x1 => (((e6 (op x0 x0) (op x1 (op x1 x1))).symm : (op x0 x0) = (i1 (op (op x0 x0) (op (op x1 (op x1 x1)) (op x0 x0))) (op x1 (op x1 x1)))).trans ((congrArg (fun (h : M) => (i1 h (op x1 (op x1 x1)))) (e11 x0 x1)) : (i1 (op (op x0 x0) (op (op x1 (op x1 x1)) (op x0 x0))) (op x1 (op x1 x1))) = (i1 (d1 x1 x0) (op x1 (op x1 x1)))))
  have e32 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) (op x1 x1)) = (d1 (d1 x0 x1) x1) := fun x0 x1 => (((e13 x1 (op (op x0 (op x0 x0)) (op x1 x1))).symm : (op (op x0 (op x0 x0)) (op x1 x1)) = (d1 (op (op x1 x1) (op (op x0 (op x0 x0)) (op x1 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e11 x1 x0)) : (d1 (op (op x1 x1) (op (op x0 (op x0 x0)) (op x1 x1))) x1) = (d1 (d1 x0 x1) x1)))
  have e45 : ∀ (x0 x1 x2 : M), (d1 (op (i1 (d1 x0 x1) (op x0 (op x0 x0))) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x2) x1)) (e28 x1 x0).symm) : (d1 (op (i1 (d1 x0 x1) (op x0 (op x0 x0))) x2) x1) = (d1 (op (op x1 x1) x2) x1)).trans ((e13 x1 x2) : (d1 (op (op x1 x1) x2) x1) = x2))
  have e67 : ∀ (x0 x1 x3 : M), (op (i1 (d1 x0 x1) (op x0 (op x0 x0))) (d1 x3 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op (i1 (d1 x0 x1) (op x0 (op x0 x0))) h), (e45 x0 x1 h)⟩) (op (i1 (d1 x0 x1) (op x0 (op x0 x0))) (d1 x3 x1)) x3 (e45 x0 x1 (d1 x3 x1))
  obtain ⟨d2, e68⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (i1 (d1 x0 x1) (op x0 (op x0 x0))) x0) := ⟨fun x0 x1 => (op (i1 (d1 x0 x1) (op x0 (op x0 x0))) x0), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e68 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (i1 (d1 x0 x1) (op x0 (op x0 x0))) x0) x1)).trans ((e45 x0 x1 x0) : (d1 (op (i1 (d1 x0 x1) (op x0 (op x0 x0))) x0) x1) = x0))
  have e71 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e68 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (i1 (d1 (d1 x0 x1) x1) (op (d1 x0 x1) (op (d1 x0 x1) (d1 x0 x1)))) (d1 x0 x1))).trans ((e67 (d1 x0 x1) x1 x0) : (op (i1 (d1 (d1 x0 x1) x1) (op (d1 x0 x1) (op (d1 x0 x1) (d1 x0 x1)))) (d1 x0 x1)) = x0))
  have e84 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e70 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d1 (d2 x1 x0) x0))).trans ((e12 x0 (d2 x1 x0)) : (op (op x0 x0) (d1 (d2 x1 x0) x0)) = (d2 x1 x0)))
  have e274 : ∀ (x0 x1 x2 : M), (i1 x0 x1) = (d2 (d2 (op x0 (op x2 x2)) x2) x2) := fun x0 x1 x2 => ((((e20 x0 x1 x2) : (i1 x0 x1) = (op (op x2 x2) (op (op x2 x2) (op x0 (op x2 x2))))).trans ((congrArg (fun (h : M) => (op (op x2 x2) h)) (e84 x2 (op x0 (op x2 x2)))) : (op (op x2 x2) (op (op x2 x2) (op x0 (op x2 x2)))) = (op (op x2 x2) (d2 (op x0 (op x2 x2)) x2)))).trans ((e84 x2 (d2 (op x0 (op x2 x2)) x2)) : (op (op x2 x2) (d2 (op x0 (op x2 x2)) x2)) = (d2 (d2 (op x0 (op x2 x2)) x2) x2)))
  have e285 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x0)) x1) = x0 := fun x0 x1 => (((((e274 (op x0 (op x0 x0)) x1 x0) : (i1 (op x0 (op x0 x0)) x1) = (d2 (d2 (op (op x0 (op x0 x0)) (op x0 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 (d2 h x0) x0)) (e32 x0 x0)) : (d2 (d2 (op (op x0 (op x0 x0)) (op x0 x0)) x0) x0) = (d2 (d2 (d1 (d1 x0 x0) x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e71 (d1 x0 x0) x0)) : (d2 (d2 (d1 (d1 x0 x0) x0) x0) x0) = (d2 (d1 x0 x0) x0))).trans ((e71 x0 x0) : (d2 (d1 x0 x0) x0) = x0))
  have e306 : ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) (i1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h x1)) (fun (h : M) => ⟨(op h (op h h)), (e285 h x1)⟩) (op (i1 x2 x1) (op (i1 x2 x1) (i1 x2 x1))) x2 (e285 (i1 x2 x1) x1)
  obtain ⟨d5, e307⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op x0 (op x0 x0)) := ⟨fun x0 => (op x0 (op x0 x0)), fun x0 => rfl⟩
  have e310 : ∀ (x0 x1 : M), (d5 (i1 x0 x1)) = x0 := fun x0 x1 => (((e307 (i1 x0 x1)) : (d5 (i1 x0 x1)) = (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1)))).trans ((e306 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) (i1 x0 x1))) = x0))
  have e330 : ∀ (x0 x1 : M), (d1 x0 x1) = (d5 (op x1 x1)) := fun x0 x1 => (((e310 (d1 x0 x1) (op x0 (op x0 x0))).symm : (d1 x0 x1) = (d5 (i1 (d1 x0 x1) (op x0 (op x0 x0))))).trans ((congrArg (fun (h : M) => (d5 h)) (e28 x1 x0).symm) : (d5 (i1 (d1 x0 x1) (op x0 (op x0 x0)))) = (d5 (op x1 x1))))
  have e383 : ∀ (x0 x1 : M), (d5 (op x0 x0)) = x1 := fun x0 x1 => (((e330 (d2 x1 x0) x0).symm : (d5 (op x0 x0)) = (d1 (d2 x1 x0) x0)).trans ((e70 x1 x0) : (d1 (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e383 ua ua).symm.trans (e383 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x1 x1) (op (op x0 (op x2 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
