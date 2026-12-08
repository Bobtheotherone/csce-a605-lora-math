import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op (op x1 x2) x1)) (op x0 (op x0 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op (op x1 x2) x1)) (op x0 (op x0 x1)))) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c900 c910)) = (op c901 (op c901 c910)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x0 x1) x0)) (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x0 (op (op x0 x1) x0)) (op x2 (op x2 x0)))) = x2)
    have s2_4 : (op c900 (op c900 c910)) = (op c901 (op c901 c910)) := (hyp : (op c900 (op c900 c910)) = (op c901 (op c901 c910)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op c910 (op (op c910 (op (op c910 c900) c910)) (op c900 (op c900 c910))))).trans ((congrArg (fun (h : M) => (op c910 (op (op c910 (op (op c910 c900) c910)) h))) s2_4) : (op c910 (op (op c910 (op (op c910 c900) c910)) (op c900 (op c900 c910)))) = (op c910 (op (op c910 (op (op c910 c900) c910)) (op c901 (op c901 c910)))))).trans ((s2_3 c910 c900 c901) : (op c910 (op (op c910 (op (op c910 c900) c910)) (op c901 (op c901 c910)))) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op (i1 x2 x1) x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x0 x1))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x0 x1)) x1) x0 (e2 x1 (op x0 (op x0 x1)))
  have e8 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x0 x1) x0)) (op x2 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x0 (op (op x0 x1) x0)) (op x2 (op x2 x0)))) = x2)
  have e9 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op (i1 x0 x1) x1)) = x0)
  have e10 : ∀ (x0 x1 : M), (i1 (op x0 (op x0 x1)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x0 x1)) x1) = x0)
  have e17 : ∀ (x0 x1 x3 : M), (op (op x0 (op (op x0 x1) x0)) (op (op x0 x3) (op (op x0 x3) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 (op (op x0 x1) x0)) (op h (op h x0))), (e8 x0 x1 h)⟩) (op (op x0 (op (op x0 x1) x0)) (op (op x0 x3) (op (op x0 x3) x0))) x3 (e8 x0 x1 (op x0 x3))
  obtain ⟨d1, e18⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x1 x0) x1)) (op x0 (op x0 x1))) := ⟨fun x0 x1 => (op (op x1 (op (op x1 x0) x1)) (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x0 (op (op x0 x1) x0)) (op x1 (op x1 x0))))).trans ((e8 x0 x1 x1) : (op x0 (op (op x0 (op (op x0 x1) x0)) (op x1 (op x1 x0)))) = x1))
  have e21 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op x0 x1) (op (op x0 x1) x0)))).trans ((e17 x0 (op x0 x1) x1) : (op (op x0 (op (op x0 (op x0 x1)) x0)) (op (op x0 x1) (op (op x0 x1) x0))) = x1))
  have e27 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op (op x0 x1) x0)) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op (op x0 x1) x0)) h))) (e9 x2 x0).symm) : (op x0 (op (op x0 (op (op x0 x1) x0)) x2)) = (op x0 (op (op x0 (op (op x0 x1) x0)) (op (i1 x2 x0) (op (i1 x2 x0) x0))))).trans ((e8 x0 x1 (i1 x2 x0)) : (op x0 (op (op x0 (op (op x0 x1) x0)) (op (i1 x2 x0) (op (i1 x2 x0) x0)))) = (i1 x2 x0)))
  have e31 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d1 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (d1 x1 x0))) (e20 x0 x1).symm) : (i1 (op x0 x1) (d1 x1 x0)) = (i1 (op x0 (op x0 (d1 x1 x0))) (d1 x1 x0))).trans ((e10 x0 (d1 x1 x0)) : (i1 (op x0 (op x0 (d1 x1 x0))) (d1 x1 x0)) = x0))
  have e34 : ∀ (x0 x1 : M), (op (i1 x0 x1) x1) = (d1 x0 (i1 x0 x1)) := fun x0 x1 => (((e21 (i1 x0 x1) (op (i1 x0 x1) x1)).symm : (op (i1 x0 x1) x1) = (d1 (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (i1 x0 x1))) (e9 x0 x1)) : (d1 (op (i1 x0 x1) (op (i1 x0 x1) x1)) (i1 x0 x1)) = (d1 x0 (i1 x0 x1))))
  have e37 : ∀ (x0 x1 : M), (i1 x0 (d1 (d1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d1 (d1 x0 x1) x1))) (e20 x1 x0).symm) : (i1 x0 (d1 (d1 x0 x1) x1)) = (i1 (op x1 (d1 x0 x1)) (d1 (d1 x0 x1) x1))).trans ((e31 x1 (d1 x0 x1)) : (i1 (op x1 (d1 x0 x1)) (d1 (d1 x0 x1) x1)) = x1))
  have e38 : ∀ (x0 x2 : M), (d1 (d1 x0 (i1 x0 x2)) (i1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (i1 x0 h)) (fun (h : M) => ⟨(d1 (d1 x0 h) h), (e37 x0 h)⟩) (d1 (d1 x0 (i1 x0 x2)) (i1 x0 x2)) x2 (e37 x0 (i1 x0 x2))
  have e39 : ∀ (x0 x1 : M), (d1 (d1 x0 (i1 x0 x1)) (i1 x0 x1)) = x1 := fun x0 x1 => ((e38 x0 x1) : (d1 (d1 x0 (i1 x0 x1)) (i1 x0 x1)) = x1)
  have e68 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 x0)) x2)) = (i1 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op h x0)) x2))) (e20 x0 x1).symm) : (op x0 (op (op x0 (op x1 x0)) x2)) = (op x0 (op (op x0 (op (op x0 (d1 x1 x0)) x0)) x2))).trans ((e27 x0 (d1 x1 x0) x2) : (op x0 (op (op x0 (op (op x0 (d1 x1 x0)) x0)) x2)) = (i1 x2 x0)))
  have e80 : ∀ (x0 x1 : M), (op x0 (op (i1 x0 x0) x1)) = (i1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x1))) (e27 x0 x0 x0).symm) : (op x0 (op (i1 x0 x0) x1)) = (op x0 (op (op x0 (op (op x0 (op (op x0 x0) x0)) x0)) x1))).trans ((e27 x0 (op (op x0 x0) x0) x1) : (op x0 (op (op x0 (op (op x0 (op (op x0 x0) x0)) x0)) x1)) = (i1 x1 x0)))
  have e86 : ∀ (x0 x1 : M), (op (i1 x0 x0) x1) = (d1 (i1 x1 x0) x0) := fun x0 x1 => (((e21 x0 (op (i1 x0 x0) x1)).symm : (op (i1 x0 x0) x1) = (d1 (op x0 (op (i1 x0 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e80 x0 x1)) : (d1 (op x0 (op (i1 x0 x0) x1)) x0) = (d1 (i1 x1 x0) x0)))
  have e110 : ∀ (x0 x1 : M), (d1 (d1 (i1 x0 x1) x1) (i1 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (i1 x1 x1))) (e86 x1 x0).symm) : (d1 (d1 (i1 x0 x1) x1) (i1 x1 x1)) = (d1 (op (i1 x1 x1) x0) (i1 x1 x1))).trans ((e21 (i1 x1 x1) x0) : (d1 (op (i1 x1 x1) x0) (i1 x1 x1)) = x0))
  have e114 : ∀ (x0 : M), (d1 (i1 x0 x0) x0) = (d1 x0 (i1 x0 x0)) := fun x0 => (((e86 x0 x0).symm : (d1 (i1 x0 x0) x0) = (op (i1 x0 x0) x0)).trans ((e34 x0 x0) : (op (i1 x0 x0) x0) = (d1 x0 (i1 x0 x0))))
  have e139 : ∀ (x0 x1 x2 : M), (i1 (d1 x0 (op x1 (op x2 x1))) x1) = (op x1 x0) := fun x0 x1 x2 => (((e68 x1 x2 (d1 x0 (op x1 (op x2 x1)))).symm : (i1 (d1 x0 (op x1 (op x2 x1))) x1) = (op x1 (op (op x1 (op x2 x1)) (d1 x0 (op x1 (op x2 x1)))))).trans ((congrArg (fun (h : M) => (op x1 h)) (e20 (op x1 (op x2 x1)) x0)) : (op x1 (op (op x1 (op x2 x1)) (d1 x0 (op x1 (op x2 x1))))) = (op x1 x0)))
  have e194 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 (op x2 x1))) = (d1 x0 (i1 x1 x1)) := fun x0 x1 x2 => ((((e110 (d1 x0 (op x1 (op x2 x1))) x1).symm : (d1 x0 (op x1 (op x2 x1))) = (d1 (d1 (i1 (d1 x0 (op x1 (op x2 x1))) x1) x1) (i1 x1 x1))).trans ((congrArg (fun (h : M) => (d1 (d1 h x1) (i1 x1 x1))) (e139 x0 x1 x2)) : (d1 (d1 (i1 (d1 x0 (op x1 (op x2 x1))) x1) x1) (i1 x1 x1)) = (d1 (d1 (op x1 x0) x1) (i1 x1 x1)))).trans ((congrArg (fun (h : M) => (d1 h (i1 x1 x1))) (e21 x1 x0)) : (d1 (d1 (op x1 x0) x1) (i1 x1 x1)) = (d1 x0 (i1 x1 x1))))
  have e225 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (i1 x0 x0) := fun x0 x1 => (((((e37 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (i1 x0 (d1 (d1 x0 (op x0 (op x1 x0))) (op x0 (op x1 x0))))).trans ((congrArg (fun (h : M) => (i1 x0 h)) (e194 (d1 x0 (op x0 (op x1 x0))) x0 x1)) : (i1 x0 (d1 (d1 x0 (op x0 (op x1 x0))) (op x0 (op x1 x0)))) = (i1 x0 (d1 (d1 x0 (op x0 (op x1 x0))) (i1 x0 x0))))).trans ((congrArg (fun (h : M) => (i1 x0 (d1 h (i1 x0 x0)))) (e194 x0 x0 x1)) : (i1 x0 (d1 (d1 x0 (op x0 (op x1 x0))) (i1 x0 x0))) = (i1 x0 (d1 (d1 x0 (i1 x0 x0)) (i1 x0 x0))))).trans ((e37 x0 (i1 x0 x0)) : (i1 x0 (d1 (d1 x0 (i1 x0 x0)) (i1 x0 x0))) = (i1 x0 x0)))
  have e238 : ∀ (x0 : M), (i1 (i1 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h x0)) (e225 x0 x0).symm) : (i1 (i1 x0 x0) x0) = (i1 (op x0 (op x0 x0)) x0)).trans ((e10 x0 x0) : (i1 (op x0 (op x0 x0)) x0) = x0))
  have e242 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x1 (i1 x1 x1)) := fun x0 x1 => ((((e21 x1 (op x0 x1)).symm : (op x0 x1) = (d1 (op x1 (op x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e225 x1 x0)) : (d1 (op x1 (op x0 x1)) x1) = (d1 (i1 x1 x1) x1))).trans ((e114 x1) : (d1 (i1 x1 x1) x1) = (d1 x1 (i1 x1 x1))))
  have e252 : ∀ (x0 : M), (d1 (d1 x0 (i1 x0 x0)) x0) = x0 := fun x0 => (((((congrArg (fun (h : M) => (d1 (d1 x0 (i1 x0 x0)) h)) (e238 x0).symm) : (d1 (d1 x0 (i1 x0 x0)) x0) = (d1 (d1 x0 (i1 x0 x0)) (i1 (i1 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h (i1 (i1 x0 x0) x0))) (e114 x0).symm) : (d1 (d1 x0 (i1 x0 x0)) (i1 (i1 x0 x0) x0)) = (d1 (d1 (i1 x0 x0) x0) (i1 (i1 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (d1 (d1 (i1 x0 x0) h) (i1 (i1 x0 x0) x0))) (e238 x0).symm) : (d1 (d1 (i1 x0 x0) x0) (i1 (i1 x0 x0) x0)) = (d1 (d1 (i1 x0 x0) (i1 (i1 x0 x0) x0)) (i1 (i1 x0 x0) x0)))).trans ((e39 (i1 x0 x0) x0) : (d1 (d1 (i1 x0 x0) (i1 (i1 x0 x0) x0)) (i1 (i1 x0 x0) x0)) = x0))
  have e275 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e242 x0 x1)) : (d1 (op x0 x1) x1) = (d1 (d1 x1 (i1 x1 x1)) x1)).trans ((e252 x1) : (d1 (d1 x1 (i1 x1 x1)) x1) = x1))
  have e278 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e275 x1 x0).symm) : (op x0 x0) = (op x0 (d1 (op x1 x0) x0))).trans ((e20 x0 (op x1 x0)) : (op x0 (d1 (op x1 x0) x0)) = (op x1 x0)))
  have e291 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e278 x0 x1)) : (d1 (op x0 x0) x1) = (d1 (op x1 x0) x1)).trans ((e21 x1 x0) : (d1 (op x1 x0) x1) = x0))
  have e300 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((e278 x0 (i1 (op x1 x1) x0)) : (op x0 x0) = (op (i1 (op x1 x1) x0) x0)).trans ((e34 (op x1 x1) x0) : (op (i1 (op x1 x1) x0) x0) = (d1 (op x1 x1) (i1 (op x1 x1) x0)))).trans ((e291 x1 (i1 (op x1 x1) x0)) : (d1 (op x1 x1) (i1 (op x1 x1) x0)) = x1))
  intro ua ub
  exact (e300 ua ua).symm.trans (e300 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 (op (op x1 x2) x1)) (op x0 (op x0 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
