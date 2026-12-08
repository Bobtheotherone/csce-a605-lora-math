import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op (op x0 x0) x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op (op x0 x0) x3)) x1) x1) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 x1)) (op (op x2 x2) x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x0 x1)) (op (op x2 x2) x3)) x0) x0) = x2)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_6 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op (op (op (op c900 (op c900 c900)) (op (op c900 c900) c900)) c900) c900)).trans ((congrArg (fun (h : M) => (op (op (op (op c900 (op c900 c900)) (op h c900)) c900) c900)) s2_4) : (op (op (op (op c900 (op c900 c900)) (op (op c900 c900) c900)) c900) c900) = (op (op (op (op c900 (op c900 c900)) (op (op c901 c901) c900)) c900) c900))).trans ((s2_3 c900 c900 c901 c900) : (op (op (op (op c900 (op c900 c900)) (op (op c901 c901) c900)) c900) c900) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e3 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => j2 (i1 (op x0 x0)) x0 (e2 (op x0 x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 x1)) (op (op x2 x2) x3)) x0) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 (op x0 x1)) (op (op x2 x2) x3)) x0) x0) = x2)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e8 : ∀ (x0 : M), (i1 (op x0 x0)) = x0 := fun x0 => ((e3 x0) : (i1 (op x0 x0)) = x0)
  have e15 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 (op x0 x1)) (op (op (op x4 x0) (op x4 x0)) x3)) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x0 x1)) (op (op h h) x3)) x0), (e6 x0 x1 h x3)⟩) (op (op (op x0 (op x0 x1)) (op (op (op x4 x0) (op x4 x0)) x3)) x0) x4 (e6 x0 x1 (op x4 x0) x3)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 x0)) (op (op x0 x0) x0)) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) (op (op x0 x0) x0)) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e16 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x1 x0)) (op (op x0 x0) x0)) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x1 x0)) (op (op x0 x0) x0)) x1) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e16 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op x1 (op x0 x1))) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1)).trans ((e15 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op x1 (op x1 (op x0 x1))) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1) = x0))
  have e21 : ∀ (x0 x1 x3 x4 : M), (op (op x0 (op x0 x1)) (op (op (op (op x4 x0) x0) (op (op x4 x0) x0)) x3)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (op (op h h) x3)), (e6 x0 x1 h x3)⟩) (op (op x0 (op x0 x1)) (op (op (op (op x4 x0) x0) (op (op x4 x0) x0)) x3)) x4 (e6 x0 x1 (op (op x4 x0) x0) x3)
  obtain ⟨d2, e22⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (op (op x0 x0) x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (op (op x0 x0) x0)), fun x0 x1 => rfl⟩
  have e24 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e22 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op x1 (op x1 x0)) (op (op x0 x0) x0)) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 (op x1 x0)) (op (op x0 x0) x0)) x1) x1) = x0))
  have e25 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e22 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op x1 (op x1 (op (op x0 x1) x1))) (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1)))).trans ((e21 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op (op x1 (op x1 (op (op x0 x1) x1))) (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))) = x0))
  have e46 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e19 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e24 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e50 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x0 x1)) (op (op x2 x2) x3)) = (d2 x2 x0) := fun x0 x1 x2 x3 => (((e25 (op (op x0 (op x0 x1)) (op (op x2 x2) x3)) x0).symm : (op (op x0 (op x0 x1)) (op (op x2 x2) x3)) = (d2 (op (op (op (op x0 (op x0 x1)) (op (op x2 x2) x3)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e6 x0 x1 x2 x3)) : (d2 (op (op (op (op x0 (op x0 x1)) (op (op x2 x2) x3)) x0) x0) x0) = (d2 x2 x0)))
  have e90 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x0 x1)) (op x2 x3)) = (d2 (i1 x2) x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) (op h x3))) (e7 x2).symm) : (op (op x0 (op x0 x1)) (op x2 x3)) = (op (op x0 (op x0 x1)) (op (op (i1 x2) (i1 x2)) x3))).trans ((e50 x0 x1 (i1 x2) x3) : (op (op x0 (op x0 x1)) (op (op (i1 x2) (i1 x2)) x3)) = (d2 (i1 x2) x0)))
  have e97 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (i1 (d2 (i1 x0) x0)) := fun x0 x1 => (((e8 (op x0 (op x0 x1))).symm : (op x0 (op x0 x1)) = (i1 (op (op x0 (op x0 x1)) (op x0 (op x0 x1))))).trans ((congrArg (fun (h : M) => (i1 h)) (e90 x0 x1 x0 (op x0 x1))) : (i1 (op (op x0 (op x0 x1)) (op x0 (op x0 x1)))) = (i1 (d2 (i1 x0) x0))))
  have e99 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d2 (i1 (i1 x2)) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e7 x2).symm) : (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x1)) (op (i1 x2) (i1 x2)))).trans ((e90 x0 x1 (i1 x2) (i1 x2)) : (op (op x0 (op x0 x1)) (op (i1 x2) (i1 x2))) = (d2 (i1 (i1 x2)) x0)))
  have e132 : ∀ (x0 x1 : M), (op (i1 (d2 (i1 x0) x0)) x1) = (d2 (i1 (i1 x1)) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e97 x0 x0).symm) : (op (i1 (d2 (i1 x0) x0)) x1) = (op (op x0 (op x0 x0)) x1)).trans ((e99 x0 x0 x1) : (op (op x0 (op x0 x0)) x1) = (d2 (i1 (i1 x1)) x0)))
  have e240 : ∀ (x0 x1 x2 : M), (d2 (i1 (i1 (op x0 x1))) x2) = (d2 (i1 x0) x2) := fun x0 x1 x2 => ((((e132 x2 (op x0 x1)).symm : (d2 (i1 (i1 (op x0 x1))) x2) = (op (i1 (d2 (i1 x2) x2)) (op x0 x1))).trans ((congrArg (fun (h : M) => (op h (op x0 x1))) (e97 x2 x0).symm) : (op (i1 (d2 (i1 x2) x2)) (op x0 x1)) = (op (op x2 (op x2 x0)) (op x0 x1)))).trans ((e90 x2 x0 x0 x1) : (op (op x2 (op x2 x0)) (op x0 x1)) = (d2 (i1 x0) x2)))
  have e243 : ∀ (x0 x1 x2 : M), (d1 (i1 (i1 (op x0 x1))) x2) = (d1 (i1 x0) x2) := fun x0 x1 x2 => ((((e46 (i1 (i1 (op x0 x1))) x2).symm : (d1 (i1 (i1 (op x0 x1))) x2) = (op (d2 (i1 (i1 (op x0 x1))) x2) x2)).trans ((congrArg (fun (h : M) => (op h x2)) (e240 x0 x1 x2)) : (op (d2 (i1 (i1 (op x0 x1))) x2) x2) = (op (d2 (i1 x0) x2) x2))).trans ((e46 (i1 x0) x2) : (op (d2 (i1 x0) x2) x2) = (d1 (i1 x0) x2)))
  have e272 : ∀ (x0 x1 : M), (i1 (i1 (op x0 x1))) = (i1 x0) := fun x0 x1 => ((((e18 (i1 (i1 (op x0 x1))) x0).symm : (i1 (i1 (op x0 x1))) = (op (d1 (i1 (i1 (op x0 x1))) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e243 x0 x1 x0)) : (op (d1 (i1 (i1 (op x0 x1))) x0) x0) = (op (d1 (i1 x0) x0) x0))).trans ((e18 (i1 x0) x0) : (op (d1 (i1 x0) x0) x0) = (i1 x0)))
  have e283 : ∀ (x0 x1 : M), (i1 (op x0 x1)) = x0 := fun x0 x1 => (((((e7 (i1 (op x0 x1))).symm : (i1 (op x0 x1)) = (op (i1 (i1 (op x0 x1))) (i1 (i1 (op x0 x1))))).trans ((congrArg (fun (h : M) => (op h (i1 (i1 (op x0 x1))))) (e272 x0 x1)) : (op (i1 (i1 (op x0 x1))) (i1 (i1 (op x0 x1)))) = (op (i1 x0) (i1 (i1 (op x0 x1)))))).trans ((congrArg (fun (h : M) => (op (i1 x0) h)) (e272 x0 x1)) : (op (i1 x0) (i1 (i1 (op x0 x1)))) = (op (i1 x0) (i1 x0)))).trans ((e7 x0) : (op (i1 x0) (i1 x0)) = x0))
  have e307 : ∀ (x0 x1 : M), (d1 x0 x1) = (i1 x0) := fun x0 x1 => (((e283 (d1 x0 x1) x1).symm : (d1 x0 x1) = (i1 (op (d1 x0 x1) x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e18 x0 x1)) : (i1 (op (d1 x0 x1) x1)) = (i1 x0)))
  have e309 : ∀ (x0 x1 : M), (i1 (d1 x0 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h)) (e46 x0 x1).symm) : (i1 (d1 x0 x1)) = (i1 (op (d2 x0 x1) x1))).trans ((e283 (d2 x0 x1) x1) : (i1 (op (d2 x0 x1) x1)) = (d2 x0 x1)))
  have e311 : ∀ (x0 : M), (i1 (i1 (d2 (i1 x0) x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e97 x0 x0).symm) : (i1 (i1 (d2 (i1 x0) x0))) = (i1 (op x0 (op x0 x0)))).trans ((e283 x0 (op x0 x0)) : (i1 (op x0 (op x0 x0))) = x0))
  have e314 : ∀ (x0 x1 : M), (i1 (d2 (i1 x0) x0)) = (i1 (d2 (i1 (i1 x1)) x0)) := fun x0 x1 => (((e283 (i1 (d2 (i1 x0) x0)) x1).symm : (i1 (d2 (i1 x0) x0)) = (i1 (op (i1 (d2 (i1 x0) x0)) x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e132 x0 x1)) : (i1 (op (i1 (d2 (i1 x0) x0)) x1)) = (i1 (d2 (i1 (i1 x1)) x0))))
  have e335 : ∀ (x0 x1 : M), (d2 x0 x1) = (i1 (i1 x0)) := fun x0 x1 => (((e309 x0 x1).symm : (d2 x0 x1) = (i1 (d1 x0 x1))).trans ((congrArg (fun (h : M) => (i1 h)) (e307 x0 x1)) : (i1 (d1 x0 x1)) = (i1 (i1 x0))))
  have e346 : ∀ (x1 : M), (i1 (d2 (i1 (i1 x1)) (i1 x1))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (i1 h)) (fun (h : M) => ⟨(i1 (d2 (i1 h) h)), (e311 h)⟩) (i1 (d2 (i1 (i1 x1)) (i1 x1))) x1 (e311 (i1 x1))
  obtain ⟨d3, e347⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (i1 (d2 (i1 x0) x0)) := ⟨fun x0 => (i1 (d2 (i1 x0) x0)), fun x0 => rfl⟩
  have e348 : ∀ (x0 : M), (i1 (d2 (i1 x0) x0)) = (d3 x0) := fun x0 => ((e347 x0).symm : (i1 (d2 (i1 x0) x0)) = (d3 x0))
  have e349 : ∀ (x0 : M), (i1 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (i1 h)) (e347 x0)) : (i1 (d3 x0)) = (i1 (i1 (d2 (i1 x0) x0)))).trans ((e311 x0) : (i1 (i1 (d2 (i1 x0) x0))) = x0))
  have e350 : ∀ (x0 : M), (d3 (i1 x0)) = x0 := fun x0 => (((e347 (i1 x0)) : (d3 (i1 x0)) = (i1 (d2 (i1 (i1 x0)) (i1 x0)))).trans ((e346 x0) : (i1 (d2 (i1 (i1 x0)) (i1 x0))) = x0))
  have e366 : ∀ (x0 : M), (i1 (i1 (i1 x0))) = (d3 (d3 x0)) := fun x0 => ((((congrArg (fun (h : M) => (i1 h)) (e335 x0 (d3 x0)).symm) : (i1 (i1 (i1 x0))) = (i1 (d2 x0 (d3 x0)))).trans ((congrArg (fun (h : M) => (i1 (d2 h (d3 x0)))) (e349 x0).symm) : (i1 (d2 x0 (d3 x0))) = (i1 (d2 (i1 (d3 x0)) (d3 x0))))).trans ((e348 (d3 x0)) : (i1 (d2 (i1 (d3 x0)) (d3 x0))) = (d3 (d3 x0))))
  have e389 : ∀ (x0 x1 : M), (d2 (i1 x0) x1) = (d3 (d3 x0)) := fun x0 x1 => (((e335 (i1 x0) x1) : (d2 (i1 x0) x1) = (i1 (i1 (i1 x0)))).trans ((e366 x0) : (i1 (i1 (i1 x0))) = (d3 (d3 x0))))
  have e411 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => (((((((e349 (d3 x0)).symm : (d3 x0) = (i1 (d3 (d3 x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e389 x0 x0).symm) : (i1 (d3 (d3 x0))) = (i1 (d2 (i1 x0) x0)))).trans ((e314 x0 x1) : (i1 (d2 (i1 x0) x0)) = (i1 (d2 (i1 (i1 x1)) x0)))).trans ((congrArg (fun (h : M) => (i1 h)) (e389 (i1 x1) x0)) : (i1 (d2 (i1 (i1 x1)) x0)) = (i1 (d3 (d3 (i1 x1)))))).trans ((congrArg (fun (h : M) => (i1 (d3 h))) (e350 x1)) : (i1 (d3 (d3 (i1 x1)))) = (i1 (d3 x1)))).trans ((e349 x1) : (i1 (d3 x1)) = x1))
  intro ua ub
  exact (e411 ua ua).symm.trans (e411 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 x2)) (op (op x0 x0) x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
