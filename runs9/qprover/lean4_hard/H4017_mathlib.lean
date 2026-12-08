import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x0) x0) (op (op (op (op x2 x1) x2) x1) x3)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x0) x0) (op (op (op (op x2 x1) x2) x1) x3)) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op (op c910 c900) c900) = (op (op c910 c901) c901) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x1) (op (op (op (op x2 x0) x2) x0) x3)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 x1) x1) (op (op (op (op x2 x0) x2) x0) x3)) x0) = x1)
    have s2_4 : (op (op c910 c900) c900) = (op (op c910 c901) c901) := (hyp : (op (op c910 c900) c900) = (op (op c910 c901) c901))
    have s2_5 : c900 = c901 := ((((s2_3 c910 c900 c900 c900).symm : c900 = (op (op (op (op c910 c900) c900) (op (op (op (op c900 c910) c900) c910) c900)) c910)).trans ((congrArg (fun (h : M) => (op (op h (op (op (op (op c900 c910) c900) c910) c900)) c910)) s2_4) : (op (op (op (op c910 c900) c900) (op (op (op (op c900 c910) c900) c910) c900)) c910) = (op (op (op (op c910 c901) c901) (op (op (op (op c900 c910) c900) c910) c900)) c910))).trans ((s2_3 c910 c901 c900 c900) : (op (op (op (op c910 c901) c901) (op (op (op (op c900 c910) c900) c910) c900)) c910) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (op x1 (i1 x2 x1)) (i1 x2 x1)) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op (op x1 x0) x0)) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op (op x1 x0) x0) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op (op x1 x0) x0) x1) x0 (e2 x1 (op (op x1 x0) x0))
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x1) (op (op (op (op x2 x0) x2) x0) x3)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 x1) x1) (op (op (op (op x2 x0) x2) x0) x3)) x0) = x1)
  have e7 : ∀ (x0 x1 : M), (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1 := fun x0 x1 => ((e2 x0 x1) : (op (op x0 (i1 x1 x0)) (i1 x1 x0)) = x1)
  have e8 : ∀ (x0 x1 : M), (i1 (op (op x0 x1) x1) x0) = x1 := fun x0 x1 => ((e3 x1 x0) : (i1 (op (op x0 x1) x1) x0) = x1)
  have e13 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op x4 x0)) (op x4 x0)) (op (op (op (op x2 x0) x2) x0) x3)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 h) h) (op (op (op (op x2 x0) x2) x0) x3)), (e6 x0 h x2 x3)⟩) (op (op (op x0 (op x4 x0)) (op x4 x0)) (op (op (op (op x2 x0) x2) x0) x3)) x4 (e6 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x0) x0) (op (op (op (op x0 x1) x0) x1) x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) (op (op (op (op x0 x1) x0) x1) x0)), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) (op (op (op (op x1 x0) x1) x0) x1)) = (d1 x1 x0) := fun x0 x1 => ((e14 x1 x0).symm : (op (op (op x0 x1) x1) (op (op (op (op x1 x0) x1) x0) x1)) = (d1 x1 x0))
  have e16 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e14 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 x0) x0) (op (op (op (op x0 x1) x0) x1) x0)) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op (op x1 x0) x0) (op (op (op (op x0 x1) x0) x1) x0)) x1) = x0))
  have e17 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e14 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op x0 x1)) (op x0 x1)) (op (op (op (op (op x0 x1) x1) (op x0 x1)) x1) (op x0 x1)))).trans ((e13 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op x1 (op x0 x1)) (op x0 x1)) (op (op (op (op (op x0 x1) x1) (op x0 x1)) x1) (op x0 x1))) = x0))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op (op x1 x2) x1) x2) x3)) x2) = (i1 x0 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op (op (op (op x1 x2) x1) x2) x3)) x2)) (e7 x2 x0).symm) : (op (op x0 (op (op (op (op x1 x2) x1) x2) x3)) x2) = (op (op (op (op x2 (i1 x0 x2)) (i1 x0 x2)) (op (op (op (op x1 x2) x1) x2) x3)) x2)).trans ((e6 x2 (i1 x0 x2) x1 x3) : (op (op (op (op x2 (i1 x0 x2)) (i1 x0 x2)) (op (op (op (op x1 x2) x1) x2) x3)) x2) = (i1 x0 x2)))
  have e27 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d1 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op h x1) (d1 x0 x1))) (e16 x0 x1).symm) : (i1 (op x0 x1) (d1 x0 x1)) = (i1 (op (op (d1 x0 x1) x1) x1) (d1 x0 x1))).trans ((e8 (d1 x0 x1) x1) : (i1 (op (op (d1 x0 x1) x1) x1) (d1 x0 x1)) = x1))
  have e34 : ∀ (x0 x1 : M), (i1 x0 (d1 (d1 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d1 (d1 x0 x1) x1))) (e16 x0 x1).symm) : (i1 x0 (d1 (d1 x0 x1) x1)) = (i1 (op (d1 x0 x1) x1) (d1 (d1 x0 x1) x1))).trans ((e27 (d1 x0 x1) x1) : (i1 (op (d1 x0 x1) x1) (d1 (d1 x0 x1) x1)) = x1))
  have e45 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x1) (d1 x0 (op x0 x0))) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x1) h) x0)) (e15 (op x0 x0) x0).symm) : (op (op (op (op x0 x1) x1) (d1 x0 (op x0 x0))) x0) = (op (op (op (op x0 x1) x1) (op (op (op (op x0 x0) x0) x0) (op (op (op (op x0 (op x0 x0)) x0) (op x0 x0)) x0))) x0)).trans ((e6 x0 x1 x0 (op (op (op (op x0 (op x0 x0)) x0) (op x0 x0)) x0)) : (op (op (op (op x0 x1) x1) (op (op (op (op x0 x0) x0) x0) (op (op (op (op x0 (op x0 x0)) x0) (op x0 x0)) x0))) x0) = x1))
  have e56 : ∀ (x0 x1 : M), (op (op x0 (d1 x1 (op x1 x1))) x1) = (i1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (d1 x1 (op x1 x1))) x1)) (e7 x1 x0).symm) : (op (op x0 (d1 x1 (op x1 x1))) x1) = (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (d1 x1 (op x1 x1))) x1)).trans ((e45 x1 (i1 x0 x1)) : (op (op (op (op x1 (i1 x0 x1)) (i1 x0 x1)) (d1 x1 (op x1 x1))) x1) = (i1 x0 x1)))
  have e79 : ∀ (x0 x1 : M), (op x0 (d1 x1 (op x1 x1))) = (d1 (i1 x0 x1) x1) := fun x0 x1 => (((e17 (op x0 (d1 x1 (op x1 x1))) x1).symm : (op x0 (d1 x1 (op x1 x1))) = (d1 (op (op x0 (d1 x1 (op x1 x1))) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e56 x0 x1)) : (d1 (op (op x0 (d1 x1 (op x1 x1))) x1) x1) = (d1 (i1 x0 x1) x1)))
  have e89 : ∀ (x0 x1 : M), (i1 (d1 (i1 (d1 (i1 x0 x1) x1) x1) x1) x0) = (d1 x1 (op x1 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (i1 (d1 (i1 h x1) x1) x0)) (e79 x0 x1).symm) : (i1 (d1 (i1 (d1 (i1 x0 x1) x1) x1) x1) x0) = (i1 (d1 (i1 (op x0 (d1 x1 (op x1 x1))) x1) x1) x0)).trans ((congrArg (fun (h : M) => (i1 h x0)) (e79 (op x0 (d1 x1 (op x1 x1))) x1).symm) : (i1 (d1 (i1 (op x0 (d1 x1 (op x1 x1))) x1) x1) x0) = (i1 (op (op x0 (d1 x1 (op x1 x1))) (d1 x1 (op x1 x1))) x0))).trans ((e8 x0 (d1 x1 (op x1 x1))) : (i1 (op (op x0 (d1 x1 (op x1 x1))) (d1 x1 (op x1 x1))) x0) = (d1 x1 (op x1 x1))))
  have e157 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op (op x1 x2) x1) x2) x3)) = (d1 (i1 x0 x2) x2) := fun x0 x1 x2 x3 => (((e17 (op x0 (op (op (op (op x1 x2) x1) x2) x3)) x2).symm : (op x0 (op (op (op (op x1 x2) x1) x2) x3)) = (d1 (op (op x0 (op (op (op (op x1 x2) x1) x2) x3)) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e22 x0 x1 x2 x3)) : (d1 (op (op x0 (op (op (op (op x1 x2) x1) x2) x3)) x2) x2) = (d1 (i1 x0 x2) x2)))
  have e261 : ∀ (x0 x1 x2 : M), (d1 x0 (op x0 x0)) = (op (op (op (op x1 x0) x1) x0) x2) := fun x0 x1 x2 => (((((e89 x0 x0).symm : (d1 x0 (op x0 x0)) = (i1 (d1 (i1 (d1 (i1 x0 x0) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (i1 (d1 (i1 h x0) x0) x0)) (e157 x0 x1 x0 x2).symm) : (i1 (d1 (i1 (d1 (i1 x0 x0) x0) x0) x0) x0) = (i1 (d1 (i1 (op x0 (op (op (op (op x1 x0) x1) x0) x2)) x0) x0) x0))).trans ((congrArg (fun (h : M) => (i1 h x0)) (e157 (op x0 (op (op (op (op x1 x0) x1) x0) x2)) x1 x0 x2).symm) : (i1 (d1 (i1 (op x0 (op (op (op (op x1 x0) x1) x0) x2)) x0) x0) x0) = (i1 (op (op x0 (op (op (op (op x1 x0) x1) x0) x2)) (op (op (op (op x1 x0) x1) x0) x2)) x0))).trans ((e8 x0 (op (op (op (op x1 x0) x1) x0) x2)) : (i1 (op (op x0 (op (op (op (op x1 x0) x1) x0) x2)) (op (op (op (op x1 x0) x1) x0) x2)) x0) = (op (op (op (op x1 x0) x1) x0) x2)))
  have e285 : ∀ (x0 x1 : M), (i1 (d1 x0 (op x0 x0)) (op (op x1 x0) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (op (op x1 x0) x1))) (e261 x0 x1 x0)) : (i1 (d1 x0 (op x0 x0)) (op (op x1 x0) x1)) = (i1 (op (op (op (op x1 x0) x1) x0) x0) (op (op x1 x0) x1))).trans ((e8 (op (op x1 x0) x1) x0) : (i1 (op (op (op (op x1 x0) x1) x0) x0) (op (op x1 x0) x1)) = x0))
  have e337 : ∀ (x0 x1 : M), (i1 (d1 x0 (op x0 x0)) (op x1 (d1 x1 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d1 x0 (op x0 x0)) (op h (d1 x1 x0)))) (e16 x1 x0).symm) : (i1 (d1 x0 (op x0 x0)) (op x1 (d1 x1 x0))) = (i1 (d1 x0 (op x0 x0)) (op (op (d1 x1 x0) x0) (d1 x1 x0)))).trans ((e285 x0 (d1 x1 x0)) : (i1 (d1 x0 (op x0 x0)) (op (op (d1 x1 x0) x0) (d1 x1 x0))) = x0))
  have e366 : ∀ (x0 x1 : M), (i1 (d1 x0 (op x0 x0)) (d1 x1 (op x1 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d1 x0 (op x0 x0)) h)) (e261 x1 x0 (d1 (op (op (op x0 x1) x0) x1) x0))) : (i1 (d1 x0 (op x0 x0)) (d1 x1 (op x1 x1))) = (i1 (d1 x0 (op x0 x0)) (op (op (op (op x0 x1) x0) x1) (d1 (op (op (op x0 x1) x0) x1) x0)))).trans ((e337 x0 (op (op (op x0 x1) x0) x1)) : (i1 (d1 x0 (op x0 x0)) (op (op (op (op x0 x1) x0) x1) (d1 (op (op (op x0 x1) x0) x1) x0))) = x0))
  obtain ⟨d2, e379⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 x0 (op x0 x0)) := ⟨fun x0 => (d1 x0 (op x0 x0)), fun x0 => rfl⟩
  have e380 : ∀ (x0 : M), (d1 x0 (op x0 x0)) = (d2 x0) := fun x0 => ((e379 x0).symm : (d1 x0 (op x0 x0)) = (d2 x0))
  have e381 : ∀ (x0 x1 : M), (i1 (d2 x0) (d1 x1 (op x1 x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d1 x1 (op x1 x1)))) (e379 x0)) : (i1 (d2 x0) (d1 x1 (op x1 x1))) = (i1 (d1 x0 (op x0 x0)) (d1 x1 (op x1 x1)))).trans ((e366 x0 x1) : (i1 (d1 x0 (op x0 x0)) (d1 x1 (op x1 x1))) = x0))
  have e406 : ∀ (x0 x1 : M), (i1 (d2 x0) (d2 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d2 x0) h)) (e380 x1).symm) : (i1 (d2 x0) (d2 x1)) = (i1 (d2 x0) (d1 x1 (op x1 x1)))).trans ((e381 x0 x1) : (i1 (d2 x0) (d1 x1 (op x1 x1))) = x0))
  have e407 : ∀ (x1 x2 : M), (d2 (i1 x2 (d2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (i1 h (d2 x1))) (fun (h : M) => ⟨(d2 h), (e406 h x1)⟩) (d2 (i1 x2 (d2 x1))) x2 (e406 (i1 x2 (d2 x1)) x1)
  have e408 : ∀ (x0 x1 : M), (d2 (i1 x0 (d2 x1))) = x0 := fun x0 x1 => ((e407 x1 x0) : (d2 (i1 x0 (d2 x1))) = x0)
  have e419 : ∀ (x0 x1 : M), (i1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (d2 x0) h)) (e408 x1 x0).symm) : (i1 (d2 x0) x1) = (i1 (d2 x0) (d2 (i1 x1 (d2 x0))))).trans ((e406 x0 (i1 x1 (d2 x0))) : (i1 (d2 x0) (d2 (i1 x1 (d2 x0)))) = x0))
  have e424 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e34 (d2 x1) x0).symm : x0 = (i1 (d2 x1) (d1 (d1 (d2 x1) x0) x0))).trans ((e419 x1 (d1 (d1 (d2 x1) x0) x0)) : (i1 (d2 x1) (d1 (d1 (d2 x1) x0) x0)) = x1))
  intro ua ub
  exact (e424 ua ua).symm.trans (e424 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x0) x0) (op (op (op (op x2 x1) x2) x1) x3)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
