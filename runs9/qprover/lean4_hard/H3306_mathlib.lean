import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op x1 x0)) x1) (op x1 x1)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x2) (op x0 x2)) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x2) (op x0 x2)) x0) (op x0 x0)) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x0) (op x1 x0)) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) (op x1 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) (op x0 x2)) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op x0 x1) x2) (op x0 x2)) = (d1 x2 x0 x1))
  have e17 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1 x2) x1) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op x1 x1))) (e9 x1 x2 x0).symm) : (op (op (d1 x0 x1 x2) x1) (op x1 x1)) = (op (op (op (op (op x1 x2) x0) (op x1 x0)) x1) (op x1 x1))).trans ((e4 x1 x2 x0) : (op (op (op (op (op x1 x2) x0) (op x1 x0)) x1) (op x1 x1)) = x0))
  have e18 : ∀ (x1 x2 x3 : M), (op (d1 (op x3 (op x1 x1)) x1 x2) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (d1 h x1 x2) x1), (e17 h x1 x2)⟩) (op (d1 (op x3 (op x1 x1)) x1 x2) x1) x3 (e17 (op x3 (op x1 x1)) x1 x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e19 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (d1 x0 x1 x0) x1) (op x1 x1))).trans ((e17 x0 x1 x0) : (op (op (d1 x0 x1 x0) x1) (op x1 x1)) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e19 (op x0 (op x1 x1)) x1) : (d2 (op x0 (op x1 x1)) x1) = (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1)).trans ((e18 x1 (op x0 (op x1 x1)) x0) : (op (d1 (op x0 (op x1 x1)) x1 (op x0 (op x1 x1))) x1) = x0))
  have e24 : ∀ (x1 x2 x3 : M), (d1 (op (op x3 x1) (op x1 x1)) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op h x1) (op x1 x1))) (fun (h : M) => ⟨(d1 h x1 x2), (e17 h x1 x2)⟩) (d1 (op (op x3 x1) (op x1 x1)) x1 x2) x3 (e17 (op (op x3 x1) (op x1 x1)) x1 x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) (op x1 x1)) x1 x2) = x0 := fun x0 x1 x2 => ((e24 x1 x2 x0) : (d1 (op (op x0 x1) (op x1 x1)) x1 x2) = x0)
  have e35 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d2 x0 x1) := fun x0 x1 x2 => (((e22 (op (d1 x0 x1 x2) x1) x1).symm : (op (d1 x0 x1 x2) x1) = (d2 (op (op (d1 x0 x1 x2) x1) (op x1 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e17 x0 x1 x2)) : (d2 (op (op (d1 x0 x1 x2) x1) (op x1 x1)) x1) = (d2 x0 x1)))
  have e47 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) x0 x2) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e9 x0 x1 x0).symm) : (d1 (d1 x0 x0 x1) x0 x2) = (d1 (op (op (op x0 x1) x0) (op x0 x0)) x0 x2)).trans ((e25 (op x0 x1) x0 x2) : (d1 (op (op (op x0 x1) x0) (op x0 x0)) x0 x2) = (op x0 x1)))
  have e49 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x0 x1 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (d1 x0 x1 x3) x1) (op x1 x1)) x1 x2)).trans ((e25 (d1 x0 x1 x3) x1 x2) : (d1 (op (op (d1 x0 x1 x3) x1) (op x1 x1)) x1 x2) = (d1 x0 x1 x3)))
  have e63 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e47 x0 x1 x0).symm : (op x0 x1) = (d1 (d1 x0 x0 x1) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e49 x0 x0 x2 x1).symm) : (d1 (d1 x0 x0 x1) x0 x0) = (d1 (d1 x0 x0 x2) x0 x0))).trans ((e47 x0 x2 x0) : (d1 (d1 x0 x0 x2) x0 x0) = (op x0 x2)))
  have e69 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e63 (d2 x0 x1) (op x1 x1) x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) (op x1 x1))).trans ((e21 x0 x1) : (op (d2 x0 x1) (op x1 x1)) = x0))
  have e71 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e63 x0 (op x2 x2) x1).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 (op x2 x2)) x2)).trans ((e22 x0 x2) : (d2 (op x0 (op x2 x2)) x2) = x0))
  have e73 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 x1) x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x3)) (e63 (op x0 x1) (op x1 x1) x2).symm) : (d1 (op (op x0 x1) x2) x1 x3) = (d1 (op (op x0 x1) (op x1 x1)) x1 x3)).trans ((e25 x0 x1 x3) : (d1 (op (op x0 x1) (op x1 x1)) x1 x3) = x0))
  have e76 : ∀ (x0 x1 x2 x3 : M), (op (d1 x0 x1 x2) x3) = (d2 x0 x1) := fun x0 x1 x2 x3 => (((e63 (d1 x0 x1 x2) x1 x3).symm : (op (d1 x0 x1 x2) x3) = (op (d1 x0 x1 x2) x1)).trans ((e35 x0 x1 x2) : (op (d1 x0 x1 x2) x1) = (d2 x0 x1)))
  have e99 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d2 (d2 x0 x1) x3) := fun x0 x1 x2 x3 => (((e71 (d1 x0 x1 x2) x1 x3).symm : (d1 x0 x1 x2) = (d2 (op (d1 x0 x1 x2) x1) x3)).trans ((congrArg (fun (h : M) => (d2 h x3)) (e35 x0 x1 x2)) : (d2 (op (d1 x0 x1 x2) x1) x3) = (d2 (d2 x0 x1) x3)))
  have e214 : ∀ (x0 x1 x2 x3 x4 : M), (d1 (op (op x0 x1) x2) x3 x4) = x0 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 (op h x2) x3 x4)) (e63 x0 x3 x1).symm) : (d1 (op (op x0 x1) x2) x3 x4) = (d1 (op (op x0 x3) x2) x3 x4)).trans ((e73 x0 x3 x2 x4) : (d1 (op (op x0 x3) x2) x3 x4) = x0))
  have e391 : ∀ (x1 x2 x3 x4 x5 : M), (op (op (d1 x5 x3 x4) x1) x2) = x5 := by
    intro x1 x2 x3 x4 x5
    exact hfin (fun (h : M) => (d1 h x3 x4)) (fun (h : M) => ⟨(op (op h x1) x2), (e214 h x1 x2 x3 x4)⟩) (op (op (d1 x5 x3 x4) x1) x2) x5 (e214 (d1 x5 x3 x4) x1 x2 x3 x4)
  obtain ⟨d3, e392⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e394 : ∀ (x0 x1 x2 : M), (d1 (d3 x0) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e392 x0)) : (d1 (d3 x0) x1 x2) = (d1 (op (op x0 x0) x0) x1 x2)).trans ((e214 x0 x0 x0 x1 x2) : (d1 (op (op x0 x0) x0) x1 x2) = x0))
  have e395 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2)) = x0 := fun x0 x1 x2 => (((e392 (d1 x0 x1 x2)) : (d3 (d1 x0 x1 x2)) = (op (op (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2))).trans ((e391 (d1 x0 x1 x2) (d1 x0 x1 x2) x1 x2 x0) : (op (op (d1 x0 x1 x2) (d1 x0 x1 x2)) (d1 x0 x1 x2)) = x0))
  have e402 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 (d3 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e394 x0 x2 x0).symm) : (op x0 x1) = (op (d1 (d3 x0) x2 x0) x1)).trans ((e76 (d3 x0) x2 x0 x1) : (op (d1 (d3 x0) x2 x0) x1) = (d2 (d3 x0) x2)))
  have e406 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d3 (op x0 x1)) := fun x0 x1 => (((e395 (d1 x0 x0 x1) x0 x0).symm : (d1 x0 x0 x1) = (d3 (d1 (d1 x0 x0 x1) x0 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e47 x0 x1 x0)) : (d3 (d1 (d1 x0 x0 x1) x0 x0)) = (d3 (op x0 x1))))
  have e407 : ∀ (x0 x1 x2 : M), (d3 (d2 (d2 x0 x1) x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h)) (e99 x0 x1 x0 x2).symm) : (d3 (d2 (d2 x0 x1) x2)) = (d3 (d1 x0 x1 x0))).trans ((e395 x0 x1 x0) : (d3 (d1 x0 x1 x0)) = x0))
  have e440 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d3 (op x1 x2)) := fun x0 x1 x2 => ((((e9 x1 x2 x0).symm : (d1 x0 x1 x2) = (op (op (op x1 x2) x0) (op x1 x0))).trans ((congrArg (fun (h : M) => (op h (op x1 x0))) (e402 (op x1 x2) x0 x0)) : (op (op (op x1 x2) x0) (op x1 x0)) = (op (d2 (d3 (op x1 x2)) x0) (op x1 x0)))).trans ((e69 (d3 (op x1 x2)) x0 (op x1 x0)) : (op (d2 (d3 (op x1 x2)) x0) (op x1 x0)) = (d3 (op x1 x2))))
  have e457 : ∀ (x1 x2 x3 : M), (d2 (d2 (d3 x3) x1) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d3 h)) (fun (h : M) => ⟨(d2 (d2 h x1) x2), (e407 h x1 x2)⟩) (d2 (d2 (d3 x3) x1) x2) x3 (e407 (d3 x3) x1 x2)
  obtain ⟨d4, e458⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d2 (d2 x0 x0) x0) := ⟨fun x0 => (d2 (d2 x0 x0) x0), fun x0 => rfl⟩
  have e460 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e458 x0)) : (d3 (d4 x0)) = (d3 (d2 (d2 x0 x0) x0))).trans ((e407 x0 x0 x0) : (d3 (d2 (d2 x0 x0) x0)) = x0))
  have e461 : ∀ (x0 : M), (d4 (d3 x0)) = x0 := fun x0 => (((e458 (d3 x0)) : (d4 (d3 x0)) = (d2 (d2 (d3 x0) (d3 x0)) (d3 x0))).trans ((e457 (d3 x0) (d3 x0) x0) : (d2 (d2 (d3 x0) (d3 x0)) (d3 x0)) = x0))
  have e466 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e460 x0).symm) : (d1 x0 x1 x2) = (d1 (d3 (d4 x0)) x1 x2)).trans ((e394 (d4 x0) x1 x2) : (d1 (d3 (d4 x0)) x1 x2) = (d4 x0)))
  have e600 : ∀ (x0 x1 : M), (d3 (op x0 x1)) = (d4 x0) := fun x0 x1 => (((e406 x0 x1).symm : (d3 (op x0 x1)) = (d1 x0 x0 x1)).trans ((e466 x0 x0 x1) : (d1 x0 x0 x1) = (d4 x0)))
  have e604 : ∀ (x0 x1 : M), (op x0 x1) = (d4 (d4 x0)) := fun x0 x1 => (((e461 (op x0 x1)).symm : (op x0 x1) = (d4 (d3 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d4 h)) (e600 x0 x1)) : (d4 (d3 (op x0 x1))) = (d4 (d4 x0))))
  have e621 : ∀ (x0 x1 : M), (d4 x0) = (d4 x1) := fun x0 x1 => (((((e466 x0 x1 x0).symm : (d4 x0) = (d1 x0 x1 x0)).trans ((e440 x0 x1 x0) : (d1 x0 x1 x0) = (d3 (op x1 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e604 x1 x0)) : (d3 (op x1 x0)) = (d3 (d4 (d4 x1))))).trans ((e460 (d4 x1)) : (d3 (d4 (d4 x1))) = (d4 x1)))
  have e622 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e460 x0).symm : x0 = (d3 (d4 x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e621 x1 x0).symm) : (d3 (d4 x0)) = (d3 (d4 x1)))).trans ((e460 x1) : (d3 (d4 x1)) = x1))
  intro ua ub
  exact (e622 ua ua).symm.trans (e622 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x0) (op x1 x0)) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
