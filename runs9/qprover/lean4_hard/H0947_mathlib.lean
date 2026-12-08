import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) x1) x1) x0) (op x1 (op x1 x3)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) x1) x1) x0) (op x1 (op x1 x3))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x0)) x0) x0) x2) (op x0 (op x0 x3))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op (op x0 (op x1 x0)) x0) x0) x2) (op x0 (op x0 x3))) = x2)
  have e3 : ∀ (x0 x1 x3 x4 : M), (op (op (op (op x0 (op x1 x0)) x0) x0) (op x4 (op x0 (op x0 x3)))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h (op x0 (op x0 x3)))) (fun (h : M) => ⟨(op (op (op (op x0 (op x1 x0)) x0) x0) h), (e2 x0 x1 h x3)⟩) (op (op (op (op x0 (op x1 x0)) x0) x0) (op x4 (op x0 (op x0 x3)))) x4 (e2 x0 x1 (op x4 (op x0 (op x0 x3))) x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 (op x0 x1)) x1) x1) x0) := ⟨fun x0 x1 => (op (op (op (op x1 (op x0 x1)) x1) x1) x0), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x1 (op x1 x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 x2)))) (e4 x0 x1)) : (op (d1 x0 x1) (op x1 (op x1 x2))) = (op (op (op (op (op x1 (op x0 x1)) x1) x1) x0) (op x1 (op x1 x2)))).trans ((e2 x1 x0 x0 x2) : (op (op (op (op (op x1 (op x0 x1)) x1) x1) x0) (op x1 (op x1 x2))) = x0))
  have e7 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op x1 x2))) x1) = x0 := fun x0 x1 x2 => (((e4 (op x0 (op x1 (op x1 x2))) x1) : (d1 (op x0 (op x1 (op x1 x2))) x1) = (op (op (op (op x1 (op (op x0 (op x1 (op x1 x2))) x1)) x1) x1) (op x0 (op x1 (op x1 x2))))).trans ((e3 x1 (op x0 (op x1 (op x1 x2))) x2 x0) : (op (op (op (op x1 (op (op x0 (op x1 (op x1 x2))) x1)) x1) x1) (op x0 (op x1 (op x1 x2)))) = x0))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x0)) x0) x0) (op x2 (op x0 (op x0 x3)))) = x2 := fun x0 x1 x2 x3 => ((e3 x0 x1 x3 x2) : (op (op (op (op x0 (op x1 x0)) x0) x0) (op x2 (op x0 (op x0 x3)))) = x2)
  have e14 : ∀ (x1 x2 x3 : M), (op (d1 x3 x1) (op x1 (op x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h (op x1 (op x1 x2))), (e7 h x1 x2)⟩) (op (d1 x3 x1) (op x1 (op x1 x2))) x3 (e7 (d1 x3 x1) x1 x2)
  obtain ⟨d2, e15⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e16 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d2 x0 x1) := fun x0 x1 => ((e15 x0 x1).symm : (op x0 (op x1 (op x1 x0))) = (d2 x0 x1))
  have e17 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e15 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (op x1 (op x1 x0))) x1)).trans ((e7 x0 x1 x0) : (d1 (op x0 (op x1 (op x1 x0))) x1) = x0))
  have e18 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e15 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (d1 x0 x1) (op x1 (op x1 (d1 x0 x1))))).trans ((e14 x1 (d1 x0 x1) x0) : (op (d1 x0 x1) (op x1 (op x1 (d1 x0 x1)))) = x0))
  have e21 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op x0 (op (d1 x1 x2) h)) (d1 x1 x2))) (e6 x1 x2 x0).symm) : (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2)) = (d1 (op x0 (op (d1 x1 x2) (op (d1 x1 x2) (op x2 (op x2 x0))))) (d1 x1 x2))).trans ((e7 x0 (d1 x1 x2) (op x2 (op x2 x0))) : (d1 (op x0 (op (d1 x1 x2) (op (d1 x1 x2) (op x2 (op x2 x0))))) (d1 x1 x2)) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x1 x2))) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 x2)))) (e17 x0 x1).symm) : (op x0 (op x1 (op x1 x2))) = (op (d1 (d2 x0 x1) x1) (op x1 (op x1 x2)))).trans ((e6 (d2 x0 x1) x1 x2) : (op (d1 (d2 x0 x1) x1) (op x1 (op x1 x2))) = (d2 x0 x1)))
  have e33 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d2 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e16 x1 x1).symm) : (op (d1 x0 x1) (d2 x1 x1)) = (op (d1 x0 x1) (op x1 (op x1 (op x1 x1))))).trans ((e6 x0 x1 (op x1 x1)) : (op (d1 x0 x1) (op x1 (op x1 (op x1 x1)))) = x0))
  have e50 : ∀ (x0 x1 : M), (op x0 (d2 x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1 x1))) (e17 x0 x1).symm) : (op x0 (d2 x1 x1)) = (op (d1 (d2 x0 x1) x1) (d2 x1 x1))).trans ((e33 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (d2 x1 x1)) = (d2 x0 x1)))
  obtain ⟨d3, e82⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op x0 (op (d1 x1 x2) x1)) := ⟨fun x0 x1 x2 => (op x0 (op (d1 x1 x2) x1)), fun x0 x1 x2 => rfl⟩
  have e83 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2) x1)) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e82 x0 x1 x2).symm : (op x0 (op (d1 x1 x2) x1)) = (d3 x0 x1 x2))
  have e84 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1 x2) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d1 x1 x2))) (e82 x0 x1 x2)) : (d1 (d3 x0 x1 x2) (d1 x1 x2)) = (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2))).trans ((e21 x0 x1 x2) : (d1 (op x0 (op (d1 x1 x2) x1)) (d1 x1 x2)) = x0))
  have e93 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (d3 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x1 x2))) (e84 x0 x1 x2).symm) : (d2 x0 (d1 x1 x2)) = (d2 (d1 (d3 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2))).trans ((e18 (d3 x0 x1 x2) (d1 x1 x2)) : (d2 (d1 (d3 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2)) = (d3 x0 x1 x2)))
  have e152 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x0)) x0) x0) (d2 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x1 x0)) x0) x0) h)) (e24 x2 x0 x0).symm) : (op (op (op (op x0 (op x1 x0)) x0) x0) (d2 x2 x0)) = (op (op (op (op x0 (op x1 x0)) x0) x0) (op x2 (op x0 (op x0 x0))))).trans ((e8 x0 x1 x2 x0) : (op (op (op (op x0 (op x1 x0)) x0) x0) (op x2 (op x0 (op x0 x0)))) = x2))
  have e156 : ∀ (x0 x1 : M), (d2 (op (op (op x0 (op x1 x0)) x0) x0) x0) = x0 := fun x0 x1 => (((e50 (op (op (op x0 (op x1 x0)) x0) x0) x0).symm : (d2 (op (op (op x0 (op x1 x0)) x0) x0) x0) = (op (op (op (op x0 (op x1 x0)) x0) x0) (d2 x0 x0))).trans ((e152 x0 x1 x0) : (op (op (op (op x0 (op x1 x0)) x0) x0) (d2 x0 x0)) = x0))
  have e165 : ∀ (x0 x1 x2 : M), (op (op (op (d3 x0 x0 x1) x0) x0) (d2 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x0) x0) (d2 x2 x0))) (e83 x0 x0 x1).symm) : (op (op (op (d3 x0 x0 x1) x0) x0) (d2 x2 x0)) = (op (op (op (op x0 (op (d1 x0 x1) x0)) x0) x0) (d2 x2 x0))).trans ((e152 x0 (d1 x0 x1) x2) : (op (op (op (op x0 (op (d1 x0 x1) x0)) x0) x0) (d2 x2 x0)) = x2))
  have e180 : ∀ (x0 x1 : M), (d2 (op (op (d3 x0 x0 x1) x0) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op (op h x0) x0) x0)) (e83 x0 x0 x1).symm) : (d2 (op (op (d3 x0 x0 x1) x0) x0) x0) = (d2 (op (op (op x0 (op (d1 x0 x1) x0)) x0) x0) x0)).trans ((e156 x0 (d1 x0 x1)) : (d2 (op (op (op x0 (op (d1 x0 x1) x0)) x0) x0) x0) = x0))
  have e188 : ∀ (x0 x1 : M), (op (op (d3 x0 x0 x1) x0) x0) = (d1 x0 x0) := fun x0 x1 => (((e17 (op (op (d3 x0 x0 x1) x0) x0) x0).symm : (op (op (d3 x0 x0 x1) x0) x0) = (d1 (d2 (op (op (d3 x0 x0 x1) x0) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e180 x0 x1)) : (d1 (d2 (op (op (d3 x0 x0 x1) x0) x0) x0) x0) = (d1 x0 x0)))
  have e247 : ∀ (x0 x1 : M), (op (d1 x0 x0) (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1 x0))) (e188 x0 x0).symm) : (op (d1 x0 x0) (d2 x1 x0)) = (op (op (op (d3 x0 x0 x0) x0) x0) (d2 x1 x0))).trans ((e165 x0 x0 x1) : (op (op (op (d3 x0 x0 x0) x0) x0) (d2 x1 x0)) = x1))
  have e248 : ∀ (x0 x2 : M), (d2 (op (d1 x0 x0) x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (d1 x0 x0) h)) (fun (h : M) => ⟨(d2 h x0), (e247 x0 h)⟩) (d2 (op (d1 x0 x0) x2) x0) x2 (e247 x0 (op (d1 x0 x0) x2))
  have e249 : ∀ (x0 x1 : M), (d2 (op (d1 x0 x0) x1) x0) = x1 := fun x0 x1 => ((e248 x0 x1) : (d2 (op (d1 x0 x0) x1) x0) = x1)
  have e250 : ∀ (x0 x1 : M), (op (d1 x0 x0) x1) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 x0) h)) (e18 x1 x0).symm) : (op (d1 x0 x0) x1) = (op (d1 x0 x0) (d2 (d1 x1 x0) x0))).trans ((e247 x0 (d1 x1 x0)) : (op (d1 x0 x0) (d2 (d1 x1 x0) x0)) = (d1 x1 x0)))
  have e251 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x1) x2)) = (d3 x0 x1 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op (d1 x1 x1) h))) (e247 x1 x2).symm) : (op x0 (op (d1 x1 x1) x2)) = (op x0 (op (d1 x1 x1) (op (d1 x1 x1) (d2 x2 x1))))).trans ((e24 x0 (d1 x1 x1) (d2 x2 x1)) : (op x0 (op (d1 x1 x1) (op (d1 x1 x1) (d2 x2 x1)))) = (d2 x0 (d1 x1 x1)))).trans ((e93 x0 x1 x1) : (d2 x0 (d1 x1 x1)) = (d3 x0 x1 x1)))
  have e255 : ∀ (x0 x1 : M), (d2 x0 x0) = (d2 (d2 (d1 x1 x1) x0) x1) := fun x0 x1 => (((e249 x1 (d2 x0 x0)).symm : (d2 x0 x0) = (d2 (op (d1 x1 x1) (d2 x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e50 (d1 x1 x1) x0)) : (d2 (op (d1 x1 x1) (d2 x0 x0)) x1) = (d2 (d2 (d1 x1 x1) x0) x1)))
  have e280 : ∀ (x0 x1 : M), (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e255 x1 x0).symm) : (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1) = (d1 (d2 x1 x1) x1)).trans ((e17 x1 x1) : (d1 (d2 x1 x1) x1) = x1))
  have e333 : ∀ (x0 x1 x2 : M), (d3 x0 x1 x1) = (op x0 (d1 x2 x1)) := fun x0 x1 x2 => (((e251 x0 x1 x2).symm : (d3 x0 x1 x1) = (op x0 (op (d1 x1 x1) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e250 x1 x2)) : (op x0 (op (d1 x1 x1) x2)) = (op x0 (d1 x2 x1))))
  have e334 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d3 x0 x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e17 x1 x2).symm) : (op x0 x1) = (op x0 (d1 (d2 x1 x2) x2))).trans ((e333 x0 x2 (d2 x1 x2)).symm : (op x0 (d1 (d2 x1 x2) x2)) = (d3 x0 x2 x2)))
  have e351 : ∀ (x0 x1 : M), (d3 x0 x1 x1) = (op x0 x1) := fun x0 x1 => (((e333 x0 x1 (d2 (d2 (d1 x0 x0) x1) x0)) : (d3 x0 x1 x1) = (op x0 (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e280 x0 x1)) : (op x0 (d1 (d2 (d2 (d1 x0 x0) x1) x0) x1)) = (op x0 x1)))
  have e374 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => (((e334 x0 x1 x2) : (op x0 x1) = (d3 x0 x2 x2)).trans ((e351 x0 x2) : (d3 x0 x2 x2) = (op x0 x2)))
  have e375 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((e374 x0 (d2 x2 x2) x1).symm : (op x0 x1) = (op x0 (d2 x2 x2))).trans ((e50 x0 x2) : (op x0 (d2 x2 x2)) = (d2 x0 x2)))
  have e405 : ∀ (x0 x1 : M), (d2 x0 x0) = x1 := fun x0 x1 => (((((e255 x0 x0) : (d2 x0 x0) = (d2 (d2 (d1 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e375 (d1 x0 x0) x1 x0).symm) : (d2 (d2 (d1 x0 x0) x0) x0) = (d2 (op (d1 x0 x0) x1) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e250 x0 x1)) : (d2 (op (d1 x0 x0) x1) x0) = (d2 (d1 x1 x0) x0))).trans ((e18 x1 x0) : (d2 (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e405 ua ua).symm.trans (e405 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x1)) x1) x1) x0) (op x1 (op x1 x3)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
