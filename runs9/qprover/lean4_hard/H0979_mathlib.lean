import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x0 x2) x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x0 x2) x0)) (op x1 x1)))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op (op x1 x2) x1)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op (op x1 x2) x1)) (op x0 x0)))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op (op x0 x2) x0)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op (op x0 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x2) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x1) (op (op x0 x2) x0)) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x0 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h (op x0 x0))))) (e9 x1 x0 x2).symm) : (op x0 (op x0 (op (d1 x1 x0 x2) (op x0 x0)))) = (op x0 (op x0 (op (op (op x1 x0) (op (op x1 x2) x1)) (op x0 x0))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op (op x1 x0) (op (op x1 x2) x1)) (op x0 x0)))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x0 x2) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x0 x2) (op x0 x0))), (e16 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x0 x2) (op x0 x0))) x3 (e16 x0 (op x0 x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x1 x0) (op x1 x1))) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x1 x0) (op x1 x1))), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e18 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x0 x1) (op x0 x0))))).trans ((e16 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x0 x1) (op x0 x0)))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e18 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) x0 (op x0 x1)) (op x0 x0)))).trans ((e17 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) x0 (op x0 x1)) (op x0 x0))) = x1))
  have e23 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op x0 x3)) x0 x2) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x0 x2) (op x0 x0)), (e16 x0 h x2)⟩) (op (d1 (op x0 (op x0 x3)) x0 x2) (op x0 x0)) x3 (e16 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) (op x1 x1)) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e24 x0 x1).symm : (op (d1 x0 x1 x0) (op x1 x1)) = (d3 x0 x1))
  have e26 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e24 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x0 x1) (op x0 x0))))).trans ((e16 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x0 x1) (op x0 x0)))) = x1))
  have e27 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e24 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) x0 (op x0 (op x0 x1))) (op x0 x0))).trans ((e23 x0 (op x0 (op x0 x1)) x1) : (op (d1 (op x0 (op x0 x1)) x0 (op x0 (op x0 x1))) (op x0 x0)) = x1))
  have e29 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 (op x3 (op x0 x0)))) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h (op x0 x0))))) (fun (h : M) => ⟨(d1 h x0 x2), (e16 x0 h x2)⟩) (d1 (op x0 (op x0 (op x3 (op x0 x0)))) x0 x2) x3 (e16 x0 (op x0 (op x0 (op x3 (op x0 x0)))) x2)
  have e30 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 (op x1 (op x0 x0)))) x0 x2) = x1 := fun x0 x1 x2 => ((e29 x0 x2 x1) : (d1 (op x0 (op x0 (op x1 (op x0 x0)))) x0 x2) = x1)
  have e35 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x1)) = (d1 x1 (d2 x0 x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (op x1 x2) x1))) (e20 x1 x0).symm) : (op x0 (op (op x1 x2) x1)) = (op (op x1 (d2 x0 x1)) (op (op x1 x2) x1))).trans ((e9 x1 (d2 x0 x1) x2) : (op (op x1 (d2 x0 x1)) (op (op x1 x2) x1)) = (d1 x1 (d2 x0 x1) x2)))
  have e45 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e21 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e26 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e47 : ∀ (x0 x1 : M), (d3 (d1 x0 x1 x1) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e9 x0 x1 x1).symm) : (d3 (d1 x0 x1 x1) (op x0 x1)) = (d3 (op (op x0 x1) (op (op x0 x1) x0)) (op x0 x1))).trans ((e27 (op x0 x1) x0) : (d3 (op (op x0 x1) (op (op x0 x1) x0)) (op x0 x1)) = x0))
  have e49 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 x2 => (((e27 x1 (op (d1 x0 x1 x2) (op x1 x1))).symm : (op (d1 x0 x1 x2) (op x1 x1)) = (d3 (op x1 (op x1 (op (d1 x0 x1 x2) (op x1 x1)))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e16 x1 x0 x2)) : (d3 (op x1 (op x1 (op (d1 x0 x1 x2) (op x1 x1)))) x1) = (d3 x0 x1)))
  have e51 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 h) x0)) (e20 x0 x1).symm) : (d3 (op x0 x1) x0) = (d3 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((e27 x0 (d2 x1 x0)) : (d3 (op x0 (op x0 (d2 x1 x0))) x0) = (d2 x1 x0)))
  have e89 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e16 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (op (d1 x0 x1 x3) (op x1 x1)))) x1 x2)).trans ((e30 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (op (d1 x0 x1 x3) (op x1 x1)))) x1 x2) = (d1 x0 x1 x3)))
  have e90 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((((e30 x1 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op x1 (op x1 (op (d1 x0 x1 x0) (op x1 x1)))) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op x1 (op x1 h)) x1 x2)) (e25 x0 x1)) : (d1 (op x1 (op x1 (op (d1 x0 x1 x0) (op x1 x1)))) x1 x2) = (d1 (op x1 (op x1 (d3 x0 x1))) x1 x2))).trans ((congrArg (fun (h : M) => (d1 (op x1 h) x1 x2)) (e45 x1 x0)) : (d1 (op x1 (op x1 (d3 x0 x1))) x1 x2) = (d1 (op x1 (d2 x0 x1)) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e20 x1 x0)) : (d1 (op x1 (d2 x0 x1)) x1 x2) = (d1 x0 x1 x2)))
  have e103 : ∀ (x0 x1 : M), (d3 (d1 x0 (d2 x1 x0) x0) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d3 h x1)) (e90 x0 (d2 x1 x0) (d2 x1 x0))) : (d3 (d1 x0 (d2 x1 x0) x0) x1) = (d3 (d1 x0 (d2 x1 x0) (d2 x1 x0)) x1)).trans ((congrArg (fun (h : M) => (d3 (d1 x0 (d2 x1 x0) (d2 x1 x0)) h)) (e20 x0 x1).symm) : (d3 (d1 x0 (d2 x1 x0) (d2 x1 x0)) x1) = (d3 (d1 x0 (d2 x1 x0) (d2 x1 x0)) (op x0 (d2 x1 x0))))).trans ((e47 x0 (d2 x1 x0)) : (d3 (d1 x0 (d2 x1 x0) (d2 x1 x0)) (op x0 (d2 x1 x0))) = x0))
  obtain ⟨d4, e115⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (d2 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (d2 x1 x0) x0), fun x0 x1 => rfl⟩
  have e116 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0) x0) = (d4 x0 x1) := fun x0 x1 => ((e115 x0 x1).symm : (d1 x0 (d2 x1 x0) x0) = (d4 x0 x1))
  have e117 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e115 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (d1 x0 (d2 x1 x0) x0) x1)).trans ((e103 x0 x1) : (d3 (d1 x0 (d2 x1 x0) x0) x1) = x0))
  have e131 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 x1 x0) x2) = (d4 x0 x1) := fun x0 x1 x2 => (((e89 x0 (d2 x1 x0) x0 x2).symm : (d1 x0 (d2 x1 x0) x2) = (d1 x0 (d2 x1 x0) x0)).trans ((e116 x0 x1) : (d1 x0 (d2 x1 x0) x0) = (d4 x0 x1)))
  have e186 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (d1 x0 x1 x2)) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1 x2))) (e49 x0 x1 x2).symm) : (d2 (d3 x0 x1) (d1 x0 x1 x2)) = (d2 (op (d1 x0 x1 x2) (op x1 x1)) (d1 x0 x1 x2))).trans ((e21 (d1 x0 x1 x2) (op x1 x1)) : (d2 (op (d1 x0 x1 x2) (op x1 x1)) (d1 x0 x1 x2)) = (op x1 x1)))
  have e258 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (d4 x0 x1) x1 x2)) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (d4 x0 x1) x1 x2))) (e117 x0 x1).symm) : (d2 x0 (d1 (d4 x0 x1) x1 x2)) = (d2 (d3 (d4 x0 x1) x1) (d1 (d4 x0 x1) x1 x2))).trans ((e186 (d4 x0 x1) x1 x2) : (d2 (d3 (d4 x0 x1) x1) (d1 (d4 x0 x1) x1 x2)) = (op x1 x1)))
  have e531 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x1)) = (d4 x1 x0) := fun x0 x1 x2 => (((e35 x0 x1 x2) : (op x0 (op (op x1 x2) x1)) = (d1 x1 (d2 x0 x1) x2)).trans ((e131 x1 x0 x2) : (d1 x1 (d2 x0 x1) x2) = (d4 x1 x0)))
  have e532 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d4 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e20 x2 x1).symm) : (op x0 (op x1 x2)) = (op x0 (op (op x2 (d2 x1 x2)) x2))).trans ((e531 x0 x2 (d2 x1 x2)) : (op x0 (op (op x2 (d2 x1 x2)) x2)) = (d4 x2 x0)))
  have e563 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((((e51 x2 (op x0 x1)).symm : (d2 (op x0 x1) x2) = (d3 (op x2 (op x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e532 x2 x0 x1)) : (d3 (op x2 (op x0 x1)) x2) = (d3 (d4 x1 x2) x2))).trans ((e117 x1 x2) : (d3 (d4 x1 x2) x2) = x1))
  have e614 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((e258 (op x0 x1) x0 x0).symm : (op x0 x0) = (d2 (op x0 x1) (d1 (d4 (op x0 x1) x0) x0 x0))).trans ((e563 x0 x1 (d1 (d4 (op x0 x1) x0) x0 x0)) : (d2 (op x0 x1) (d1 (d4 (op x0 x1) x0) x0 x0)) = x1))
  intro ua ub
  exact (e614 ua ua).symm.trans (e614 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x0 x2) x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
