import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x2 x1) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x2 x1) x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op (op x2 x0) x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op (op x2 x0) x1)) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op (op x2 x1) x0)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op (op x2 x1) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x1) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x1) (op (op x2 x1) x0)) = (d1 x0 x1 x2))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x0 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e9 x1 x0 x2).symm) : (op x0 (op x0 (op (d1 x1 x0 x2) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (op x2 x0) x1)) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op (op x1 x0) (op (op x2 x0) x1)) x0))) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x0 x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x0 x2) x0)), (e17 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x0 x2) x0)) x3 (e17 x0 (op x0 x3) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x1 x0) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x1 x0) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x0 x1) x0)))).trans ((e17 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x0 x1) x0))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) x0 (op x0 x1)) x0))).trans ((e18 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) x0 (op x0 x1)) x0)) = x1))
  have e24 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op x0 x3)) x0 x2) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x0 x2) x0), (e17 x0 h x2)⟩) (op (d1 (op x0 (op x0 x3)) x0 x2) x0) x3 (e17 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e25 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x0 x1) x0)))).trans ((e17 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x0 x1) x0))) = x1))
  have e28 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e25 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) x0 (op x0 (op x0 x1))) x0)).trans ((e24 x0 (op x0 (op x0 x1)) x1) : (op (d1 (op x0 (op x0 x1)) x0 (op x0 (op x0 x1))) x0) = x1))
  have e30 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 (op x3 x0))) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(d1 h x0 x2), (e17 x0 h x2)⟩) (d1 (op x0 (op x0 (op x3 x0))) x0 x2) x3 (e17 x0 (op x0 (op x0 (op x3 x0))) x2)
  have e31 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 (op x1 x0))) x0 x2) = x1 := fun x0 x1 x2 => ((e30 x0 x2 x1) : (d1 (op x0 (op x0 (op x1 x0))) x0 x2) = x1)
  have e41 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) (op x0 x1)) = (op (op x2 x1) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e9 x0 x1 x2).symm) : (d2 (d1 x0 x1 x2) (op x0 x1)) = (d2 (op (op x0 x1) (op (op x2 x1) x0)) (op x0 x1))).trans ((e22 (op x0 x1) (op (op x2 x1) x0)) : (d2 (op (op x0 x1) (op (op x2 x1) x0)) (op x0 x1)) = (op (op x2 x1) x0)))
  have e49 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e22 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e27 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e51 : ∀ (x0 x1 : M), (d3 (d1 x0 x1 x0) (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e9 x0 x1 x0).symm) : (d3 (d1 x0 x1 x0) (op x0 x1)) = (d3 (op (op x0 x1) (op (op x0 x1) x0)) (op x0 x1))).trans ((e28 (op x0 x1) x0) : (d3 (op (op x0 x1) (op (op x0 x1) x0)) (op x0 x1)) = x0))
  have e53 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d3 x0 x1) := fun x0 x1 x2 => (((e28 x1 (op (d1 x0 x1 x2) x1)).symm : (op (d1 x0 x1 x2) x1) = (d3 (op x1 (op x1 (op (d1 x0 x1 x2) x1))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e17 x1 x0 x2)) : (d3 (op x1 (op x1 (op (d1 x0 x1 x2) x1))) x1) = (d3 x0 x1)))
  have e91 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op x1 (op (d1 x0 x1 x3) x1))) x1 x2)).trans ((e31 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op x1 (op (d1 x0 x1 x3) x1))) x1 x2) = (d1 x0 x1 x3)))
  have e103 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e49 x1 x0).symm) : (d2 (d2 x0 x1) x1) = (d2 (op x1 (d3 x0 x1)) x1)).trans ((e22 x1 (d3 x0 x1)) : (d2 (op x1 (d3 x0 x1)) x1) = (d3 x0 x1)))
  have e121 : ∀ (x0 x1 : M), (d3 (d1 x0 (d2 x1 x0) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (d1 x0 (d2 x1 x0) x0) h)) (e21 x0 x1).symm) : (d3 (d1 x0 (d2 x1 x0) x0) x1) = (d3 (d1 x0 (d2 x1 x0) x0) (op x0 (d2 x1 x0)))).trans ((e51 x0 (d2 x1 x0)) : (d3 (d1 x0 (d2 x1 x0) x0) (op x0 (d2 x1 x0))) = x0))
  have e128 : ∀ (x0 x1 x2 : M), (d3 (d1 x0 x1 x2) (op x0 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e91 x0 x1 x0 x2).symm) : (d3 (d1 x0 x1 x2) (op x0 x1)) = (d3 (d1 x0 x1 x0) (op x0 x1))).trans ((e51 x0 x1) : (d3 (d1 x0 x1 x0) (op x0 x1)) = x0))
  have e132 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (d1 x0 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1 x2))) (e53 x0 x1 x2).symm) : (d2 (d3 x0 x1) (d1 x0 x1 x2)) = (d2 (op (d1 x0 x1 x2) x1) (d1 x0 x1 x2))).trans ((e22 (d1 x0 x1 x2) x1) : (d2 (op (d1 x0 x1 x2) x1) (d1 x0 x1 x2)) = x1))
  obtain ⟨d4, e140⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (d2 x1 x0) x0) := ⟨fun x0 x1 => (d1 x0 (d2 x1 x0) x0), fun x0 x1 => rfl⟩
  have e142 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e140 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (d1 x0 (d2 x1 x0) x0) x1)).trans ((e121 x0 x1) : (d3 (d1 x0 (d2 x1 x0) x0) x1) = x0))
  have e179 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (d4 x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (d4 x0 x1) x1 x2))) (e142 x0 x1).symm) : (d2 x0 (d1 (d4 x0 x1) x1 x2)) = (d2 (d3 (d4 x0 x1) x1) (d1 (d4 x0 x1) x1 x2))).trans ((e132 (d4 x0 x1) x1 x2) : (d2 (d3 (d4 x0 x1) x1) (d1 (d4 x0 x1) x1 x2)) = x1))
  have e207 : ∀ (x0 x2 x3 : M), (d1 (d4 x0 (d2 x0 x3)) (d2 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (d4 x0 h) h x2), (e179 x0 h x2)⟩) (d1 (d4 x0 (d2 x0 x3)) (d2 x0 x3) x2) x3 (e179 x0 (d2 x0 x3) x2)
  obtain ⟨d5, e208⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (d4 x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (d4 x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e210 : ∀ (x0 x1 : M), (d2 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e208 x1 x0)) : (d2 x0 (d5 x1 x0)) = (d2 x0 (d1 (d4 x0 x1) x1 x1))).trans ((e179 x0 x1 x1) : (d2 x0 (d1 (d4 x0 x1) x1 x1)) = x1))
  have e211 : ∀ (x0 x1 : M), (d5 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e208 (d2 x0 x1) x0) : (d5 (d2 x0 x1) x0) = (d1 (d4 x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1))).trans ((e207 x0 (d2 x0 x1) x1) : (d1 (d4 x0 (d2 x0 x1)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e219 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e210 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d2 x1 (d5 x0 x1)))).trans ((e21 (d5 x0 x1) x1) : (op (d5 x0 x1) (d2 x1 (d5 x0 x1))) = x1))
  have e225 : ∀ (x0 x1 : M), (d5 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x1 x0))) (e22 x1 x0).symm) : (d5 x0 (op x1 x0)) = (d5 (d2 (op x1 x0) x1) (op x1 x0))).trans ((e211 (op x1 x0) x1) : (d5 (d2 (op x1 x0) x1) (op x1 x0)) = x1))
  have e226 : ∀ (x0 x1 : M), (d5 (d3 x0 x1) (d2 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (d2 x0 x1))) (e103 x0 x1).symm) : (d5 (d3 x0 x1) (d2 x0 x1)) = (d5 (d2 (d2 x0 x1) x1) (d2 x0 x1))).trans ((e211 (d2 x0 x1) x1) : (d5 (d2 (d2 x0 x1) x1) (d2 x0 x1)) = x1))
  have e871 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((((e225 x2 (op x0 x1)).symm : (op x0 x1) = (d5 x2 (op (op x0 x1) x2))).trans ((congrArg (fun (h : M) => (d5 h (op (op x0 x1) x2))) (e128 x2 x1 x0).symm) : (d5 x2 (op (op x0 x1) x2)) = (d5 (d3 (d1 x2 x1 x0) (op x2 x1)) (op (op x0 x1) x2)))).trans ((congrArg (fun (h : M) => (d5 (d3 (d1 x2 x1 x0) (op x2 x1)) h)) (e41 x2 x1 x0).symm) : (d5 (d3 (d1 x2 x1 x0) (op x2 x1)) (op (op x0 x1) x2)) = (d5 (d3 (d1 x2 x1 x0) (op x2 x1)) (d2 (d1 x2 x1 x0) (op x2 x1))))).trans ((e226 (d1 x2 x1 x0) (op x2 x1)) : (d5 (d3 (d1 x2 x1 x0) (op x2 x1)) (d2 (d1 x2 x1 x0) (op x2 x1))) = (op x2 x1)))
  have e937 : ∀ (x0 x1 x2 : M), (op x0 x1) = x2 := fun x0 x1 x2 => (((e871 (d5 x1 x2) x1 x0).symm : (op x0 x1) = (op (d5 x1 x2) x1)).trans ((e219 x1 x2) : (op (d5 x1 x2) x1) = x2))
  intro ua ub
  exact (e937 ua ua ua).symm.trans (e937 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x2 x1) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
