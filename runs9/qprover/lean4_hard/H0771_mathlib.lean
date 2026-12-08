import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op x1 (op (op x0 x2) (op x2 (op x0 x3))))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op x1 (op (op x0 x2) (op x2 (op x0 x3))))) x2) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 (op x1 x3))))) x2) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 (op x1 x3))))) x2) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x4 x2)) (op x0 (op (op (op x4 x2) x2) (op x2 (op (op x4 x2) x3))))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op x0 h) (op x0 (op (op h x2) (op x2 (op h x3))))), (e2 x0 h x2 x3)⟩) (op (op x0 (op x4 x2)) (op x0 (op (op (op x4 x2) x2) (op x2 (op (op x4 x2) x3))))) x4 (e2 x0 (op x4 x2) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x0 x0))))) := ⟨fun x0 x1 => (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x0 x0))))), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x0 x0))))) = (d1 x0 x1) := fun x0 x1 => ((e4 x0 x1).symm : (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x0 x0))))) = (d1 x0 x1))
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x0 x0))))) x1)).trans ((e2 x0 x0 x1 x0) : (op (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x0 x0))))) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op (op (op x0 x1) x1) (op x1 (op (op x0 x1) (op x0 x1))))))).trans ((e3 (op x0 x1) x1 (op x0 x1) x0) : (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op (op (op x0 x1) x1) (op x1 (op (op x0 x1) (op x0 x1)))))) = x0))
  have e12 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x1 x3))))) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x1 x3))))) x2)) (e6 x0 x1).symm) : (op (op x0 (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x1 x3))))) x2) = (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x1 x3))))) x2)).trans ((e2 (d1 x0 x1) x1 x2 x3) : (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x1 x3))))) x2) = x1))
  obtain ⟨d2, e36⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (d1 x1 x0) (op (op x0 x2) (op x2 (op x0 x0)))) := ⟨fun x0 x1 x2 => (op (d1 x1 x0) (op (op x0 x2) (op x2 (op x0 x0)))), fun x0 x1 x2 => rfl⟩
  have e38 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e36 x1 x0 x2)) : (op (op x0 (d2 x1 x0 x2)) x2) = (op (op x0 (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x1 x1))))) x2)).trans ((e12 x0 x1 x2 x1) : (op (op x0 (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x1 x1))))) x2) = x1))
  have e53 : ∀ (x0 x2 x3 : M), (op x0 (d2 (op x3 x2) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (d2 h x0 x2)), (e38 x0 h x2)⟩) (op x0 (d2 (op x3 x2) x0 x2)) x3 (e38 x0 (op x3 x2) x2)
  have e54 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x2) x0 x2)) = x1 := fun x0 x1 x2 => ((e53 x0 x2 x1) : (op x0 (d2 (op x1 x2) x0 x2)) = x1)
  have e83 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 x3)))) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 h)))) x2)) (e54 x1 x3 x0).symm) : (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 x3)))) x2) = (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 (op x1 (d2 (op x3 x0) x1 x0)))))) x2)).trans ((e2 x0 x1 x2 (d2 (op x3 x0) x1 x0)) : (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 (op x1 (d2 (op x3 x0) x1 x0)))))) x2) = x1))
  have e84 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x2 x1))) (e54 x2 x0 x1).symm) : (d1 x0 (d2 (op x0 x1) x2 x1)) = (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1))).trans ((e7 x2 (d2 (op x0 x1) x2 x1)) : (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1)) = x2))
  have e115 : ∀ (x0 x1 x3 : M), (d2 (op x0 x1) (d1 x0 x3) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d2 (op x0 x1) h x1), (e84 x0 x1 h)⟩) (d2 (op x0 x1) (d1 x0 x3) x1) x3 (e84 x0 x1 (d1 x0 x3))
  obtain ⟨d3, e116⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e118 : ∀ (x0 x1 : M), (d1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e116 x1 x0)) : (d1 x0 (d3 x1 x0)) = (d1 x0 (d2 (op x0 x1) x1 x1))).trans ((e84 x0 x1 x1) : (d1 x0 (d2 (op x0 x1) x1 x1)) = x1))
  have e119 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e116 (d1 x0 x1) x0) : (d3 (d1 x0 x1) x0) = (d2 (op x0 (d1 x0 x1)) (d1 x0 x1) (d1 x0 x1))).trans ((e115 x0 (d1 x0 x1) x1) : (d2 (op x0 (d1 x0 x1)) (d1 x0 x1) (d1 x0 x1)) = x1))
  have e130 : ∀ (x0 x1 : M), (d3 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e7 x0 x1).symm) : (d3 x0 (op x0 x1)) = (d3 (d1 (op x0 x1) x1) (op x0 x1))).trans ((e119 (op x0 x1) x1) : (d3 (d1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e222 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (d1 x1 x2))) x1) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 h)) x1)) (e5 x1 x2).symm) : (op (op (op x0 x1) (op x0 (d1 x1 x2))) x1) = (op (op (op x0 x1) (op x0 (op (op x1 x1) (op x1 (op (op x1 x2) (op x2 (op x1 x1))))))) x1)).trans ((e83 x0 x1 x1 (op (op x1 x2) (op x2 (op x1 x1)))) : (op (op (op x0 x1) (op x0 (op (op x1 x1) (op x1 (op (op x1 x2) (op x2 (op x1 x1))))))) x1) = x1))
  have e262 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 x2)) x1) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 h)) x1)) (e118 x1 x2).symm) : (op (op (op x0 x1) (op x0 x2)) x1) = (op (op (op x0 x1) (op x0 (d1 x1 (d3 x2 x1)))) x1)).trans ((e222 x0 x1 (d3 x2 x1)) : (op (op (op x0 x1) (op x0 (d1 x1 (d3 x2 x1)))) x1) = x1))
  have e280 : ∀ (x0 x1 : M), (op (d1 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e5 x0 x1).symm) : (op (d1 x0 x1) x0) = (op (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x0 x0))))) x0)).trans ((e262 x0 x0 (op (op x0 x1) (op x1 (op x0 x0)))) : (op (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x0 x0))))) x0) = x0))
  have e328 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e119 x1 x0).symm : x0 = (d3 (d1 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d3 (d1 x1 x0) h)) (e280 x1 x0).symm) : (d3 (d1 x1 x0) x1) = (d3 (d1 x1 x0) (op (d1 x1 x0) x1)))).trans ((e130 (d1 x1 x0) x1) : (d3 (d1 x1 x0) (op (d1 x1 x0) x1)) = x1))
  intro ua ub
  exact (e328 ua ua).symm.trans (e328 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op x1 (op (op x0 x2) (op x2 (op x0 x3))))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
