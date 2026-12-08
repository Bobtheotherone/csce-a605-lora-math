import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 x1) (op (op (op x2 x3) x0) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 x1) (op (op (op x2 x3) x0) x1)))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x2 x3) x1) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x2 x3) x1) x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 x4) x0) (op (op (op x0 x4) x0) (op (op (op x2 x3) (op x0 x4)) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op (op h x0) (op (op (op x2 x3) h) x0))), (e2 x0 h x2 x3)⟩) (op (op (op x0 x4) x0) (op (op (op x0 x4) x0) (op (op (op x2 x3) (op x0 x4)) x0))) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op x0 x1) (op (op (op x0 x0) x0) x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op (op x0 x1) (op (op (op x0 x0) x0) x1))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x1 x1) x1) x0))))).trans ((e2 x0 x1 x1 x1) : (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x1 x1) x1) x0)))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x0)))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op (op (op x0 x1) x0) (op (op (op x0 x1) x0) (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x0))) = x1))
  have e10 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x1 x0) (op (op x2 x1) x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op x1 x0) (op (op h x1) x0))))) (e2 x0 x2 x0 x0).symm) : (op x0 (op (op x1 x0) (op (op x1 x0) (op (op x2 x1) x0)))) = (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x0 (op (op x2 x0) (op (op x2 x0) (op (op (op x0 x0) x2) x0)))) x1) x0))))).trans ((e2 x0 x1 x0 (op (op x2 x0) (op (op x2 x0) (op (op (op x0 x0) x2) x0)))) : (op x0 (op (op x1 x0) (op (op x1 x0) (op (op (op x0 (op (op x2 x0) (op (op x2 x0) (op (op (op x0 x0) x2) x0)))) x1) x0)))) = x1))
  have e28 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))) = (d1 x0 x1) := fun x0 x1 x2 => (((e7 x1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1)))).symm : (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))) = (d1 (op x1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1)))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e10 x1 x0 x2)) : (d1 (op x1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1)))) x1) = (d1 x0 x1)))
  have e44 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 x0) x1)) = (d1 (d1 x0 x1) (op x0 x1)) := fun x0 x1 x2 => (((e7 (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))).symm : (op (op x0 x1) (op (op x2 x0) x1)) = (d1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e28 x0 x1 x2)) : (d1 (op (op x0 x1) (op (op x0 x1) (op (op x2 x0) x1))) (op x0 x1)) = (d1 (d1 x0 x1) (op x0 x1))))
  have e58 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d1 (d1 (d1 x1 x2) (op x1 x2)) (op x1 x2)) := fun x0 x1 x2 => (((e7 (op x1 x2) (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d1 (op (op x1 x2) (op (op x0 x1) x2)) (op x1 x2))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e44 x1 x2 x0)) : (d1 (op (op x1 x2) (op (op x0 x1) x2)) (op x1 x2)) = (d1 (d1 (d1 x1 x2) (op x1 x2)) (op x1 x2))))
  have e72 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e58 x2 x0 x1).symm) : (d1 (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) (op x2 x0)) = (d1 (op (op x2 x0) x1) (op x2 x0))).trans ((e7 (op x2 x0) x1) : (d1 (op (op x2 x0) x1) (op x2 x0)) = x1))
  have e101 : ∀ (x0 x2 x3 : M), (d1 (d1 (d1 x0 (d1 x3 (op x2 x0))) (op x0 (d1 x3 (op x2 x0)))) (op x0 (d1 x3 (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x2 x0))) (fun (h : M) => ⟨(d1 (d1 (d1 x0 h) (op x0 h)) (op x0 h)), (e72 x0 h x2)⟩) (d1 (d1 (d1 x0 (d1 x3 (op x2 x0))) (op x0 (d1 x3 (op x2 x0)))) (op x0 (d1 x3 (op x2 x0)))) x3 (e72 x0 (d1 x3 (op x2 x0)) x2)
  obtain ⟨d2, e102⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x1 x0)) := ⟨fun x0 x1 => (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e103 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e102 x1 x0).symm : (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) = (d2 x1 x0))
  have e104 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e102 x0 x1)) : (d1 (d2 x0 x1) (op x2 x1)) = (d1 (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x1 x0)) (op x2 x1))).trans ((e72 x1 x0 x2) : (d1 (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x1 x0)) (op x2 x1)) = x0))
  have e105 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 x2)) x2) = x0 := fun x0 x1 x2 => (((e102 (d1 x0 (op x1 x2)) x2) : (d2 (d1 x0 (op x1 x2)) x2) = (d1 (d1 (d1 x2 (d1 x0 (op x1 x2))) (op x2 (d1 x0 (op x1 x2)))) (op x2 (d1 x0 (op x1 x2))))).trans ((e101 x2 x1 x0) : (d1 (d1 (d1 x2 (d1 x0 (op x1 x2))) (op x2 (d1 x0 (op x1 x2)))) (op x2 (d1 x0 (op x1 x2)))) = x0))
  have e125 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d1 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 (d1 x1 x2)) h)) (e6 x2 x1).symm) : (d1 (d2 x0 (d1 x1 x2)) x1) = (d1 (d2 x0 (d1 x1 x2)) (op x2 (d1 x1 x2)))).trans ((e104 x0 (d1 x1 x2) x2) : (d1 (d2 x0 (d1 x1 x2)) (op x2 (d1 x1 x2))) = x0))
  have e126 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e104 x2 x1 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1)))).trans ((e6 (op x0 x1) (d2 x2 x1)) : (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1))) = (d2 x2 x1)))
  have e155 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x0 x1)) = (d2 (d2 x1 x0) x1) := fun x0 x1 => (((e105 (d1 (d1 x0 x1) (op x0 x1)) x0 x1).symm : (d1 (d1 x0 x1) (op x0 x1)) = (d2 (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e103 x0 x1)) : (d2 (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x0 x1)) x1) = (d2 (d2 x1 x0) x1)))
  have e161 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (d2 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 h) (d2 x1 x2))) (e104 x1 x2 x0).symm) : (d1 (d2 x0 x1) (d2 x1 x2)) = (d1 (d2 x0 (d1 (d2 x1 x2) (op x0 x2))) (d2 x1 x2))).trans ((e125 x0 (d2 x1 x2) (op x0 x2)) : (d1 (d2 x0 (d1 (d2 x1 x2) (op x0 x2))) (d2 x1 x2)) = x0))
  have e216 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = (d2 (d2 x1 (op x1 x0)) x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 x0 h)) (e126 x1 x0 x1).symm) : (d1 x0 (d2 x1 x0)) = (d1 x0 (op (op x1 x0) x1))).trans ((congrArg (fun (h : M) => (d1 h (op (op x1 x0) x1))) (e7 x1 x0).symm) : (d1 x0 (op (op x1 x0) x1)) = (d1 (d1 (op x1 x0) x1) (op (op x1 x0) x1)))).trans ((e155 (op x1 x0) x1) : (d1 (d1 (op x1 x0) x1) (op (op x1 x0) x1)) = (d2 (d2 x1 (op x1 x0)) x1)))
  have e245 : ∀ (x0 x1 : M), (d2 (d2 x0 (op x0 (d2 x1 x0))) x0) = x1 := fun x0 x1 => (((e216 (d2 x1 x0) x0).symm : (d2 (d2 x0 (op x0 (d2 x1 x0))) x0) = (d1 (d2 x1 x0) (d2 x0 (d2 x1 x0)))).trans ((e161 x1 x0 (d2 x1 x0)) : (d1 (d2 x1 x0) (d2 x0 (d2 x1 x0))) = x1))
  have e258 : ∀ (x0 x2 : M), (d2 x0 (op x0 (d2 (d2 x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(d2 x0 (op x0 (d2 h x0))), (e245 x0 h)⟩) (d2 x0 (op x0 (d2 (d2 x2 x0) x0))) x2 (e245 x0 (d2 x2 x0))
  obtain ⟨d3, e259⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 x1 (op x1 (d2 x0 x1))) := ⟨fun x0 x1 => (d2 x1 (op x1 (d2 x0 x1))), fun x0 x1 => rfl⟩
  have e260 : ∀ (x0 x1 : M), (d2 x0 (op x0 (d2 x1 x0))) = (d3 x1 x0) := fun x0 x1 => ((e259 x1 x0).symm : (d2 x0 (op x0 (d2 x1 x0))) = (d3 x1 x0))
  have e262 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e259 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (d2 x1 (op x1 (d2 (d2 x0 x1) x1)))).trans ((e258 x1 x0) : (d2 x1 (op x1 (d2 (d2 x0 x1) x1))) = x0))
  have e299 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (d3 x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 x1) h)) (e260 x1 x2).symm) : (d1 (d2 x0 x1) (d3 x2 x1)) = (d1 (d2 x0 x1) (d2 x1 (op x1 (d2 x2 x1))))).trans ((e161 x0 x1 (op x1 (d2 x2 x1))) : (d1 (d2 x0 x1) (d2 x1 (op x1 (d2 x2 x1)))) = x0))
  have e345 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 x1) h)) (e262 x2 x1).symm) : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x1) (d3 (d2 x2 x1) x1))).trans ((e299 x0 x1 (d2 x2 x1)) : (d1 (d2 x0 x1) (d3 (d2 x2 x1) x1)) = x0))
  have e354 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e260 x1 x0).symm) : (d1 (d3 x0 x1) x2) = (d1 (d2 x1 (op x1 (d2 x0 x1))) x2)).trans ((e345 x1 (op x1 (d2 x0 x1)) x2) : (d1 (d2 x1 (op x1 (d2 x0 x1))) x2) = x1))
  have e379 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e262 x0 x2).symm) : (d1 x0 x1) = (d1 (d3 (d2 x0 x2) x2) x1)).trans ((e354 (d2 x0 x2) x2 x1) : (d1 (d3 (d2 x0 x2) x2) x1) = x2))
  intro ua ub
  exact (e379 ua ua ua).symm.trans (e379 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 x1) (op (op x0 x1) (op (op (op x2 x3) x0) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
