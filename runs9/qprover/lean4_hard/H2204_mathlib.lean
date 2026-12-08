import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x1 (op x1 (op x3 x0))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x1 (op x1 (op x3 x0))) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op (op x0 (op x0 (op x2 x3))) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x1) x0) (op (op x0 (op x0 (op x2 x3))) x3)) x0) = x3)
  have e3 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 x1) x0) (op (op x0 (op x0 (op x2 (op x4 x0)))) (op x4 x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) (op (op x0 (op x0 (op x2 h))) h)), (e2 x0 x1 x2 h)⟩) (op (op (op x0 x1) x0) (op (op x0 (op x0 (op x2 (op x4 x0)))) (op x4 x0))) x4 (e2 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x0) x1) (op (op x1 (op x1 (op x0 x0))) x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) (op (op x1 (op x1 (op x0 x0))) x0)), fun x0 x1 => rfl⟩
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op x0 x1)) x1) (op (op x1 (op x1 (op (op x0 x1) (op x0 x1)))) (op x0 x1)))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op x1 (op x0 x1)) x1) (op (op x1 (op x1 (op (op x0 x1) (op x0 x1)))) (op x0 x1))) = x0))
  have e11 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op (op x0 (op x0 x2)) x3)) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x0) (op (op x0 (op x0 h)) x3)) x0)) (e2 x3 x0 x0 x2).symm) : (op (op (op (op x0 x1) x0) (op (op x0 (op x0 x2)) x3)) x0) = (op (op (op (op x0 x1) x0) (op (op x0 (op x0 (op (op (op (op x3 x0) x3) (op (op x3 (op x3 (op x0 x2))) x2)) x3))) x3)) x0)).trans ((e2 x0 x1 (op (op (op x3 x0) x3) (op (op x3 (op x3 (op x0 x2))) x2)) x3) : (op (op (op (op x0 x1) x0) (op (op x0 (op x0 (op (op (op (op x3 x0) x3) (op (op x3 (op x3 (op x0 x2))) x2)) x3))) x3)) x0) = x3))
  have e35 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op x0 x2)) (op (op (op (op x0 x1) x0) x4) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) x0) h) x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x2)) h), (e11 x0 x1 x2 h)⟩) (op (op x0 (op x0 x2)) (op (op (op (op x0 x1) x0) x4) x0)) x4 (e11 x0 x1 x2 (op (op (op (op x0 x1) x0) x4) x0))
  have e36 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x0 x1)) (op (op (op (op x0 x2) x0) x3) x0)) = x3 := fun x0 x1 x2 x3 => ((e35 x0 x2 x1 x3) : (op (op x0 (op x0 x1)) (op (op (op (op x0 x2) x0) x3) x0)) = x3)
  have e45 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 x2) x0) (op (op x0 (op x0 x1)) x4)) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op x0 (op x0 x1)) h)) (fun (h : M) => ⟨(op (op (op (op x0 x2) x0) h) x0), (e36 x0 x1 x2 h)⟩) (op (op (op (op x0 x2) x0) (op (op x0 (op x0 x1)) x4)) x0) x4 (e36 x0 x1 x2 (op (op x0 (op x0 x1)) x4))
  obtain ⟨d2, e46⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) x1) x0) x1) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x1) x0) x1), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d2 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e46 x2 x0)) : (op (op x0 (op x0 x1)) (d2 x2 x0)) = (op (op x0 (op x0 x1)) (op (op (op (op x0 x2) x0) x2) x0))).trans ((e36 x0 x1 x2 x2) : (op (op x0 (op x0 x1)) (op (op (op (op x0 x2) x0) x2) x0)) = x2))
  have e49 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 (op x0 x1)) x2) x0) = x2 := fun x0 x1 x2 => (((e46 (op (op x0 (op x0 x1)) x2) x0) : (d2 (op (op x0 (op x0 x1)) x2) x0) = (op (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) (op (op x0 (op x0 x1)) x2)) x0)).trans ((e45 x0 x1 (op (op x0 (op x0 x1)) x2) x2) : (op (op (op (op x0 (op (op x0 (op x0 x1)) x2)) x0) (op (op x0 (op x0 x1)) x2)) x0) = x2))
  have e70 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d1 x2 (d2 x2 x0)) := fun x0 x1 x2 => (((e7 (op x0 (op x0 x1)) (d2 x2 x0)).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) (d2 x2 x0)) (d2 x2 x0))).trans ((congrArg (fun (h : M) => (d1 h (d2 x2 x0))) (e48 x0 x1 x2)) : (d1 (op (op x0 (op x0 x1)) (d2 x2 x0)) (d2 x2 x0)) = (d1 x2 (d2 x2 x0))))
  obtain ⟨d3, e80⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e82 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e80 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 (op x1 x0)) x0) x1)).trans ((e49 x1 x0 x0) : (d2 (op (op x1 (op x1 x0)) x0) x1) = x0))
  have e90 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d3 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e82 x2 x0).symm) : (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x1)) (d2 (d3 x2 x0) x0))).trans ((e48 x0 x1 (d3 x2 x0)) : (op (op x0 (op x0 x1)) (d2 (d3 x2 x0) x0)) = (d3 x2 x0)))
  have e161 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e7 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 (op (op x0 (op x0 x1)) x0) h)) (e49 x0 x1 x0).symm) : (d1 (op (op x0 (op x0 x1)) x0) x0) = (d1 (op (op x0 (op x0 x1)) x0) (d2 (op (op x0 (op x0 x1)) x0) x0)))).trans ((e70 x0 x2 (op (op x0 (op x0 x1)) x0)).symm : (d1 (op (op x0 (op x0 x1)) x0) (d2 (op (op x0 (op x0 x1)) x0) x0)) = (op x0 (op x0 x2))))
  have e208 : ∀ (x0 x1 x2 : M), (d3 (d3 x0 x1) x1) = (d3 (d3 x2 x1) x1) := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d3 h x1)) (e90 x1 x0 x0).symm) : (d3 (d3 x0 x1) x1) = (d3 (op (op x1 (op x1 x0)) x0) x1)).trans ((e90 x1 x0 (op (op x1 (op x1 x0)) x0)).symm : (d3 (op (op x1 (op x1 x0)) x0) x1) = (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x0)))).trans ((e161 (op x1 (op x1 x0)) x0 x2) : (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x0)) = (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x2)))).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 x0)) h)) (e90 x1 x0 x2)) : (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x2)) = (op (op x1 (op x1 x0)) (d3 x2 x1)))).trans ((e90 x1 x0 (d3 x2 x1)) : (op (op x1 (op x1 x0)) (d3 x2 x1)) = (d3 (d3 x2 x1) x1)))
  have e267 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x2 x1) := fun x0 x1 x2 => ((((e82 (d3 x0 x1) x1).symm : (d3 x0 x1) = (d2 (d3 (d3 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e208 x2 x1 x0).symm) : (d2 (d3 (d3 x0 x1) x1) x1) = (d2 (d3 (d3 x2 x1) x1) x1))).trans ((e82 (d3 x2 x1) x1) : (d2 (d3 (d3 x2 x1) x1) x1) = (d3 x2 x1)))
  have e273 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e82 x0 x0).symm : x0 = (d2 (d3 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e267 x1 x0 x0).symm) : (d2 (d3 x0 x0) x0) = (d2 (d3 x1 x0) x0))).trans ((e82 x1 x0) : (d2 (d3 x1 x0) x0) = x1))
  intro ua ub
  exact (e273 ua ua).symm.trans (e273 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x1) (op (op x1 (op x1 (op x3 x0))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
