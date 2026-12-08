import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 (op x3 x0)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 (op x3 x0)))) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x0) (op (op x0 (op x0 (op x1 (op x2 x3)))) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 x0) (op (op x0 (op x0 (op x1 (op x2 x3)))) x3)) x0) = x3)
  have e3 : ∀ (x0 x1 x2 x4 : M), (op (op x0 x0) (op (op x0 (op x0 (op x1 (op x2 (op x4 x0))))) (op x4 x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op (op x0 (op x0 (op x1 (op x2 h)))) h)), (e2 x0 x1 x2 h)⟩) (op (op x0 x0) (op (op x0 (op x0 (op x1 (op x2 (op x4 x0))))) (op x4 x0))) x4 (e2 x0 x1 x2 (op x4 x0))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op (op x1 (op x1 (op x0 (op x0 x0)))) x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op (op x1 (op x1 (op x0 (op x0 x0)))) x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 x1) (op (op x1 (op x1 (op x0 (op x0 x0)))) x0)) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op x1 x1) (op (op x1 (op x1 (op x0 (op x0 x0)))) x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 x1) (op (op x1 (op x1 (op (op x0 x1) (op (op x0 x1) (op x0 x1))))) (op x0 x1)))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 x1) (op (op x1 (op x1 (op (op x0 x1) (op (op x0 x1) (op x0 x1))))) (op x0 x1))) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op (op x0 (op x0 h)) x2)) x0)) (e2 (op x0 x2) x0 x0 x1).symm) : (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0) = (op (op (op x0 x0) (op (op x0 (op x0 (op (op (op (op x0 x2) (op x0 x2)) (op (op (op x0 x2) (op (op x0 x2) (op x0 (op x0 x1)))) x1)) (op x0 x2)))) x2)) x0)).trans ((e2 x0 (op (op (op x0 x2) (op x0 x2)) (op (op (op x0 x2) (op (op x0 x2) (op x0 (op x0 x1)))) x1)) x0 x2) : (op (op (op x0 x0) (op (op x0 (op x0 (op (op (op (op x0 x2) (op x0 x2)) (op (op (op x0 x2) (op (op x0 x2) (op x0 (op x0 x1)))) x1)) (op x0 x2)))) x2)) x0) = x2))
  obtain ⟨d3, e26⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 x1) x0) x1), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = (d3 x1 x0) := fun x0 x1 => ((e26 x1 x0).symm : (op (op (op x0 x0) x1) x0) = (d3 x1 x0))
  have e33 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 (d3 x1 x0) x0) := fun x0 x1 => (((e7 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d1 (op (op (op x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e27 x0 x1)) : (d1 (op (op (op x0 x0) x1) x0) x0) = (d1 (d3 x1 x0) x0)))
  have e51 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 (op x0 x1)) x2) x0) = x2 := fun x0 x1 x2 => ((((e6 (d3 (op (op x0 (op x0 x1)) x2) x0) x0).symm : (d3 (op (op x0 (op x0 x1)) x2) x0) = (op (d1 (d3 (op (op x0 (op x0 x1)) x2) x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e33 x0 (op (op x0 (op x0 x1)) x2)).symm) : (op (d1 (d3 (op (op x0 (op x0 x1)) x2) x0) x0) x0) = (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0))).trans ((e15 x0 x1 x2) : (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0) = x2))
  have e52 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d3 x3 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) h), (e51 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d3 x3 x0)) x3 (e51 x0 x1 (d3 x3 x0))
  obtain ⟨d4, e53⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x1) = (d4 x1 x0) := fun x0 x1 => ((e53 x1 x0).symm : (op (op x0 (op x0 x1)) x1) = (d4 x1 x0))
  have e55 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e53 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op x1 (op x1 x0)) x0) x1)).trans ((e51 x1 x0 x0) : (d3 (op (op x1 (op x1 x0)) x0) x1) = x0))
  have e56 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e53 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op x1 (op x1 (d3 x0 x1))) (d3 x0 x1))).trans ((e52 x1 (d3 x0 x1) x0) : (op (op x1 (op x1 (d3 x0 x1))) (d3 x0 x1)) = x0))
  have e67 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d4 x2 x0) := fun x0 x1 x2 => (((e56 (op (op x0 (op x0 x1)) x2) x0).symm : (op (op x0 (op x0 x1)) x2) = (d4 (d3 (op (op x0 (op x0 x1)) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e51 x0 x1 x2)) : (d4 (d3 (op (op x0 (op x0 x1)) x2) x0) x0) = (d4 x2 x0)))
  have e69 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d1 (d4 x1 x0) x1) := fun x0 x1 => (((e7 (op x0 (op x0 x1)) x1).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e54 x0 x1)) : (d1 (op (op x0 (op x0 x1)) x1) x1) = (d1 (d4 x1 x0) x1)))
  have e95 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d1 (d4 x2 x0) x2) := fun x0 x1 x2 => (((e7 (op x0 (op x0 x1)) x2).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e67 x0 x1 x2)) : (d1 (op (op x0 (op x0 x1)) x2) x2) = (d1 (d4 x2 x0) x2)))
  have e125 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => (((e69 x0 x1) : (op x0 (op x0 x1)) = (d1 (d4 x1 x0) x1)).trans ((e95 x0 x2 x1).symm : (d1 (d4 x1 x0) x1) = (op x0 (op x0 x2))))
  have e168 : ∀ (x0 x1 x2 : M), (d4 (d4 x0 x1) x1) = (d4 (d4 x2 x1) x1) := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d4 h x1)) (e67 x1 x0 x0).symm) : (d4 (d4 x0 x1) x1) = (d4 (op (op x1 (op x1 x0)) x0) x1)).trans ((e67 x1 x0 (op (op x1 (op x1 x0)) x0)).symm : (d4 (op (op x1 (op x1 x0)) x0) x1) = (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x0)))).trans ((e125 (op x1 (op x1 x0)) x0 x2) : (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x0)) = (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x2)))).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 x0)) h)) (e67 x1 x0 x2)) : (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x2)) = (op (op x1 (op x1 x0)) (d4 x2 x1)))).trans ((e67 x1 x0 (d4 x2 x1)) : (op (op x1 (op x1 x0)) (d4 x2 x1)) = (d4 (d4 x2 x1) x1)))
  have e185 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = (d4 x2 x1) := fun x0 x1 x2 => ((((e55 (d4 x0 x1) x1).symm : (d4 x0 x1) = (d3 (d4 (d4 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e168 x2 x1 x0).symm) : (d3 (d4 (d4 x0 x1) x1) x1) = (d3 (d4 (d4 x2 x1) x1) x1))).trans ((e55 (d4 x2 x1) x1) : (d3 (d4 (d4 x2 x1) x1) x1) = (d4 x2 x1)))
  have e192 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e55 x0 x0).symm : x0 = (d3 (d4 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e185 x1 x0 x0).symm) : (d3 (d4 x0 x0) x0) = (d3 (d4 x1 x0) x0))).trans ((e55 x1 x0) : (d3 (d4 x1 x0) x0) = x1))
  intro ua ub
  exact (e192 ua ua).symm.trans (e192 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 (op x3 x0)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
