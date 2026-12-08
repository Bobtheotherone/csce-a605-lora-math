import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 (op x0 x3)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 (op x0 x3)))) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x0) (op (op x0 (op x0 (op x1 (op x2 x3)))) x2)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x0) (op (op x0 (op x0 (op x1 (op x2 x3)))) x2)) x0) = x2)
  have e3 : ∀ (x0 x1 x3 x4 : M), (op (op x0 x0) (op (op x0 (op x0 (op x1 (op (op x4 x0) x3)))) (op x4 x0))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x0) (op (op x0 (op x0 (op x1 (op h x3)))) h)), (e2 x0 x1 h x3)⟩) (op (op x0 x0) (op (op x0 (op x0 (op x1 (op (op x4 x0) x3)))) (op x4 x0))) x4 (e2 x0 x1 (op x4 x0) x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 x1) (op (op x1 (op x1 (op x0 (op x0 x0)))) x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op (op x1 (op x1 (op x0 (op x0 x0)))) x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 x1) (op (op x1 (op x1 (op x0 (op x0 x0)))) x0)) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op x1 x1) (op (op x1 (op x1 (op x0 (op x0 x0)))) x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 x1) (op (op x1 (op x1 (op (op x0 x1) (op (op x0 x1) (op x0 x1))))) (op x0 x1)))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 x1) (op (op x1 (op x1 (op (op x0 x1) (op (op x0 x1) (op x0 x1))))) (op x0 x1))) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op (op x0 (op x0 h)) x2)) x0)) (e2 (op x2 x0) x0 x1 x0).symm) : (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0) = (op (op (op x0 x0) (op (op x0 (op x0 (op (op (op (op x2 x0) (op x2 x0)) (op (op (op x2 x0) (op (op x2 x0) (op x0 (op x1 x0)))) x1)) (op x2 x0)))) x2)) x0)).trans ((e2 x0 (op (op (op x2 x0) (op x2 x0)) (op (op (op x2 x0) (op (op x2 x0) (op x0 (op x1 x0)))) x1)) x2 x0) : (op (op (op x0 x0) (op (op x0 (op x0 (op (op (op (op x2 x0) (op x2 x0)) (op (op (op x2 x0) (op (op x2 x0) (op x0 (op x1 x0)))) x1)) (op x2 x0)))) x2)) x0) = x2))
  obtain ⟨d3, e27⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 x1) x0) x1), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = (d3 x1 x0) := fun x0 x1 => ((e27 x1 x0).symm : (op (op (op x0 x0) x1) x0) = (d3 x1 x0))
  have e34 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d1 (d3 x1 x0) x0) := fun x0 x1 => (((e7 (op (op x0 x0) x1) x0).symm : (op (op x0 x0) x1) = (d1 (op (op (op x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e28 x0 x1)) : (d1 (op (op (op x0 x0) x1) x0) x0) = (d1 (d3 x1 x0) x0)))
  have e52 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 (op x0 x1)) x2) x0) = x2 := fun x0 x1 x2 => ((((e6 (d3 (op (op x0 (op x0 x1)) x2) x0) x0).symm : (d3 (op (op x0 (op x0 x1)) x2) x0) = (op (d1 (d3 (op (op x0 (op x0 x1)) x2) x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e34 x0 (op (op x0 (op x0 x1)) x2)).symm) : (op (d1 (d3 (op (op x0 (op x0 x1)) x2) x0) x0) x0) = (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0))).trans ((e15 x0 x1 x2) : (op (op (op x0 x0) (op (op x0 (op x0 x1)) x2)) x0) = x2))
  have e53 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d3 x3 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) h), (e52 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d3 x3 x0)) x3 (e52 x0 x1 (d3 x3 x0))
  obtain ⟨d4, e54⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e55 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) x1) = (d4 x1 x0) := fun x0 x1 => ((e54 x1 x0).symm : (op (op x0 (op x0 x1)) x1) = (d4 x1 x0))
  have e56 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e54 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op x1 (op x1 x0)) x0) x1)).trans ((e52 x1 x0 x0) : (d3 (op (op x1 (op x1 x0)) x0) x1) = x0))
  have e57 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e54 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op x1 (op x1 (d3 x0 x1))) (d3 x0 x1))).trans ((e53 x1 (d3 x0 x1) x0) : (op (op x1 (op x1 (d3 x0 x1))) (d3 x0 x1)) = x0))
  have e68 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d4 x2 x0) := fun x0 x1 x2 => (((e57 (op (op x0 (op x0 x1)) x2) x0).symm : (op (op x0 (op x0 x1)) x2) = (d4 (d3 (op (op x0 (op x0 x1)) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e52 x0 x1 x2)) : (d4 (d3 (op (op x0 (op x0 x1)) x2) x0) x0) = (d4 x2 x0)))
  have e70 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d1 (d4 x1 x0) x1) := fun x0 x1 => (((e7 (op x0 (op x0 x1)) x1).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e55 x0 x1)) : (d1 (op (op x0 (op x0 x1)) x1) x1) = (d1 (d4 x1 x0) x1)))
  have e96 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d1 (d4 x2 x0) x2) := fun x0 x1 x2 => (((e7 (op x0 (op x0 x1)) x2).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e68 x0 x1 x2)) : (d1 (op (op x0 (op x0 x1)) x2) x2) = (d1 (d4 x2 x0) x2)))
  have e126 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => (((e70 x0 x1) : (op x0 (op x0 x1)) = (d1 (d4 x1 x0) x1)).trans ((e96 x0 x2 x1).symm : (d1 (d4 x1 x0) x1) = (op x0 (op x0 x2))))
  have e169 : ∀ (x0 x1 x2 : M), (d4 (d4 x0 x1) x1) = (d4 (d4 x2 x1) x1) := fun x0 x1 x2 => ((((((congrArg (fun (h : M) => (d4 h x1)) (e68 x1 x0 x0).symm) : (d4 (d4 x0 x1) x1) = (d4 (op (op x1 (op x1 x0)) x0) x1)).trans ((e68 x1 x0 (op (op x1 (op x1 x0)) x0)).symm : (d4 (op (op x1 (op x1 x0)) x0) x1) = (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x0)))).trans ((e126 (op x1 (op x1 x0)) x0 x2) : (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x0)) = (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x2)))).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 x0)) h)) (e68 x1 x0 x2)) : (op (op x1 (op x1 x0)) (op (op x1 (op x1 x0)) x2)) = (op (op x1 (op x1 x0)) (d4 x2 x1)))).trans ((e68 x1 x0 (d4 x2 x1)) : (op (op x1 (op x1 x0)) (d4 x2 x1)) = (d4 (d4 x2 x1) x1)))
  have e186 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = (d4 x2 x1) := fun x0 x1 x2 => ((((e56 (d4 x0 x1) x1).symm : (d4 x0 x1) = (d3 (d4 (d4 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e169 x2 x1 x0).symm) : (d3 (d4 (d4 x0 x1) x1) x1) = (d3 (d4 (d4 x2 x1) x1) x1))).trans ((e56 (d4 x2 x1) x1) : (d3 (d4 (d4 x2 x1) x1) x1) = (d4 x2 x1)))
  have e193 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e56 x0 x0).symm : x0 = (d3 (d4 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e186 x1 x0 x0).symm) : (d3 (d4 x0 x0) x0) = (d3 (d4 x1 x0) x0))).trans ((e56 x1 x0) : (d3 (d4 x1 x0) x0) = x1))
  intro ua ub
  exact (e193 ua ua).symm.trans (e193 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x1) (op (op x1 (op x1 (op x2 (op x0 x3)))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
