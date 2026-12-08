import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 (op x2 (op x3 x0)))) x0) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 (op x2 (op x3 x0)))) x0) x1) (op x1 x1)) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x0 (op x1 (op x2 x3)))) x3) x0) (op x0 x0)) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 (op x0 (op x1 (op x2 x3)))) x3) x0) (op x0 x0)) = x3)
  have e3 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x0 (op x1 (op x2 (op x4 (op x0 x0)))))) (op x4 (op x0 x0))) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x0 (op x1 (op x2 h)))) h) x0), (e2 x0 x1 x2 h)⟩) (op (op (op x0 (op x0 (op x1 (op x2 (op x4 (op x0 x0)))))) (op x4 (op x0 x0))) x0) x4 (e2 x0 x1 x2 (op x4 (op x0 x0)))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 (op x0 (op x0 x0)))) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x1 (op x0 (op x0 x0)))) x0) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e4 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x1 (op x0 (op x0 x0)))) x0) x1) (op x1 x1))).trans ((e2 x1 x0 x0 x0) : (op (op (op (op x1 (op x1 (op x0 (op x0 x0)))) x0) x1) (op x1 x1)) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e4 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))))) (op x0 (op x1 x1))) x1)).trans ((e3 x1 (op x0 (op x1 x1)) (op x0 (op x1 x1)) x0) : (op (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))))) (op x0 (op x1 x1))) x1) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 h)) x2) x0) (op x0 x0))) (e2 x2 x0 x0 x1).symm) : (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = (op (op (op (op x0 (op x0 (op (op (op (op x2 (op x2 (op x0 (op x0 x1)))) x1) x2) (op x2 x2)))) x2) x0) (op x0 x0))).trans ((e2 x0 (op (op (op x2 (op x2 (op x0 (op x0 x1)))) x1) x2) x2 x2) : (op (op (op (op x0 (op x0 (op (op (op (op x2 (op x2 (op x0 (op x0 x1)))) x1) x2) (op x2 x2)))) x2) x0) (op x0 x0)) = x2))
  obtain ⟨d3, e26⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e26 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e39 : ∀ (x0 x1 : M), (d1 (op x0 (d3 x1 x1)) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) (op x1 x1))) (e27 x1 x1).symm) : (d1 (op x0 (d3 x1 x1)) (op x1 x1)) = (d1 (op x0 (op (op x1 x1) (op x1 x1))) (op x1 x1))).trans ((e7 x0 (op x1 x1)) : (d1 (op x0 (op (op x1 x1) (op x1 x1))) (op x1 x1)) = x0))
  have e63 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 (op x0 x1)) x2) x0) = x2 := fun x0 x1 x2 => (((e27 (op (op x0 (op x0 x1)) x2) x0).symm : (d3 (op (op x0 (op x0 x1)) x2) x0) = (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0))).trans ((e15 x0 x1 x2) : (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = x2))
  have e64 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d3 x3 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) h), (e63 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d3 x3 x0)) x3 (e63 x0 x1 (d3 x3 x0))
  obtain ⟨d4, e65⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e67 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e65 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op x1 (op x1 x0)) x0) x1)).trans ((e63 x1 x0 x0) : (d3 (op (op x1 (op x1 x0)) x0) x1) = x0))
  have e68 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e65 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op x1 (op x1 (d3 x0 x1))) (d3 x0 x1))).trans ((e64 x1 (d3 x0 x1) x0) : (op (op x1 (op x1 (d3 x0 x1))) (d3 x0 x1)) = x0))
  have e69 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d3 x2 x0)) = x2 := fun x0 x1 x2 => ((e64 x0 x1 x2) : (op (op x0 (op x0 x1)) (d3 x2 x0)) = x2)
  have e70 : ∀ (x0 x1 x2 : M), (d3 (op (op (d1 x0 x1) x0) x2) (d1 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op (op (d1 x0 x1) h) x2) (d1 x0 x1))) (e6 x0 x1).symm) : (d3 (op (op (d1 x0 x1) x0) x2) (d1 x0 x1)) = (d3 (op (op (d1 x0 x1) (op (d1 x0 x1) (op x1 x1))) x2) (d1 x0 x1))).trans ((e63 (d1 x0 x1) (op x1 x1) x2) : (d3 (op (op (d1 x0 x1) (op (d1 x0 x1) (op x1 x1))) x2) (d1 x0 x1)) = x2))
  have e83 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d4 x2 x0) := fun x0 x1 x2 => (((e68 (op (op x0 (op x0 x1)) x2) x0).symm : (op (op x0 (op x0 x1)) x2) = (d4 (d3 (op (op x0 (op x0 x1)) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e63 x0 x1 x2)) : (d4 (d3 (op (op x0 (op x0 x1)) x2) x0) x0) = (d4 x2 x0)))
  have e103 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d1 x0 (op x0 x0)) := fun x0 x1 => (((e39 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) (d3 x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e69 x0 x1 x0)) : (d1 (op (op x0 (op x0 x1)) (d3 x0 x0)) (op x0 x0)) = (d1 x0 (op x0 x0))))
  have e118 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d1 (d4 (op x2 x2) x0) x2) := fun x0 x1 x2 => (((e7 (op x0 (op x0 x1)) x2).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) (op x2 x2)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e83 x0 x1 (op x2 x2))) : (d1 (op (op x0 (op x0 x1)) (op x2 x2)) x2) = (d1 (d4 (op x2 x2) x0) x2)))
  have e140 : ∀ (x0 x1 : M), (op (d1 x0 (op x0 x0)) x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e103 x0 x0).symm) : (op (d1 x0 (op x0 x0)) x1) = (op (op x0 (op x0 x0)) x1)).trans ((e83 x0 x0 x1) : (op (op x0 (op x0 x0)) x1) = (d4 x1 x0)))
  obtain ⟨d5, e173⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (op (op (d1 x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (d1 x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e174 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1) x0) x2) = (d5 x2 x0 x1) := fun x0 x1 x2 => ((e173 x2 x0 x1).symm : (op (op (d1 x0 x1) x0) x2) = (d5 x2 x0 x1))
  have e175 : ∀ (x0 x1 x2 : M), (d3 (d5 x0 x1 x2) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (d1 x1 x2))) (e173 x0 x1 x2)) : (d3 (d5 x0 x1 x2) (d1 x1 x2)) = (d3 (op (op (d1 x1 x2) x1) x0) (d1 x1 x2))).trans ((e70 x1 x2 x0) : (d3 (op (op (d1 x1 x2) x1) x0) (d1 x1 x2)) = x0))
  have e191 : ∀ (x0 x1 x2 : M), (d4 x0 (d1 x1 x2)) = (d5 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (d1 x1 x2))) (e175 x0 x1 x2).symm) : (d4 x0 (d1 x1 x2)) = (d4 (d3 (d5 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2))).trans ((e68 (d5 x0 x1 x2) (d1 x1 x2)) : (d4 (d3 (d5 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2)) = (d5 x0 x1 x2)))
  have e218 : ∀ (x0 x1 : M), (d5 x0 x1 (op x1 x1)) = (op (d4 x1 x1) x0) := fun x0 x1 => ((((e174 x1 (op x1 x1) x0).symm : (d5 x0 x1 (op x1 x1)) = (op (op (d1 x1 (op x1 x1)) x1) x0)).trans ((congrArg (fun (h : M) => (op (op h x1) x0)) (e103 x1 x0).symm) : (op (op (d1 x1 (op x1 x1)) x1) x0) = (op (op (op x1 (op x1 x0)) x1) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e83 x1 x0 x1)) : (op (op (op x1 (op x1 x0)) x1) x0) = (op (d4 x1 x1) x0)))
  have e402 : ∀ (x0 x1 : M), (d4 (d4 x0 x1) x1) = (d4 x1 x1) := fun x0 x1 => (((((((congrArg (fun (h : M) => (d4 h x1)) (e140 x1 x0).symm) : (d4 (d4 x0 x1) x1) = (d4 (op (d1 x1 (op x1 x1)) x0) x1)).trans ((e140 x1 (op (d1 x1 (op x1 x1)) x0)).symm : (d4 (op (d1 x1 (op x1 x1)) x0) x1) = (op (d1 x1 (op x1 x1)) (op (d1 x1 (op x1 x1)) x0)))).trans ((e118 (d1 x1 (op x1 x1)) x0 x0) : (op (d1 x1 (op x1 x1)) (op (d1 x1 (op x1 x1)) x0)) = (d1 (d4 (op x0 x0) (d1 x1 (op x1 x1))) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e191 (op x0 x0) x1 (op x1 x1))) : (d1 (d4 (op x0 x0) (d1 x1 (op x1 x1))) x0) = (d1 (d5 (op x0 x0) x1 (op x1 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e218 (op x0 x0) x1)) : (d1 (d5 (op x0 x0) x1 (op x1 x1)) x0) = (d1 (op (d4 x1 x1) (op x0 x0)) x0))).trans ((e7 (d4 x1 x1) x0) : (d1 (op (d4 x1 x1) (op x0 x0)) x0) = (d4 x1 x1)))
  have e413 : ∀ (x0 x1 : M), (d4 x0 x1) = x1 := fun x0 x1 => ((((e67 (d4 x0 x1) x1).symm : (d4 x0 x1) = (d3 (d4 (d4 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e402 x0 x1)) : (d3 (d4 (d4 x0 x1) x1) x1) = (d3 (d4 x1 x1) x1))).trans ((e67 x1 x1) : (d3 (d4 x1 x1) x1) = x1))
  have e420 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0)) (e413 x1 x0).symm) : (d3 x0 x0) = (d3 (d4 x1 x0) x0)).trans ((e67 x1 x0) : (d3 (d4 x1 x0) x0) = x1))
  intro ua ub
  exact (e420 ua ua).symm.trans (e420 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x1 (op x2 (op x3 x0)))) x0) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
