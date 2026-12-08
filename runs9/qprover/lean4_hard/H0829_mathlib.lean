import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 (op x2 (op x0 x0)))) x0) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 (op x2 (op x0 x0)))) x0) x1) (op x1 x1)) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 (op x1 (op x2 x2)))) x2) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op x0 (op x0 (op x1 (op x2 x2)))) x2) x0) (op x0 x0)) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op (op (op x0 (op x0 (op x1 (op (op x3 (op x0 x0)) (op x3 (op x0 x0)))))) (op x3 (op x0 x0))) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op (op x0 (op x0 (op x1 (op h h)))) h) x0), (e2 x0 x1 h)⟩) (op (op (op x0 (op x0 (op x1 (op (op x3 (op x0 x0)) (op x3 (op x0 x0)))))) (op x3 (op x0 x0))) x0) x3 (e2 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 (op x0 (op x0 x0)))) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 (op x1 (op x0 (op x0 x0)))) x0) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e4 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op (op x1 (op x1 (op x0 (op x0 x0)))) x0) x1) (op x1 x1))).trans ((e2 x1 x0 x0) : (op (op (op (op x1 (op x1 (op x0 (op x0 x0)))) x0) x1) (op x1 x1)) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e4 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))))) (op x0 (op x1 x1))) x1)).trans ((e3 x1 (op x0 (op x1 x1)) x0) : (op (op (op x1 (op x1 (op (op x0 (op x1 x1)) (op (op x0 (op x1 x1)) (op x0 (op x1 x1)))))) (op x0 (op x1 x1))) x1) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x0 h)) x2) x0) (op x0 x0))) (e2 x2 x0 x1).symm) : (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = (op (op (op (op x0 (op x0 (op (op (op (op x2 (op x2 (op x0 (op x1 x1)))) x1) x2) (op x2 x2)))) x2) x0) (op x0 x0))).trans ((e2 x0 (op (op (op x2 (op x2 (op x0 (op x1 x1)))) x1) x2) x2) : (op (op (op (op x0 (op x0 (op (op (op (op x2 (op x2 (op x0 (op x1 x1)))) x1) x2) (op x2 x2)))) x2) x0) (op x0 x0)) = x2))
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e25 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d3 x0 x1))
  have e38 : ∀ (x0 x1 : M), (d1 (op x0 (d3 x1 x1)) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) (op x1 x1))) (e26 x1 x1).symm) : (d1 (op x0 (d3 x1 x1)) (op x1 x1)) = (d1 (op x0 (op (op x1 x1) (op x1 x1))) (op x1 x1))).trans ((e7 x0 (op x1 x1)) : (d1 (op x0 (op (op x1 x1) (op x1 x1))) (op x1 x1)) = x0))
  have e62 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 (op x0 x1)) x2) x0) = x2 := fun x0 x1 x2 => (((e26 (op (op x0 (op x0 x1)) x2) x0).symm : (d3 (op (op x0 (op x0 x1)) x2) x0) = (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0))).trans ((e15 x0 x1 x2) : (op (op (op (op x0 (op x0 x1)) x2) x0) (op x0 x0)) = x2))
  have e63 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d3 x3 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) h), (e62 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d3 x3 x0)) x3 (e62 x0 x1 (d3 x3 x0))
  obtain ⟨d4, e64⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 (op x1 x0)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) x0), fun x0 x1 => rfl⟩
  have e66 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e64 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op x1 (op x1 x0)) x0) x1)).trans ((e62 x1 x0 x0) : (d3 (op (op x1 (op x1 x0)) x0) x1) = x0))
  have e67 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e64 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op x1 (op x1 (d3 x0 x1))) (d3 x0 x1))).trans ((e63 x1 (d3 x0 x1) x0) : (op (op x1 (op x1 (d3 x0 x1))) (d3 x0 x1)) = x0))
  have e68 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d3 x2 x0)) = x2 := fun x0 x1 x2 => ((e63 x0 x1 x2) : (op (op x0 (op x0 x1)) (d3 x2 x0)) = x2)
  have e69 : ∀ (x0 x1 x2 : M), (d3 (op (op (d1 x0 x1) x0) x2) (d1 x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (op (op (d1 x0 x1) h) x2) (d1 x0 x1))) (e6 x0 x1).symm) : (d3 (op (op (d1 x0 x1) x0) x2) (d1 x0 x1)) = (d3 (op (op (d1 x0 x1) (op (d1 x0 x1) (op x1 x1))) x2) (d1 x0 x1))).trans ((e62 (d1 x0 x1) (op x1 x1) x2) : (d3 (op (op (d1 x0 x1) (op (d1 x0 x1) (op x1 x1))) x2) (d1 x0 x1)) = x2))
  have e82 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d4 x2 x0) := fun x0 x1 x2 => (((e67 (op (op x0 (op x0 x1)) x2) x0).symm : (op (op x0 (op x0 x1)) x2) = (d4 (d3 (op (op x0 (op x0 x1)) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e62 x0 x1 x2)) : (d4 (d3 (op (op x0 (op x0 x1)) x2) x0) x0) = (d4 x2 x0)))
  have e102 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (d1 x0 (op x0 x0)) := fun x0 x1 => (((e38 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) (d3 x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e68 x0 x1 x0)) : (d1 (op (op x0 (op x0 x1)) (d3 x0 x0)) (op x0 x0)) = (d1 x0 (op x0 x0))))
  have e117 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d1 (d4 (op x2 x2) x0) x2) := fun x0 x1 x2 => (((e7 (op x0 (op x0 x1)) x2).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) (op x2 x2)) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e82 x0 x1 (op x2 x2))) : (d1 (op (op x0 (op x0 x1)) (op x2 x2)) x2) = (d1 (d4 (op x2 x2) x0) x2)))
  have e139 : ∀ (x0 x1 : M), (op (d1 x0 (op x0 x0)) x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e102 x0 x0).symm) : (op (d1 x0 (op x0 x0)) x1) = (op (op x0 (op x0 x0)) x1)).trans ((e82 x0 x0 x1) : (op (op x0 (op x0 x0)) x1) = (d4 x1 x0)))
  obtain ⟨d5, e172⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (op (op (d1 x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (d1 x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e173 : ∀ (x0 x1 x2 : M), (op (op (d1 x0 x1) x0) x2) = (d5 x2 x0 x1) := fun x0 x1 x2 => ((e172 x2 x0 x1).symm : (op (op (d1 x0 x1) x0) x2) = (d5 x2 x0 x1))
  have e174 : ∀ (x0 x1 x2 : M), (d3 (d5 x0 x1 x2) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h (d1 x1 x2))) (e172 x0 x1 x2)) : (d3 (d5 x0 x1 x2) (d1 x1 x2)) = (d3 (op (op (d1 x1 x2) x1) x0) (d1 x1 x2))).trans ((e69 x1 x2 x0) : (d3 (op (op (d1 x1 x2) x1) x0) (d1 x1 x2)) = x0))
  have e190 : ∀ (x0 x1 x2 : M), (d4 x0 (d1 x1 x2)) = (d5 x0 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (d1 x1 x2))) (e174 x0 x1 x2).symm) : (d4 x0 (d1 x1 x2)) = (d4 (d3 (d5 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2))).trans ((e67 (d5 x0 x1 x2) (d1 x1 x2)) : (d4 (d3 (d5 x0 x1 x2) (d1 x1 x2)) (d1 x1 x2)) = (d5 x0 x1 x2)))
  have e217 : ∀ (x0 x1 : M), (d5 x0 x1 (op x1 x1)) = (op (d4 x1 x1) x0) := fun x0 x1 => ((((e173 x1 (op x1 x1) x0).symm : (d5 x0 x1 (op x1 x1)) = (op (op (d1 x1 (op x1 x1)) x1) x0)).trans ((congrArg (fun (h : M) => (op (op h x1) x0)) (e102 x1 x0).symm) : (op (op (d1 x1 (op x1 x1)) x1) x0) = (op (op (op x1 (op x1 x0)) x1) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e82 x1 x0 x1)) : (op (op (op x1 (op x1 x0)) x1) x0) = (op (d4 x1 x1) x0)))
  have e401 : ∀ (x0 x1 : M), (d4 (d4 x0 x1) x1) = (d4 x1 x1) := fun x0 x1 => (((((((congrArg (fun (h : M) => (d4 h x1)) (e139 x1 x0).symm) : (d4 (d4 x0 x1) x1) = (d4 (op (d1 x1 (op x1 x1)) x0) x1)).trans ((e139 x1 (op (d1 x1 (op x1 x1)) x0)).symm : (d4 (op (d1 x1 (op x1 x1)) x0) x1) = (op (d1 x1 (op x1 x1)) (op (d1 x1 (op x1 x1)) x0)))).trans ((e117 (d1 x1 (op x1 x1)) x0 x0) : (op (d1 x1 (op x1 x1)) (op (d1 x1 (op x1 x1)) x0)) = (d1 (d4 (op x0 x0) (d1 x1 (op x1 x1))) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e190 (op x0 x0) x1 (op x1 x1))) : (d1 (d4 (op x0 x0) (d1 x1 (op x1 x1))) x0) = (d1 (d5 (op x0 x0) x1 (op x1 x1)) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e217 (op x0 x0) x1)) : (d1 (d5 (op x0 x0) x1 (op x1 x1)) x0) = (d1 (op (d4 x1 x1) (op x0 x0)) x0))).trans ((e7 (d4 x1 x1) x0) : (d1 (op (d4 x1 x1) (op x0 x0)) x0) = (d4 x1 x1)))
  have e412 : ∀ (x0 x1 : M), (d4 x0 x1) = x1 := fun x0 x1 => ((((e66 (d4 x0 x1) x1).symm : (d4 x0 x1) = (d3 (d4 (d4 x0 x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e401 x0 x1)) : (d3 (d4 (d4 x0 x1) x1) x1) = (d3 (d4 x1 x1) x1))).trans ((e66 x1 x1) : (d3 (d4 x1 x1) x1) = x1))
  have e419 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0)) (e412 x1 x0).symm) : (d3 x0 x0) = (d3 (d4 x1 x0) x0)).trans ((e66 x1 x0) : (d3 (d4 x1 x0) x0) = x1))
  intro ua ub
  exact (e419 ua ua).symm.trans (e419 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 (op x2 (op x0 x0)))) x0) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
