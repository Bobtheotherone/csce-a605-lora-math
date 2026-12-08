import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x0 x2) x3)) x1) x0) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x0 x2) x3)) x1) x0) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op (op x1 x2) x3)) x0) x1) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 (op (op x1 x2) x3)) x0) x1) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op (op (op x4 x0) x2) x3)) x0) (op x4 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op (op h x2) x3)) x0) h), (e2 x0 h x2 x3)⟩) (op (op (op x0 (op (op (op x4 x0) x2) x3)) x0) (op x4 x0)) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op (op x0 x0) x0)) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 (op (op x0 x0) x0)) x1) x0), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op (op x0 (op (op x1 x1) x1)) x0) x1) = (d1 x1 x0) := fun x0 x1 => ((e4 x1 x0).symm : (op (op (op x0 (op (op x1 x1) x1)) x0) x1) = (d1 x1 x0))
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op (op x0 x0) x0)) x1) x0) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op (op x1 (op (op x0 x0) x0)) x1) x0) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1) (op x0 x1))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) x1) (op x0 x1)) = x0))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x2) x3)) x0) x1) = (d1 x1 x0) := fun x0 x1 x2 x3 => (((e7 (op (op (op x0 (op (op x1 x2) x3)) x0) x1) x0).symm : (op (op (op x0 (op (op x1 x2) x3)) x0) x1) = (d1 (op (op (op (op x0 (op (op x1 x2) x3)) x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e2 x0 x1 x2 x3)) : (d1 (op (op (op (op x0 (op (op x1 x2) x3)) x0) x1) x0) x0) = (d1 x1 x0)))
  have e19 : ∀ (x0 x1 : M), (op (op x0 (op (op x1 x1) x1)) x0) = (d1 (d1 x1 x0) x1) := fun x0 x1 => (((e7 (op (op x0 (op (op x1 x1) x1)) x0) x1).symm : (op (op x0 (op (op x1 x1) x1)) x0) = (d1 (op (op (op x0 (op (op x1 x1) x1)) x0) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e5 x0 x1)) : (d1 (op (op (op x0 (op (op x1 x1) x1)) x0) x1) x1) = (d1 (d1 x1 x0) x1)))
  have e36 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 x0 x1) x0) = (op (op x1 (op (op x0 x2) x3)) x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0)) (e15 x1 x0 x2 x3).symm) : (d1 (d1 x0 x1) x0) = (d1 (op (op (op x1 (op (op x0 x2) x3)) x1) x0) x0)).trans ((e7 (op (op x1 (op (op x0 x2) x3)) x1) x0) : (d1 (op (op (op x1 (op (op x0 x2) x3)) x1) x0) x0) = (op (op x1 (op (op x0 x2) x3)) x1)))
  have e41 : ∀ (x0 x1 : M), (op x0 (op (op x1 x1) x1)) = (d1 (d1 (d1 x1 x0) x1) x0) := fun x0 x1 => (((e7 (op x0 (op (op x1 x1) x1)) x0).symm : (op x0 (op (op x1 x1) x1)) = (d1 (op (op x0 (op (op x1 x1) x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e19 x0 x1)) : (d1 (op (op x0 (op (op x1 x1) x1)) x0) x0) = (d1 (d1 (d1 x1 x0) x1) x0)))
  have e57 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x0) = (op (op x1 (d1 (d1 x2 x0) x2)) x1) := fun x0 x1 x2 => (((e36 x0 x1 (op (op x2 x2) x2) x0) : (d1 (d1 x0 x1) x0) = (op (op x1 (op (op x0 (op (op x2 x2) x2)) x0)) x1)).trans ((congrArg (fun (h : M) => (op (op x1 h) x1)) (e19 x0 x2)) : (op (op x1 (op (op x0 (op (op x2 x2) x2)) x0)) x1) = (op (op x1 (d1 (d1 x2 x0) x2)) x1)))
  have e64 : ∀ (x0 x1 : M), (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op (op x0 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (op x0 x0) x0))) (e41 x1 x0).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op (op x0 x0) x0)) = (d1 (op x1 (op (op x0 x0) x0)) (op (op x0 x0) x0))).trans ((e7 x1 (op (op x0 x0) x0)) : (d1 (op x1 (op (op x0 x0) x0)) (op (op x0 x0) x0)) = x1))
  have e135 : ∀ (x0 x2 : M), (d1 (d1 (d1 x0 (d1 x2 (op (op x0 x0) x0))) x0) (d1 x2 (op (op x0 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 h (op (op x0 x0) x0))) (fun (h : M) => ⟨(d1 (d1 (d1 x0 h) x0) h), (e64 x0 h)⟩) (d1 (d1 (d1 x0 (d1 x2 (op (op x0 x0) x0))) x0) (d1 x2 (op (op x0 x0) x0))) x2 (e64 x0 (d1 x2 (op (op x0 x0) x0)))
  obtain ⟨d2, e136⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 (d1 x1 x0) x1) x0) := ⟨fun x0 x1 => (d1 (d1 (d1 x1 x0) x1) x0), fun x0 x1 => rfl⟩
  have e137 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e136 x1 x0).symm : (d1 (d1 (d1 x0 x1) x0) x1) = (d2 x1 x0))
  have e139 : ∀ (x0 x1 : M), (d2 (d1 x0 (op (op x1 x1) x1)) x1) = x0 := fun x0 x1 => (((e136 (d1 x0 (op (op x1 x1) x1)) x1) : (d2 (d1 x0 (op (op x1 x1) x1)) x1) = (d1 (d1 (d1 x1 (d1 x0 (op (op x1 x1) x1))) x1) (d1 x0 (op (op x1 x1) x1)))).trans ((e135 x1 x0) : (d1 (d1 (d1 x1 (d1 x0 (op (op x1 x1) x1))) x1) (d1 x0 (op (op x1 x1) x1))) = x0))
  have e167 : ∀ (x1 x2 : M), (d1 (d2 x2 x1) (op (op x1 x1) x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d1 h (op (op x1 x1) x1)), (e139 h x1)⟩) (d1 (d2 x2 x1) (op (op x1 x1) x1)) x2 (e139 (d2 x2 x1) x1)
  obtain ⟨d3, e168⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 x0 (op (op x1 x1) x1)) := ⟨fun x0 x1 => (d1 x0 (op (op x1 x1) x1)), fun x0 x1 => rfl⟩
  have e171 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e168 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (d1 (d2 x0 x1) (op (op x1 x1) x1))).trans ((e167 x1 x0) : (d1 (d2 x0 x1) (op (op x1 x1) x1)) = x0))
  have e181 : ∀ (x0 x1 : M), (op (d2 x0 x1) x0) = (d1 (d1 x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e137 x1 x0).symm) : (op (d2 x0 x1) x0) = (op (d1 (d1 (d1 x1 x0) x1) x0) x0)).trans ((e6 (d1 (d1 x1 x0) x1) x0) : (op (d1 (d1 (d1 x1 x0) x1) x0) x0) = (d1 (d1 x1 x0) x1)))
  have e183 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 x2) x3)) = (d2 x0 x1) := fun x0 x1 x2 x3 => ((((e7 (op x0 (op (op x1 x2) x3)) x0).symm : (op x0 (op (op x1 x2) x3)) = (d1 (op (op x0 (op (op x1 x2) x3)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e36 x1 x0 x2 x3).symm) : (d1 (op (op x0 (op (op x1 x2) x3)) x0) x0) = (d1 (d1 (d1 x1 x0) x1) x0))).trans ((e137 x1 x0) : (d1 (d1 (d1 x1 x0) x1) x0) = (d2 x0 x1)))
  have e187 : ∀ (x0 x1 x2 : M), (op x0 (d1 (d1 x1 x2) x1)) = (d2 x0 x2) := fun x0 x1 x2 => ((((e7 (op x0 (d1 (d1 x1 x2) x1)) x0).symm : (op x0 (d1 (d1 x1 x2) x1)) = (d1 (op (op x0 (d1 (d1 x1 x2) x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e57 x2 x0 x1).symm) : (d1 (op (op x0 (d1 (d1 x1 x2) x1)) x0) x0) = (d1 (d1 (d1 x2 x0) x2) x0))).trans ((e137 x2 x0) : (d1 (d1 (d1 x2 x0) x2) x0) = (d2 x0 x2)))
  have e246 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (d2 x0 (d1 x1 x3)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op h x2))) (e6 x1 x3).symm) : (op x0 (op x1 x2)) = (op x0 (op (op (d1 x1 x3) x3) x2))).trans ((e183 x0 (d1 x1 x3) x3 x2) : (op x0 (op (op (d1 x1 x3) x3) x2)) = (d2 x0 (d1 x1 x3))))
  have e247 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 x0 x1) (op (op x1 x2) x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x2) x3))) (e183 x0 x1 x2 x3).symm) : (d1 (d2 x0 x1) (op (op x1 x2) x3)) = (d1 (op x0 (op (op x1 x2) x3)) (op (op x1 x2) x3))).trans ((e7 x0 (op (op x1 x2) x3)) : (d1 (op x0 (op (op x1 x2) x3)) (op (op x1 x2) x3)) = x0))
  have e259 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (d1 (d1 x1 x2) x1)) x2) = x0 := fun x0 x1 x2 => (((e187 (d1 x0 (d1 (d1 x1 x2) x1)) x1 x2).symm : (d2 (d1 x0 (d1 (d1 x1 x2) x1)) x2) = (op (d1 x0 (d1 (d1 x1 x2) x1)) (d1 (d1 x1 x2) x1))).trans ((e6 x0 (d1 (d1 x1 x2) x1)) : (op (d1 x0 (d1 (d1 x1 x2) x1)) (d1 (d1 x1 x2) x1)) = x0))
  have e284 : ∀ (x0 x1 x2 x3 : M), (d2 x0 (d1 (d1 x1 x2) x3)) = (op x0 x1) := fun x0 x1 x2 x3 => (((e246 x0 (d1 x1 x2) x2 x3).symm : (d2 x0 (d1 (d1 x1 x2) x3)) = (op x0 (op (d1 x1 x2) x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e6 x1 x2)) : (op x0 (op (d1 x1 x2) x2)) = (op x0 x1)))
  have e309 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 x0 x1) (op (d2 x1 x2) x3)) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 (d2 x0 x1) (op h x3))) (e183 x1 x2 x0 x0).symm) : (d1 (d2 x0 x1) (op (d2 x1 x2) x3)) = (d1 (d2 x0 x1) (op (op x1 (op (op x2 x0) x0)) x3))).trans ((e247 x0 x1 (op (op x2 x0) x0) x3) : (d1 (d2 x0 x1) (op (op x1 (op (op x2 x0) x0)) x3)) = x0))
  have e334 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (d1 x1 (op x1 x2))) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d1 x0 (d1 h (op x1 x2))) x2)) (e7 x1 x2).symm) : (d2 (d1 x0 (d1 x1 (op x1 x2))) x2) = (d2 (d1 x0 (d1 (d1 (op x1 x2) x2) (op x1 x2))) x2)).trans ((e259 x0 (op x1 x2) x2) : (d2 (d1 x0 (d1 (d1 (op x1 x2) x2) (op x1 x2))) x2) = x0))
  have e335 : ∀ (x0 x1 x2 : M), (d1 x0 (d1 (d1 x1 x2) x1)) = (d3 x0 x2) := fun x0 x1 x2 => (((e171 (d1 x0 (d1 (d1 x1 x2) x1)) x2).symm : (d1 x0 (d1 (d1 x1 x2) x1)) = (d3 (d2 (d1 x0 (d1 (d1 x1 x2) x1)) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e259 x0 x1 x2)) : (d3 (d2 (d1 x0 (d1 (d1 x1 x2) x1)) x2) x2) = (d3 x0 x2)))
  have e733 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d1 x0 h) x2)) (e309 x1 x1 x1 x2).symm) : (d2 (d1 x0 x1) x2) = (d2 (d1 x0 (d1 (d2 x1 x1) (op (d2 x1 x1) x2))) x2)).trans ((e334 x0 (d2 x1 x1) x2) : (d2 (d1 x0 (d1 (d2 x1 x1) (op (d2 x1 x1) x2))) x2) = x0))
  have e751 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e284 (d1 x0 x1) x2 x0 x0).symm : (op (d1 x0 x1) x2) = (d2 (d1 x0 x1) (d1 (d1 x2 x0) x0))).trans ((e733 x0 x1 (d1 (d1 x2 x0) x0)) : (d2 (d1 x0 x1) (d1 (d1 x2 x0) x0)) = x0))
  have e1230 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1) x0) = x2 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d1 h x0)) (e335 x0 x2 x1).symm) : (d1 (d3 x0 x1) x0) = (d1 (d1 x0 (d1 (d1 x2 x1) x2)) x0)).trans ((e181 (d1 (d1 x2 x1) x2) x0).symm : (d1 (d1 x0 (d1 (d1 x2 x1) x2)) x0) = (op (d2 (d1 (d1 x2 x1) x2) x0) (d1 (d1 x2 x1) x2)))).trans ((congrArg (fun (h : M) => (op h (d1 (d1 x2 x1) x2))) (e733 (d1 x2 x1) x2 x0)) : (op (d2 (d1 (d1 x2 x1) x2) x0) (d1 (d1 x2 x1) x2)) = (op (d1 x2 x1) (d1 (d1 x2 x1) x2)))).trans ((e751 x2 x1 (d1 (d1 x2 x1) x2)) : (op (d1 x2 x1) (d1 (d1 x2 x1) x2)) = x2))
  intro ua ub
  exact (e1230 ua ua ua).symm.trans (e1230 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op (op x0 x2) x3)) x1) x0) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
