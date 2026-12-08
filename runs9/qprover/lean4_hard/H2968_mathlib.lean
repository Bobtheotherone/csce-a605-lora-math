import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x2 x0)) (op (op x0 (op x1 x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x2 x0)) (op (op x0 (op x1 x1)) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op (op x2 (op x0 x0)) x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x1 x2)) (op (op x2 (op x0 x0)) x2)) x0) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 (op x1 x1)) x0) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x2)) h) x0)) (e9 x2 x0).symm) : (op (op (op x0 (op x1 x2)) (d1 x2 x0)) x0) = (op (op (op x0 (op x1 x2)) (op (op x2 (op x0 x0)) x2)) x0)).trans ((e4 x0 x1 x2) : (op (op (op x0 (op x1 x2)) (op (op x2 (op x0 x0)) x2)) x0) = x2))
  have e16 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 (op x3 x0))) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x1 h)) (d1 h x0)), (e15 x0 x1 h)⟩) (op (op x0 (op x1 (op x3 x0))) (d1 (op x3 x0) x0)) x3 (e15 x0 x1 (op x3 x0))
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x0)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e17 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (op x0 x0)) (d1 x0 x1)) x1)).trans ((e15 x1 x0 x0) : (op (op (op x1 (op x0 x0)) (d1 x0 x1)) x1) = x0))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e17 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op (op x0 x1) (op x0 x1))) (d1 (op x0 x1) x1))).trans ((e16 x1 (op x0 x1) x0) : (op (op x1 (op (op x0 x1) (op x0 x1))) (d1 (op x0 x1) x1)) = x0))
  have e27 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 h) (d1 x2 x0)) x0)) (e15 x2 x0 x1).symm) : (op (op (op x0 x1) (d1 x2 x0)) x0) = (op (op (op x0 (op (op (op x2 (op x0 x1)) (d1 x1 x2)) x2)) (d1 x2 x0)) x0)).trans ((e15 x0 (op (op x2 (op x0 x1)) (d1 x1 x2)) x2) : (op (op (op x0 (op (op (op x2 (op x0 x1)) (d1 x1 x2)) x2)) (d1 x2 x0)) x0) = x2))
  have e49 : ∀ (x0 x1 x3 : M), (d1 (op (op (op x0 x1) x3) x0) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) h) x0)) (fun (h : M) => ⟨(d1 h x0), (e27 x0 x1 h)⟩) (d1 (op (op (op x0 x1) x3) x0) x0) x3 (e27 x0 x1 (op (op (op x0 x1) x3) x0))
  have e50 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x2) x0) x0) = x2 := fun x0 x1 x2 => ((e49 x0 x1 x2) : (d1 (op (op (op x0 x1) x2) x0) x0) = x2)
  have e61 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (d1 x3 x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) h) x0), (e50 x0 x1 h)⟩) (op (op (op x0 x1) (d1 x3 x0)) x0) x3 (e50 x0 x1 (d1 x3 x0))
  obtain ⟨d3, e62⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x0) x0) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) x1), fun x0 x1 => rfl⟩
  have e63 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) x0) = (d3 x1 x0) := fun x0 x1 => ((e62 x1 x0).symm : (op (op (op x0 x1) x1) x0) = (d3 x1 x0))
  have e64 : ∀ (x0 x1 : M), (d1 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e62 x0 x1)) : (d1 (d3 x0 x1) x1) = (d1 (op (op (op x1 x0) x0) x1) x1)).trans ((e50 x1 x0 x0) : (d1 (op (op (op x1 x0) x0) x1) x1) = x0))
  have e65 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e62 (d1 x0 x1) x1) : (d3 (d1 x0 x1) x1) = (op (op (op x1 (d1 x0 x1)) (d1 x0 x1)) x1)).trans ((e61 x1 (d1 x0 x1) x0) : (op (op (op x1 (d1 x0 x1)) (d1 x0 x1)) x1) = x0))
  have e66 : ∀ (x0 x1 : M), (d1 (op (d1 x0 x1) x0) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op h x0) x0)) (e9 x0 x1).symm) : (d1 (op (d1 x0 x1) x0) x0) = (d1 (op (op (op x0 (op x1 x1)) x0) x0) x0)).trans ((e50 x0 (op x1 x1) x0) : (d1 (op (op (op x0 (op x1 x1)) x0) x0) x0) = x0))
  have e102 : ∀ (x0 x1 : M), (op (d1 x0 x1) x0) = (d3 x0 x0) := fun x0 x1 => (((e65 (op (d1 x0 x1) x0) x0).symm : (op (d1 x0 x1) x0) = (d3 (d1 (op (d1 x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e66 x0 x1)) : (d3 (d1 (op (d1 x0 x1) x0) x0) x0) = (d3 x0 x0)))
  have e105 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 (d3 x0 x0) x0) := fun x0 x1 => (((e20 (d1 x0 x1) x0).symm : (d1 x0 x1) = (d2 (op (d1 x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e102 x0 x1)) : (d2 (op (d1 x0 x1) x0) x0) = (d2 (d3 x0 x0) x0)))
  have e116 : ∀ (x0 x1 : M), (d3 (d2 (d3 x0 x0) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e105 x0 x1).symm) : (d3 (d2 (d3 x0 x0) x0) x1) = (d3 (d1 x0 x1) x1)).trans ((e65 x0 x1) : (d3 (d1 x0 x1) x1) = x0))
  have e117 : ∀ (x1 x2 : M), (d2 (d3 (d3 x2 x1) (d3 x2 x1)) (d3 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h x1)) (fun (h : M) => ⟨(d2 (d3 h h) h), (e116 h x1)⟩) (d2 (d3 (d3 x2 x1) (d3 x2 x1)) (d3 x2 x1)) x2 (e116 (d3 x2 x1) x1)
  obtain ⟨d4, e118⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (d2 (d3 x0 x0) x0) := ⟨fun x0 => (d2 (d3 x0 x0) x0), fun x0 => rfl⟩
  have e119 : ∀ (x0 : M), (d2 (d3 x0 x0) x0) = (d4 x0) := fun x0 => ((e118 x0).symm : (d2 (d3 x0 x0) x0) = (d4 x0))
  have e120 : ∀ (x0 x1 : M), (d3 (d4 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e118 x0)) : (d3 (d4 x0) x1) = (d3 (d2 (d3 x0 x0) x0) x1)).trans ((e116 x0 x1) : (d3 (d2 (d3 x0 x0) x0) x1) = x0))
  have e121 : ∀ (x0 x1 : M), (d4 (d3 x0 x1)) = x0 := fun x0 x1 => (((e118 (d3 x0 x1)) : (d4 (d3 x0 x1)) = (d2 (d3 (d3 x0 x1) (d3 x0 x1)) (d3 x0 x1))).trans ((e117 x1 x0) : (d2 (d3 (d3 x0 x1) (d3 x0 x1)) (d3 x0 x1)) = x0))
  have e127 : ∀ (x0 x1 : M), (d1 x0 x1) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e120 x0 x1).symm) : (d1 x0 x1) = (d1 (d3 (d4 x0) x1) x1)).trans ((e64 (d4 x0) x1) : (d1 (d3 (d4 x0) x1) x1) = (d4 x0)))
  have e131 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x1)) (e121 x0 x2).symm) : (d3 x0 x1) = (d3 (d4 (d3 x0 x2)) x1)).trans ((e120 (d3 x0 x2) x1) : (d3 (d4 (d3 x0 x2)) x1) = (d3 x0 x2)))
  have e132 : ∀ (x0 : M), (op (d4 x0) x0) = (d3 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e119 x0).symm) : (op (d4 x0) x0) = (op (d2 (d3 x0 x0) x0) x0)).trans ((e19 (d3 x0 x0) x0) : (op (d2 (d3 x0 x0) x0) x0) = (d3 x0 x0)))
  have e134 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x0) = (d4 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e131 x0 x0 x1).symm) : (d2 (d3 x0 x1) x0) = (d2 (d3 x0 x0) x0)).trans ((e119 x0) : (d2 (d3 x0 x0) x0) = (d4 x0)))
  have e137 : ∀ (x0 x1 : M), (d3 x0 x0) = (d3 x0 x1) := fun x0 x1 => ((((e132 x0).symm : (d3 x0 x0) = (op (d4 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e134 x0 x1).symm) : (op (d4 x0) x0) = (op (d2 (d3 x0 x1) x0) x0))).trans ((e19 (d3 x0 x1) x0) : (op (d2 (d3 x0 x1) x0) x0) = (d3 x0 x1)))
  have e138 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d4 x2)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e127 x2 x0).symm) : (op (op (op x0 x1) (d4 x2)) x0) = (op (op (op x0 x1) (d1 x2 x0)) x0)).trans ((e27 x0 x1 x2) : (op (op (op x0 x1) (d1 x2 x0)) x0) = x2))
  have e149 : ∀ (x0 x1 : M), (op x0 (op (d4 x0) x1)) = x0 := fun x0 x1 => (((((congrArg (fun (h : M) => (op h (op (d4 x0) x1))) (e138 (d4 x0) x1 x0).symm) : (op x0 (op (d4 x0) x1)) = (op (op (op (op (d4 x0) x1) (d4 x0)) (d4 x0)) (op (d4 x0) x1))).trans ((e63 (op (d4 x0) x1) (d4 x0)) : (op (op (op (op (d4 x0) x1) (d4 x0)) (d4 x0)) (op (d4 x0) x1)) = (d3 (d4 x0) (op (d4 x0) x1)))).trans ((e137 (d4 x0) (op (d4 x0) x1)).symm : (d3 (d4 x0) (op (d4 x0) x1)) = (d3 (d4 x0) (d4 x0)))).trans ((e120 x0 (d4 x0)) : (d3 (d4 x0) (d4 x0)) = x0))
  have e153 : ∀ (x0 x1 x2 : M), (op x0 (op (d4 x1) x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op (d4 x1) x2))) (e138 (d4 x1) x2 x0).symm) : (op x0 (op (d4 x1) x2)) = (op (op (op (op (d4 x1) x2) (d4 x0)) (d4 x1)) (op (d4 x1) x2))).trans ((e138 (op (d4 x1) x2) (d4 x0) x1) : (op (op (op (op (d4 x1) x2) (d4 x0)) (d4 x1)) (op (d4 x1) x2)) = x1))
  have e181 : ∀ (x0 : M), (op x0 x0) = (d4 x0) := fun x0 => ((((congrArg (fun (h : M) => (op h x0)) (e149 x0 (d4 x0)).symm) : (op x0 x0) = (op (op x0 (op (d4 x0) (d4 x0))) x0)).trans ((e9 x0 (d4 x0)) : (op (op x0 (op (d4 x0) (d4 x0))) x0) = (d1 x0 (d4 x0)))).trans ((e127 x0 (d4 x0)) : (d1 x0 (d4 x0)) = (d4 x0)))
  have e192 : ∀ (x0 : M), (op x0 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e149 (d4 x0) x0).symm) : (op x0 (d4 x0)) = (op x0 (op (d4 x0) (op (d4 (d4 x0)) x0)))).trans ((e149 x0 (op (d4 (d4 x0)) x0)) : (op x0 (op (d4 x0) (op (d4 (d4 x0)) x0))) = x0))
  have e202 : ∀ (x0 : M), (d4 x0) = x0 := fun x0 => ((((((e181 x0).symm : (d4 x0) = (op x0 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e192 x0).symm) : (op x0 x0) = (op (op x0 (d4 x0)) x0))).trans ((congrArg (fun (h : M) => (op (op h (d4 x0)) x0)) (e192 x0).symm) : (op (op x0 (d4 x0)) x0) = (op (op (op x0 (d4 x0)) (d4 x0)) x0))).trans ((e63 x0 (d4 x0)) : (op (op (op x0 (d4 x0)) (d4 x0)) x0) = (d3 (d4 x0) x0))).trans ((e120 x0 x0) : (d3 (d4 x0) x0) = x0))
  have e208 : ∀ (x0 x1 : M), (d3 x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e202 x0).symm) : (d3 x0 x1) = (d3 (d4 x0) x1)).trans ((e120 x0 x1) : (d3 (d4 x0) x1) = x0))
  have e210 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x1))) (e202 x0).symm) : (op x0 (op x0 x1)) = (op x0 (op (d4 x0) x1))).trans ((e149 x0 x1) : (op x0 (op (d4 x0) x1)) = x0))
  have e214 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((((((e208 (op x0 x1) x0).symm : (op x0 x1) = (d3 (op x0 x1) x0)).trans ((e63 x0 (op x0 x1)).symm : (d3 (op x0 x1) x0) = (op (op (op x0 (op x0 x1)) (op x0 x1)) x0))).trans ((congrArg (fun (h : M) => (op (op h (op x0 x1)) x0)) (e210 x0 x1)) : (op (op (op x0 (op x0 x1)) (op x0 x1)) x0) = (op (op x0 (op x0 x1)) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e210 x0 x1)) : (op (op x0 (op x0 x1)) x0) = (op x0 x0))).trans ((e181 x0) : (op x0 x0) = (d4 x0))).trans ((e202 x0) : (d4 x0) = x0))
  have e216 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e214 x0 x1).symm : x0 = (op x0 x1)).trans ((congrArg (fun (h : M) => (op x0 h)) (e214 x1 x0).symm) : (op x0 x1) = (op x0 (op x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (e202 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op (d4 x1) x0)))).trans ((e153 x0 x1 x0) : (op x0 (op (d4 x1) x0)) = x1))
  intro ua ub
  exact (e216 ua ua).symm.trans (e216 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x2 x0)) (op (op x0 (op x1 x1)) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
