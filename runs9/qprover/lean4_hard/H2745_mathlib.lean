import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) (op x3 x0)) (op x1 x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) (op x3 x0)) (op x1 x3)) x1) x1) := e0
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x0 x1)) (op x2 x3)) (op x0 x2)) x0) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op x0 x1)) (op x2 x3)) (op x0 x2)) x0) x0) = x3)
  have e33 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op x0 x1)) (op x2 (op (op (op x4 (op x0 x2)) x0) x0))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op h (op x0 x2)) x0) x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (op x2 h)), (e6 x0 x1 x2 h)⟩) (op (op x0 (op x0 x1)) (op x2 (op (op (op x4 (op x0 x2)) x0) x0))) x4 (e6 x0 x1 x2 (op (op (op x4 (op x0 x2)) x0) x0))
  have e34 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x0 x1)) (op x2 (op (op (op x3 (op x0 x2)) x0) x0))) = x3 := fun x0 x1 x2 x3 => ((e33 x0 x1 x2 x3) : (op (op x0 (op x0 x1)) (op x2 (op (op (op x3 (op x0 x2)) x0) x0))) = x3)
  have e35 : ∀ (x0 x1 x2 x4 : M), (op x2 (op (op (op (op (op x0 (op x0 x1)) x4) (op x0 x2)) x0) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op (op (op x0 (op x0 x1)) h) (op x0 x2)) x0) x0)) (fun (h : M) => ⟨(op x2 h), (e6 x0 x1 x2 h)⟩) (op x2 (op (op (op (op (op x0 (op x0 x1)) x4) (op x0 x2)) x0) x0)) x4 (e6 x0 x1 x2 (op (op (op (op (op x0 (op x0 x1)) x4) (op x0 x2)) x0) x0))
  have e36 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op (op (op x1 (op x1 x2)) x3) (op x1 x0)) x1) x1)) = x3 := fun x0 x1 x2 x3 => ((e35 x1 x2 x0 x3) : (op x0 (op (op (op (op (op x1 (op x1 x2)) x3) (op x1 x0)) x1) x1)) = x3)
  have e283 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x3)) x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e36 x0 x0 x3 x2).symm) : (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x1)) (op x0 (op (op (op (op (op x0 (op x0 x3)) x2) (op x0 x0)) x0) x0)))).trans ((e34 x0 x1 x0 (op (op x0 (op x0 x3)) x2)) : (op (op x0 (op x0 x1)) (op x0 (op (op (op (op (op x0 (op x0 x3)) x2) (op x0 x0)) x0) x0))) = (op (op x0 (op x0 x3)) x2)))
  have e302 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e6 x0 x0 (op x0 (op x0 x0)) x0).symm : x0 = (op (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) (op x0 (op x0 (op x0 x0)))) x0) x0)).trans ((congrArg (fun (h : M) => (op (op h x0) x0)) (e283 (op x0 (op x0 x0)) x1 (op x0 (op x0 (op x0 x0))) x0).symm) : (op (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) (op x0 (op x0 (op x0 x0)))) x0) x0) = (op (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x1)) (op x0 (op x0 (op x0 x0)))) x0) x0))).trans ((e6 x0 x0 (op x0 (op x0 x0)) x1) : (op (op (op (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x1)) (op x0 (op x0 (op x0 x0)))) x0) x0) = x1))
  intro ua ub
  exact (e302 ua ua).symm.trans (e302 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x1 x2)) (op x3 x0)) (op x1 x3)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
