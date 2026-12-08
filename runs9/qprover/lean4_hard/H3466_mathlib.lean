import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x1) (op x1 x2)) (op (op x0 x0) x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x1) (op x1 x2)) (op (op x0 x0) x0))) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x0 x0) (op x0 x1)) (op (op x2 x2) x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op (op x0 x0) (op x0 x1)) (op (op x2 x2) x2))) x0) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e9 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e8 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e14 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op x0 x0) (op x0 x1)) (d1 x2))) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op (op x0 x0) (op x0 x1)) h)) x0)) (e9 x2).symm) : (op (op x0 (op (op (op x0 x0) (op x0 x1)) (d1 x2))) x0) = (op (op x0 (op (op (op x0 x0) (op x0 x1)) (op (op x2 x2) x2))) x0)).trans ((e4 x0 x1 x2) : (op (op x0 (op (op (op x0 x0) (op x0 x1)) (op (op x2 x2) x2))) x0) = x2))
  have e15 : ∀ (x0 x1 x3 : M), (op x0 (op (op (op x0 x0) (op x0 x1)) (d1 (op x3 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op (op x0 x0) (op x0 x1)) (d1 h))), (e14 x0 x1 h)⟩) (op x0 (op (op (op x0 x0) (op x0 x1)) (d1 (op x3 x0)))) x3 (e14 x0 x1 (op x3 x0))
  have e20 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x0) (op x0 x1)) (d1 (op x2 x0)))) = x2 := fun x0 x1 x2 => ((e15 x0 x1 x2) : (op x0 (op (op (op x0 x0) (op x0 x1)) (d1 (op x2 x0)))) = x2)
  have e21 : ∀ (x0 x1 x3 : M), (op (op (op x0 x0) (op x0 x1)) (d1 (op (op x0 x3) x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(op (op (op x0 x0) (op x0 x1)) (d1 h)), (e14 x0 x1 h)⟩) (op (op (op x0 x0) (op x0 x1)) (d1 (op (op x0 x3) x0))) x3 (e14 x0 x1 (op (op x0 x3) x0))
  have e26 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x0 x1)) (d1 (op (op x0 x2) x0))) = x2 := fun x0 x1 x2 => ((e21 x0 x1 x2) : (op (op (op x0 x0) (op x0 x1)) (d1 (op (op x0 x2) x0))) = x2)
  have e97 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x1)) (d1 (d1 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op x0 x1)) (d1 h))) (e9 x0).symm) : (op (op (op x0 x0) (op x0 x1)) (d1 (d1 x0))) = (op (op (op x0 x0) (op x0 x1)) (d1 (op (op x0 x0) x0)))).trans ((e26 x0 x1 x0) : (op (op (op x0 x0) (op x0 x1)) (d1 (op (op x0 x0) x0))) = x0))
  have e163 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) (d1 (d1 x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) (d1 (d1 x0)))) (e20 x0 x0 x1).symm) : (op (op (op x0 x0) x1) (d1 (d1 x0))) = (op (op (op x0 x0) (op x0 (op (op (op x0 x0) (op x0 x0)) (d1 (op x1 x0))))) (d1 (d1 x0)))).trans ((e97 x0 (op (op (op x0 x0) (op x0 x0)) (d1 (op x1 x0)))) : (op (op (op x0 x0) (op x0 (op (op (op x0 x0) (op x0 x0)) (d1 (op x1 x0))))) (d1 (d1 x0))) = x0))
  have e180 : ∀ (x0 x1 : M), (op x0 (d1 (d1 x1))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 (d1 x1)))) (e20 (op x1 x1) x0 x0).symm) : (op x0 (d1 (d1 x1))) = (op (op (op x1 x1) (op (op (op (op x1 x1) (op x1 x1)) (op (op x1 x1) x0)) (d1 (op x0 (op x1 x1))))) (d1 (d1 x1)))).trans ((e163 x1 (op (op (op (op x1 x1) (op x1 x1)) (op (op x1 x1) x0)) (d1 (op x0 (op x1 x1))))) : (op (op (op x1 x1) (op (op (op (op x1 x1) (op x1 x1)) (op (op x1 x1) x0)) (d1 (op x0 (op x1 x1))))) (d1 (d1 x1))) = x1))
  have e194 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e14 (d1 (d1 x1)) x0 x0).symm : x0 = (op (op (d1 (d1 x1)) (op (op (op (d1 (d1 x1)) (d1 (d1 x1))) (op (d1 (d1 x1)) x0)) (d1 x0))) (d1 (d1 x1)))).trans ((e180 (op (d1 (d1 x1)) (op (op (op (d1 (d1 x1)) (d1 (d1 x1))) (op (d1 (d1 x1)) x0)) (d1 x0))) x1) : (op (op (d1 (d1 x1)) (op (op (op (d1 (d1 x1)) (d1 (d1 x1))) (op (d1 (d1 x1)) x0)) (d1 x0))) (d1 (d1 x1))) = x1))
  intro ua ub
  exact (e194 ua ua).symm.trans (e194 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op x1 x1) (op x1 x2)) (op (op x0 x0) x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
