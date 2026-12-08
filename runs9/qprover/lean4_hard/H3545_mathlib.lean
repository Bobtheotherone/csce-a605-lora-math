import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op x2 x1)) (op (op (op x0 x1) x0) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op x2 x1)) (op (op (op x0 x1) x0) x1)) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x1 x0)) (op (op (op x2 x0) x2) x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x0) (op x1 x0)) (op (op (op x2 x0) x2) x0)) = x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) x1) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) x1), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x1) = (d1 x0 x1) := fun x0 x1 => ((e14 x0 x1).symm : (op (op (op x0 x1) x0) x1) = (d1 x0 x1))
  have e31 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (op x1 x0)) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) (op x1 x0)) h)) (e15 x2 x0).symm) : (op (op (op x0 x0) (op x1 x0)) (d1 x2 x0)) = (op (op (op x0 x0) (op x1 x0)) (op (op (op x2 x0) x2) x0))).trans ((e6 x0 x1 x2) : (op (op (op x0 x0) (op x1 x0)) (op (op (op x2 x0) x2) x0)) = x2))
  have e32 : ∀ (x0 x1 x3 : M), (d1 (op (op (op x0 x0) (op x1 x0)) x3) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x0) (op x1 x0)) h)) (fun (h : M) => ⟨(d1 h x0), (e31 x0 x1 h)⟩) (d1 (op (op (op x0 x0) (op x1 x0)) x3) x0) x3 (e31 x0 x1 (op (op (op x0 x0) (op x1 x0)) x3))
  have e33 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x0) (op x1 x0)) x2) x0) = x2 := fun x0 x1 x2 => ((e32 x0 x1 x2) : (d1 (op (op (op x0 x0) (op x1 x0)) x2) x0) = x2)
  have e37 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) (d1 x1 x0)) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) (d1 x2 x0))) (e15 x1 x0).symm) : (op (op (op x0 x0) (d1 x1 x0)) (d1 x2 x0)) = (op (op (op x0 x0) (op (op (op x1 x0) x1) x0)) (d1 x2 x0))).trans ((e31 x0 (op (op x1 x0) x1) x2) : (op (op (op x0 x0) (op (op (op x1 x0) x1) x0)) (d1 x2 x0)) = x2))
  obtain ⟨d2, e43⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x1) (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op (op x1 x1) (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e45 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e43 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (op (op x1 x1) (op x0 x1)) x0) x1)).trans ((e33 x1 x0 x0) : (d1 (op (op (op x1 x1) (op x0 x1)) x0) x1) = x0))
  have e73 : ∀ (x0 x1 x2 : M), (op (op (op x0 x0) x1) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x0) h) (d1 x2 x0))) (e33 x0 x0 x1).symm) : (op (op (op x0 x0) x1) (d1 x2 x0)) = (op (op (op x0 x0) (d1 (op (op (op x0 x0) (op x0 x0)) x1) x0)) (d1 x2 x0))).trans ((e37 x0 (op (op (op x0 x0) (op x0 x0)) x1) x2) : (op (op (op x0 x0) (d1 (op (op (op x0 x0) (op x0 x0)) x1) x0)) (d1 x2 x0)) = x2))
  have e88 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (op x2 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (op x2 x2)))) (e73 x2 (op x2 x2) x0).symm) : (op x0 (d1 x1 (op x2 x2))) = (op (op (op (op x2 x2) (op x2 x2)) (d1 x0 x2)) (d1 x1 (op x2 x2)))).trans ((e73 (op x2 x2) (d1 x0 x2) x1) : (op (op (op (op x2 x2) (op x2 x2)) (d1 x0 x2)) (d1 x1 (op x2 x2))) = x1))
  obtain ⟨d3, e99⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d1 x0 (op x0 x0)) := ⟨fun x0 => (d1 x0 (op x0 x0)), fun x0 => rfl⟩
  have e101 : ∀ (x0 x1 : M), (op x0 (d3 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e99 x1)) : (op x0 (d3 x1)) = (op x0 (d1 x1 (op x1 x1)))).trans ((e88 x0 x1 x1) : (op x0 (d1 x1 (op x1 x1))) = x1))
  have e125 : ∀ (x0 x1 : M), (d1 x0 (d3 x1)) = x1 := fun x0 x1 => (((e15 x0 (d3 x1)).symm : (d1 x0 (d3 x1)) = (op (op (op x0 (d3 x1)) x0) (d3 x1))).trans ((e101 (op (op x0 (d3 x1)) x0) x1) : (op (op (op x0 (d3 x1)) x0) (d3 x1)) = x1))
  have e143 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e45 x0 (d3 x1)).symm : x0 = (d1 (d2 x0 (d3 x1)) (d3 x1))).trans ((e125 (d2 x0 (d3 x1)) x1) : (d1 (d2 x0 (d3 x1)) (d3 x1)) = x1))
  intro ua ub
  exact (e143 ua ua).symm.trans (e143 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x1) (op x2 x1)) (op (op (op x0 x1) x0) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
