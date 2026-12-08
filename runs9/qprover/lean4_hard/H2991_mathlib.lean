import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x1 x0) (op (op x2 x0) x3)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x1 x0) (op (op x2 x0) x3)) x0)) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op (op x0 x1) (op (op x2 x1) x3)) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op (op x0 x1) (op (op x2 x1) x3)) x1)) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op x0 (op x4 x0)) (op (op x2 (op x4 x0)) x3)) (op x4 x0))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op (op x0 h) (op (op x2 h) x3)) h)) x0), (e2 x0 h x2 x3)⟩) (op (op x0 (op (op (op x0 (op x4 x0)) (op (op x2 (op x4 x0)) x3)) (op x4 x0))) x0) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op (op x1 x0) (op (op x0 x0) x0)) x0)) x1) := ⟨fun x0 x1 => (op (op x1 (op (op (op x1 x0) (op (op x0 x0) x0)) x0)) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op (op x1 x0) (op (op x0 x0) x0)) x0)) x1) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op x1 (op (op (op x1 x0) (op (op x0 x0) x0)) x0)) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x1 (op x0 x1)) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op x0 x1))) x1)).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op (op x1 (op x0 x1)) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op x0 x1))) x1) = x0))
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x0) (op (op x0 x0) x0)) x0) := ⟨fun x0 x1 => (op (op (op x1 x0) (op (op x0 x0) x0)) x0), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1 x0)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e16 x1 x0)) : (op (op (op x0 (d3 x1 x0)) x0) x0) = (op (op (op x0 (op (op (op x0 x1) (op (op x1 x1) x1)) x1)) x0) x0)).trans ((e2 x0 x1 x1 x1) : (op (op (op x0 (op (op (op x0 x1) (op (op x1 x1) x1)) x1)) x0) x0) = x1))
  have e21 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op (op x0 x1) x2) x1)) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op (op (op x0 x1) h) x1)) x0) x0)) (e2 x1 x2 x0 x0).symm) : (op (op (op x0 (op (op (op x0 x1) x2) x1)) x0) x0) = (op (op (op x0 (op (op (op x0 x1) (op (op (op x1 (op (op (op x1 x2) (op (op x0 x2) x0)) x2)) x1) x1)) x1)) x0) x0)).trans ((e2 x0 x1 (op x1 (op (op (op x1 x2) (op (op x0 x2) x0)) x2)) x1) : (op (op (op x0 (op (op (op x0 x1) (op (op (op x1 (op (op (op x1 x2) (op (op x0 x2) x0)) x2)) x1) x1)) x1)) x0) x0) = x1))
  have e39 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h x0)), (e18 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0) x0)) x2 (e18 x0 (op (op x2 x0) x0))
  have e40 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0) x0)) = x1 := fun x0 x1 => ((e39 x0 x1) : (op x0 (d3 (op (op x1 x0) x0) x0)) = x1)
  obtain ⟨d4, e47⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d4 x1 x0) := fun x0 x1 => ((e47 x1 x0).symm : (op (op (op x0 x1) x0) x0) = (d4 x1 x0))
  have e62 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e7 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e48 x0 x1)) : (d1 (op (op (op x0 x1) x0) x0) x0) = (d1 (d4 x1 x0) x0)))
  have e74 : ∀ (x0 x1 : M), (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op (op x0 x1) x1) x1))) (e40 x1 x0).symm) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1))).trans ((e7 x1 (d3 (op (op x0 x1) x1) x1)) : (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1)) = x1))
  obtain ⟨d5, e110⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e112 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e110 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op (op x0 x1) x1) x1))).trans ((e74 x0 x1) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1))
  have e117 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e112 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e6 x1 (d5 x0 x1)) : (op (d1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e234 : ∀ (x0 x1 x2 : M), (d4 (op (op (op x0 x1) x2) x1) x0) = x1 := fun x0 x1 x2 => ((((e6 (d4 (op (op (op x0 x1) x2) x1) x0) x0).symm : (d4 (op (op (op x0 x1) x2) x1) x0) = (op (d1 (d4 (op (op (op x0 x1) x2) x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e62 x0 (op (op (op x0 x1) x2) x1)).symm) : (op (d1 (d4 (op (op (op x0 x1) x2) x1) x0) x0) x0) = (op (op (op x0 (op (op (op x0 x1) x2) x1)) x0) x0))).trans ((e21 x0 x1 x2) : (op (op (op x0 (op (op (op x0 x1) x2) x1)) x0) x0) = x1))
  have e249 : ∀ (x0 x1 x2 : M), (d4 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 (op h x1) x2)) (e117 (op x2 x1) x0).symm) : (d4 (op x0 x1) x2) = (d4 (op (op (op x2 x1) (d5 (op x2 x1) x0)) x1) x2)).trans ((e234 x2 x1 (d5 (op x2 x1) x0)) : (d4 (op (op (op x2 x1) (d5 (op x2 x1) x0)) x1) x2) = x1))
  have e292 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h x1)) (e6 x0 x2).symm) : (d4 x0 x1) = (d4 (op (d1 x0 x2) x2) x1)).trans ((e249 (d1 x0 x2) x2 x1) : (d4 (op (d1 x0 x2) x2) x1) = x2))
  intro ua ub
  exact (e292 ua ua ua).symm.trans (e292 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x1 x0) (op (op x2 x0) x3)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
