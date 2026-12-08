import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x0) (op (op (op x2 x1) x2) (op x0 x3))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x0) (op (op (op x2 x1) x2) (op x0 x3))) x2) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) (op (op (op x1 x0) x1) (op x2 x3))) x1) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op (op x0 x1) x2) (op (op (op x1 x0) x1) (op x2 x3))) x1) = x2)
  have e7 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 x1) (op x4 x1)) (op (op (op x1 x0) x1) (op (op x4 x1) x3))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(op (op (op x0 x1) h) (op (op (op x1 x0) x1) (op h x3))), (e4 x0 x1 h x3)⟩) (op (op (op x0 x1) (op x4 x1)) (op (op (op x1 x0) x1) (op (op x4 x1) x3))) x4 (e4 x0 x1 (op x4 x1) x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x0) (op (op (op x1 x0) x1) (op x0 x0))) := ⟨fun x0 x1 => (op (op (op x0 x1) x0) (op (op (op x1 x0) x1) (op x0 x0))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x0 x1) x0) (op (op (op x1 x0) x1) (op x0 x0))) x1)).trans ((e4 x0 x1 x0 x0) : (op (op (op (op x0 x1) x0) (op (op (op x1 x0) x1) (op x0 x0))) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x0 x1) x1) (op x0 x1)) (op (op (op x1 (op x0 x1)) x1) (op (op x0 x1) (op x0 x1))))).trans ((e7 (op x0 x1) x1 (op x0 x1) x0) : (op (op (op (op x0 x1) x1) (op x0 x1)) (op (op (op x1 (op x0 x1)) x1) (op (op x0 x1) (op x0 x1)))) = x0))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (op (op x2 (d1 x0 x2)) x2) (op x1 x3))) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op h x1) (op (op (op x2 (d1 x0 x2)) x2) (op x1 x3))) x2)) (e10 x0 x2).symm) : (op (op (op x0 x1) (op (op (op x2 (d1 x0 x2)) x2) (op x1 x3))) x2) = (op (op (op (op (d1 x0 x2) x2) x1) (op (op (op x2 (d1 x0 x2)) x2) (op x1 x3))) x2)).trans ((e4 (d1 x0 x2) x2 x1 x3) : (op (op (op (op (d1 x0 x2) x2) x1) (op (op (op x2 (d1 x0 x2)) x2) (op x1 x3))) x2) = x1))
  have e60 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x1 (d1 (d1 x0 x2) x1)) x1) (op x2 x3))) x1) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op (op (op x1 (d1 (d1 x0 x2) x1)) x1) (op x2 x3))) x1)) (e10 x0 x2).symm) : (op (op x0 (op (op (op x1 (d1 (d1 x0 x2) x1)) x1) (op x2 x3))) x1) = (op (op (op (d1 x0 x2) x2) (op (op (op x1 (d1 (d1 x0 x2) x1)) x1) (op x2 x3))) x1)).trans ((e16 (d1 x0 x2) x2 x1 x3) : (op (op (op (d1 x0 x2) x2) (op (op (op x1 (d1 (d1 x0 x2) x1)) x1) (op x2 x3))) x1) = x2))
  obtain ⟨d2, e93⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (op (op x2 (d1 (d1 x1 x0) x2)) x2) (op x0 x0)) := ⟨fun x0 x1 x2 => (op (op (op x2 (d1 (d1 x1 x0) x2)) x2) (op x0 x0)), fun x0 x1 x2 => rfl⟩
  have e95 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e93 x1 x0 x2)) : (op (op x0 (d2 x1 x0 x2)) x2) = (op (op x0 (op (op (op x2 (d1 (d1 x0 x1) x2)) x2) (op x1 x1))) x2)).trans ((e60 x0 x2 x1 x1) : (op (op x0 (op (op (op x2 (d1 (d1 x0 x1) x2)) x2) (op x1 x1))) x2) = x1))
  have e106 : ∀ (x0 x2 x3 : M), (op x0 (d2 (op x3 x2) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (d2 h x0 x2)), (e95 x0 h x2)⟩) (op x0 (d2 (op x3 x2) x0 x2)) x3 (e95 x0 (op x3 x2) x2)
  have e107 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x2) x0 x2)) = x1 := fun x0 x1 x2 => ((e106 x0 x2 x1) : (op x0 (d2 (op x1 x2) x0 x2)) = x1)
  have e131 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x2 x1))) (e107 x2 x0 x1).symm) : (d1 x0 (d2 (op x0 x1) x2 x1)) = (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1))).trans ((e11 x2 (d2 (op x0 x1) x2 x1)) : (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1)) = x2))
  have e135 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (op (op x2 (d1 x0 x2)) x2) x3)) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op (op (op x2 (d1 x0 x2)) x2) h)) x2)) (e107 x1 x3 x0).symm) : (op (op (op x0 x1) (op (op (op x2 (d1 x0 x2)) x2) x3)) x2) = (op (op (op x0 x1) (op (op (op x2 (d1 x0 x2)) x2) (op x1 (d2 (op x3 x0) x1 x0)))) x2)).trans ((e16 x0 x1 x2 (d2 (op x3 x0) x1 x0)) : (op (op (op x0 x1) (op (op (op x2 (d1 x0 x2)) x2) (op x1 (d2 (op x3 x0) x1 x0)))) x2) = x1))
  obtain ⟨d3, e168⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e170 : ∀ (x0 x1 : M), (d1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e168 x1 x0)) : (d1 x0 (d3 x1 x0)) = (d1 x0 (d2 (op x0 x1) x1 x1))).trans ((e131 x0 x1 x1) : (d1 x0 (d2 (op x0 x1) x1 x1)) = x1))
  have e181 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e170 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d1 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e10 x1 (d3 x0 x1)) : (op (d1 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e338 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x2) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x3)) (e181 (op (op x3 (d1 x0 x3)) x3) x2).symm) : (op (op (op x0 x1) x2) x3) = (op (op (op x0 x1) (op (op (op x3 (d1 x0 x3)) x3) (d3 (op (op x3 (d1 x0 x3)) x3) x2))) x3)).trans ((e135 x0 x1 x3 (d3 (op (op x3 (d1 x0 x3)) x3) x2)) : (op (op (op x0 x1) (op (op (op x3 (d1 x0 x3)) x3) (d3 (op (op x3 (d1 x0 x3)) x3) x2))) x3) = x1))
  have e352 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h x1) x2)) (e10 x0 x3).symm) : (op (op x0 x1) x2) = (op (op (op (d1 x0 x3) x3) x1) x2)).trans ((e338 (d1 x0 x3) x3 x1 x2) : (op (op (op (d1 x0 x3) x3) x1) x2) = x3))
  intro ua ub
  exact (e352 ua ua ua ua).symm.trans (e352 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x0) (op (op (op x2 x1) x2) (op x0 x3))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
