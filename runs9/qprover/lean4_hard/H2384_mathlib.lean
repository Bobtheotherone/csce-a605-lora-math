import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x1) (op x2 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x1) (op x2 x0)) (op x1 x1)))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op (op x1 x0) (op x2 x1)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op (op x1 x0) (op x2 x1)) (op x0 x0)))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (d1 x1 x0 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op h (op x0 x0))))) (e9 x1 x0 x2).symm) : (op (op x0 x0) (op x0 (op (d1 x1 x0 x2) (op x0 x0)))) = (op (op x0 x0) (op x0 (op (op (op x1 x0) (op x2 x1)) (op x0 x0))))).trans ((e4 x0 x1 x2) : (op (op x0 x0) (op x0 (op (op (op x1 x0) (op x2 x1)) (op x0 x0)))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op (op x0 x0) x3) x0 x2) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (d1 h x0 x2) (op x0 x0))), (e16 x0 h x2)⟩) (op x0 (op (d1 (op (op x0 x0) x3) x0 x2) (op x0 x0))) x3 (e16 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x1 x0) (op x1 x1))) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x1 x0) (op x1 x1))), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e18 (op (op x0 x0) x1) x0) : (d2 (op (op x0 x0) x1) x0) = (op x0 (op (d1 (op (op x0 x0) x1) x0 (op (op x0 x0) x1)) (op x0 x0)))).trans ((e17 x0 (op (op x0 x0) x1) x1) : (op x0 (op (d1 (op (op x0 x0) x1) x0 (op (op x0 x0) x1)) (op x0 x0))) = x1))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 (op (op x0 x0) x1) x0 x2) (op x0 x0))) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op x0 (op (d1 (op (op x0 x0) x1) x0 x2) (op x0 x0))) = x1)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) (op x1 x1)) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) (op x1 x1)) = (d3 x0 x1) := fun x0 x1 => ((e24 x0 x1).symm : (op (d1 x0 x1 x0) (op x1 x1)) = (d3 x0 x1))
  have e40 : ∀ (x0 x1 : M), (d2 (d1 x0 x0 x1) x0) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x0 x1).symm) : (d2 (d1 x0 x0 x1) x0) = (d2 (op (op x0 x0) (op x1 x0)) x0)).trans ((e21 x0 (op x1 x0)) : (d2 (op (op x0 x0) (op x1 x0)) x0) = (op x1 x0)))
  obtain ⟨d4, e51⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e52 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d4 x1 x0) := fun x0 x1 => ((e51 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d4 x1 x0))
  have e64 : ∀ (x0 : M), (d1 x0 x0 x0) = (d4 x0 x0) := fun x0 => (((e9 x0 x0 x0).symm : (d1 x0 x0 x0) = (op (op x0 x0) (op x0 x0))).trans ((e52 x0 x0) : (op (op x0 x0) (op x0 x0)) = (d4 x0 x0)))
  have e71 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e52 x1 x0).symm) : (d2 (d4 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e21 x1 (op x1 x0)) : (d2 (op (op x1 x1) (op x1 x0)) x1) = (op x1 x0)))
  have e86 : ∀ (x0 : M), (op (d4 x0 x0) (op x0 x0)) = (d3 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h (op x0 x0))) (e64 x0).symm) : (op (d4 x0 x0) (op x0 x0)) = (op (d1 x0 x0 x0) (op x0 x0))).trans ((e25 x0 x0) : (op (d1 x0 x0 x0) (op x0 x0)) = (d3 x0 x0)))
  have e105 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op x0 (op (d1 x3 x0 x2) (op x0 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (d1 h x0 x2) (op x0 x0)))) (fun (h : M) => ⟨(op (op x0 x0) h), (e22 x0 h x2)⟩) (op (op x0 x0) (op x0 (op (d1 x3 x0 x2) (op x0 x0)))) x3 (e22 x0 (op x0 (op (d1 x3 x0 x2) (op x0 x0))) x2)
  have e106 : ∀ (x0 x1 x2 : M), (d4 (op (d1 x0 x1 x2) (op x1 x1)) x1) = x0 := fun x0 x1 x2 => (((e52 x1 (op (d1 x0 x1 x2) (op x1 x1))).symm : (d4 (op (d1 x0 x1 x2) (op x1 x1)) x1) = (op (op x1 x1) (op x1 (op (d1 x0 x1 x2) (op x1 x1))))).trans ((e105 x1 x2 x0) : (op (op x1 x1) (op x1 (op (d1 x0 x1 x2) (op x1 x1)))) = x0))
  obtain ⟨d5, e118⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d1 x0 x1 x0) (op x1 x1)) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e119 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((e25 x0 x1).symm : (d3 x0 x1) = (op (d1 x0 x1 x0) (op x1 x1))).trans ((e118 x0 x1).symm : (op (d1 x0 x1 x0) (op x1 x1)) = (d5 x0 x1)))
  have e120 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e118 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (d1 x0 x1 x0) (op x1 x1)) x1)).trans ((e106 x0 x1 x0) : (d4 (op (d1 x0 x1 x0) (op x1 x1)) x1) = x0))
  have e123 : ∀ (x1 x2 x3 : M), (d1 (d4 (op x3 (op x1 x1)) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d4 (op h (op x1 x1)) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e106 h x1 x2)⟩) (d1 (d4 (op x3 (op x1 x1)) x1) x1 x2) x3 (e106 (d4 (op x3 (op x1 x1)) x1) x1 x2)
  have e124 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 (op x1 x1)) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e123 x1 x2 x0) : (d1 (d4 (op x0 (op x1 x1)) x1) x1 x2) = x0)
  have e141 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d4 x0 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (d1 h x0 x1)) (e120 x0 x0).symm) : (d1 x0 x0 x1) = (d1 (d4 (d5 x0 x0) x0) x0 x1)).trans ((congrArg (fun (h : M) => (d1 (d4 h x0) x0 x1)) (e119 x0 x0).symm) : (d1 (d4 (d5 x0 x0) x0) x0 x1) = (d1 (d4 (d3 x0 x0) x0) x0 x1))).trans ((congrArg (fun (h : M) => (d1 (d4 h x0) x0 x1)) (e86 x0).symm) : (d1 (d4 (d3 x0 x0) x0) x0 x1) = (d1 (d4 (op (d4 x0 x0) (op x0 x0)) x0) x0 x1))).trans ((e124 (d4 x0 x0) x0 x1) : (d1 (d4 (op (d4 x0 x0) (op x0 x0)) x0) x0 x1) = (d4 x0 x0)))
  have e162 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e71 x0 x0).symm : (op x0 x0) = (d2 (d4 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e141 x0 x1).symm) : (d2 (d4 x0 x0) x0) = (d2 (d1 x0 x0 x1) x0))).trans ((e40 x0 x1) : (d2 (d1 x0 x0 x1) x0) = (op x1 x0)))
  have e183 : ∀ (x0 x1 : M), (op x0 (d4 x0 x0)) = x1 := fun x0 x1 => ((((((congrArg (fun (h : M) => (op x0 h)) (e141 x0 x0).symm) : (op x0 (d4 x0 x0)) = (op x0 (d1 x0 x0 x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e9 x0 x0 x0).symm) : (op x0 (d1 x0 x0 x0)) = (op x0 (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e162 (op x0 x0) (d1 (op (op x0 x0) x1) x0 x0))) : (op x0 (op (op x0 x0) (op x0 x0))) = (op x0 (op (d1 (op (op x0 x0) x1) x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op (d1 (op h x1) x0 x0) (op x0 x0)))) (e162 x0 x0).symm) : (op x0 (op (d1 (op (op x0 x0) x1) x0 x0) (op x0 x0))) = (op x0 (op (d1 (op (op x0 x0) x1) x0 x0) (op x0 x0))))).trans ((e22 x0 x1 x0) : (op x0 (op (d1 (op (op x0 x0) x1) x0 x0) (op x0 x0))) = x1))
  intro ua ub
  exact (e183 ua ua).symm.trans (e183 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x1) (op x2 x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
