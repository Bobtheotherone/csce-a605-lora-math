import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x1) (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x1) (op x2 x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (op (op x1 x0) (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 x0) (op x0 (op (op (op x1 x0) (op x2 x1)) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op x2 x0)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op x2 x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x1) (op x2 x0)) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 (op (d1 x1 x0 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x0) (op x0 (op h x0)))) (e9 x1 x0 x2).symm) : (op (op x0 x0) (op x0 (op (d1 x1 x0 x2) x0))) = (op (op x0 x0) (op x0 (op (op (op x1 x0) (op x2 x1)) x0)))).trans ((e4 x0 x1 x2) : (op (op x0 x0) (op x0 (op (op (op x1 x0) (op x2 x1)) x0))) = x1))
  have e17 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op (op x0 x0) x3) x0 x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op x0 (op (d1 h x0 x2) x0)), (e16 x0 h x2)⟩) (op x0 (op (d1 (op (op x0 x0) x3) x0 x2) x0)) x3 (e16 x0 (op (op x0 x0) x3) x2)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x1 x0) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x1 x0) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e18 (op (op x0 x0) x1) x0) : (d2 (op (op x0 x0) x1) x0) = (op x0 (op (d1 (op (op x0 x0) x1) x0 (op (op x0 x0) x1)) x0))).trans ((e17 x0 (op (op x0 x0) x1) x1) : (op x0 (op (d1 (op (op x0 x0) x1) x0 (op (op x0 x0) x1)) x0)) = x1))
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 (op (op x0 x0) x1) x0 x2) x0)) = x1 := fun x0 x1 x2 => ((e17 x0 x2 x1) : (op x0 (op (d1 (op (op x0 x0) x1) x0 x2) x0)) = x1)
  obtain ⟨d3, e24⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d3 x0 x1) := fun x0 x1 => ((e24 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d3 x0 x1))
  have e40 : ∀ (x0 x1 : M), (d2 (d1 x0 x0 x1) x0) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x0 x1).symm) : (d2 (d1 x0 x0 x1) x0) = (d2 (op (op x0 x0) (op x1 x0)) x0)).trans ((e21 x0 (op x1 x0)) : (d2 (op (op x0 x0) (op x1 x0)) x0) = (op x1 x0)))
  obtain ⟨d4, e51⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 x1) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e52 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = (d4 x1 x0) := fun x0 x1 => ((e51 x1 x0).symm : (op (op x0 x0) (op x0 x1)) = (d4 x1 x0))
  have e67 : ∀ (x0 : M), (d1 x0 x0 x0) = (d4 x0 x0) := fun x0 => (((e9 x0 x0 x0).symm : (d1 x0 x0 x0) = (op (op x0 x0) (op x0 x0))).trans ((e52 x0 x0) : (op (op x0 x0) (op x0 x0)) = (d4 x0 x0)))
  have e74 : ∀ (x0 x1 : M), (d2 (d4 x0 x1) x1) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e52 x1 x0).symm) : (d2 (d4 x0 x1) x1) = (d2 (op (op x1 x1) (op x1 x0)) x1)).trans ((e21 x1 (op x1 x0)) : (d2 (op (op x1 x1) (op x1 x0)) x1) = (op x1 x0)))
  have e85 : ∀ (x0 : M), (op (d4 x0 x0) x0) = (d3 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e67 x0).symm) : (op (d4 x0 x0) x0) = (op (d1 x0 x0 x0) x0)).trans ((e25 x0 x0) : (op (d1 x0 x0 x0) x0) = (d3 x0 x0)))
  have e92 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op x0 (op (d1 x3 x0 x2) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (d1 h x0 x2) x0))) (fun (h : M) => ⟨(op (op x0 x0) h), (e22 x0 h x2)⟩) (op (op x0 x0) (op x0 (op (d1 x3 x0 x2) x0))) x3 (e22 x0 (op x0 (op (d1 x3 x0 x2) x0)) x2)
  have e93 : ∀ (x0 x1 x2 : M), (d4 (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((e52 x1 (op (d1 x0 x1 x2) x1)).symm : (d4 (op (d1 x0 x1 x2) x1) x1) = (op (op x1 x1) (op x1 (op (d1 x0 x1 x2) x1)))).trans ((e92 x1 x2 x0) : (op (op x1 x1) (op x1 (op (d1 x0 x1 x2) x1))) = x0))
  obtain ⟨d5, e104⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e105 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((e25 x0 x1).symm : (d3 x0 x1) = (op (d1 x0 x1 x0) x1)).trans ((e104 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d5 x0 x1)))
  have e106 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e104 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (d1 x0 x1 x0) x1) x1)).trans ((e93 x0 x1 x0) : (d4 (op (d1 x0 x1 x0) x1) x1) = x0))
  have e109 : ∀ (x1 x2 x3 : M), (d1 (d4 (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d4 (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e93 h x1 x2)⟩) (d1 (d4 (op x3 x1) x1) x1 x2) x3 (e93 (d4 (op x3 x1) x1) x1 x2)
  have e110 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e109 x1 x2 x0) : (d1 (d4 (op x0 x1) x1) x1 x2) = x0)
  have e125 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d4 x0 x0) := fun x0 x1 => (((((congrArg (fun (h : M) => (d1 h x0 x1)) (e106 x0 x0).symm) : (d1 x0 x0 x1) = (d1 (d4 (d5 x0 x0) x0) x0 x1)).trans ((congrArg (fun (h : M) => (d1 (d4 h x0) x0 x1)) (e105 x0 x0).symm) : (d1 (d4 (d5 x0 x0) x0) x0 x1) = (d1 (d4 (d3 x0 x0) x0) x0 x1))).trans ((congrArg (fun (h : M) => (d1 (d4 h x0) x0 x1)) (e85 x0).symm) : (d1 (d4 (d3 x0 x0) x0) x0 x1) = (d1 (d4 (op (d4 x0 x0) x0) x0) x0 x1))).trans ((e110 (d4 x0 x0) x0 x1) : (d1 (d4 (op (d4 x0 x0) x0) x0) x0 x1) = (d4 x0 x0)))
  have e147 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e74 x0 x0).symm : (op x0 x0) = (d2 (d4 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e125 x0 x1).symm) : (d2 (d4 x0 x0) x0) = (d2 (d1 x0 x0 x1) x0))).trans ((e40 x0 x1) : (d2 (d1 x0 x0 x1) x0) = (op x1 x0)))
  have e163 : ∀ (x0 x1 : M), (op x0 (op x0 x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e147 x0 (d1 (op (op x0 x0) x1) x0 x0))) : (op x0 (op x0 x0)) = (op x0 (op (d1 (op (op x0 x0) x1) x0 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 (op (d1 (op h x1) x0 x0) x0))) (e147 x0 x0).symm) : (op x0 (op (d1 (op (op x0 x0) x1) x0 x0) x0)) = (op x0 (op (d1 (op (op x0 x0) x1) x0 x0) x0)))).trans ((e22 x0 x1 x0) : (op x0 (op (d1 (op (op x0 x0) x1) x0 x0) x0)) = x1))
  intro ua ub
  exact (e163 ua ua).symm.trans (e163 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op x1 (op (op (op x0 x1) (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
