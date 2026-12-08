import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x1 x2) x1)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x1 x2) x1)) x0)) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op (op x0 x2) x0)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op (op x0 x2) x0)) x1)) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op x3 x0) (op (op x0 x2) x0)) (op x3 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h (op (op x0 x2) x0)) h)) x0), (e2 x0 h x2)⟩) (op (op x0 (op (op (op x3 x0) (op (op x0 x2) x0)) (op x3 x0))) x0) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 (op (op x1 x0) x1)) x0)) x1) := ⟨fun x0 x1 => (op (op x1 (op (op x0 (op (op x1 x0) x1)) x0)) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 (op (op x1 x0) x1)) x0)) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 (op (op x0 (op (op x1 x0) x1)) x0)) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op (op x1 (op x0 x1)) x1)) (op x0 x1))) x1)).trans ((e3 x1 (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op (op x1 (op x0 x1)) x1)) (op x0 x1))) x1) = x0))
  have e15 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x3) x0) x0) (op (op x0 x2) x0)) (op (op (op x0 x3) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op h (op (op x0 x2) x0)) h), (e2 x0 h x2)⟩) (op (op (op (op (op x0 x3) x0) x0) (op (op x0 x2) x0)) (op (op (op x0 x3) x0) x0)) x3 (e2 x0 (op (op (op x0 x3) x0) x0) x2)
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op (op x1 x0) x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op (op x1 x0) x1)) x0), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0) x0) = x1 := fun x0 x1 => (((e16 (op (op (op x0 x1) x0) x0) x0) : (d3 (op (op (op x0 x1) x0) x0) x0) = (op (op (op (op (op x0 x1) x0) x0) (op (op x0 (op (op (op x0 x1) x0) x0)) x0)) (op (op (op x0 x1) x0) x0))).trans ((e15 x0 (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op x0 x1) x0) x0) (op (op x0 (op (op (op x0 x1) x0) x0)) x0)) (op (op (op x0 x1) x0) x0)) = x1))
  have e46 : ∀ (x0 x2 : M), (op (op (op x0 (d3 x2 x0)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op (op x0 h) x0) x0), (e19 x0 h)⟩) (op (op (op x0 (d3 x2 x0)) x0) x0) x2 (e19 x0 (d3 x2 x0))
  obtain ⟨d4, e47⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d4 x1 x0) := fun x0 x1 => ((e47 x1 x0).symm : (op (op (op x0 x1) x0) x0) = (d4 x1 x0))
  have e50 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e47 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (op x1 (d3 x0 x1)) x1) x1)).trans ((e46 x1 x0) : (op (op (op x1 (d3 x0 x1)) x1) x1) = x0))
  have e51 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x2) x1)) x0) = (d3 x0 x1) := fun x0 x1 x2 => (((e19 x1 (op (op x0 (op (op x1 x2) x1)) x0)).symm : (op (op x0 (op (op x1 x2) x1)) x0) = (d3 (op (op (op x1 (op (op x0 (op (op x1 x2) x1)) x0)) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e2 x1 x0 x2)) : (d3 (op (op (op x1 (op (op x0 (op (op x1 x2) x1)) x0)) x1) x1) x1) = (d3 x0 x1)))
  have e63 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e7 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e48 x0 x1)) : (d1 (op (op (op x0 x1) x0) x0) x0) = (d1 (d4 x1 x0) x0)))
  obtain ⟨d5, e114⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e115 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = (d5 x1 x0) := fun x0 x1 => ((e114 x1 x0).symm : (d3 (op (op x0 x1) x1) x1) = (d5 x1 x0))
  have e127 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d5 x1 (d1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e6 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e115 (d1 x0 x1) x1) : (d3 (op (op (d1 x0 x1) x1) x1) x1) = (d5 x1 (d1 x0 x1))))
  have e156 : ∀ (x0 x1 : M), (d4 (d5 x0 (d1 x1 x0)) x0) = (op x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x0)) (e127 x1 x0).symm) : (d4 (d5 x0 (d1 x1 x0)) x0) = (d4 (d3 (op x1 x0) x0) x0)).trans ((e50 (op x1 x0) x0) : (d4 (d3 (op x1 x0) x0) x0) = (op x1 x0)))
  have e209 : ∀ (x0 x1 x2 : M), (d1 (d4 (d1 (d4 x0 x1) x1) x2) x2) = (d3 x2 x1) := fun x0 x1 x2 => ((((e63 x2 (d1 (d4 x0 x1) x1)).symm : (d1 (d4 (d1 (d4 x0 x1) x1) x2) x2) = (op (op x2 (d1 (d4 x0 x1) x1)) x2)).trans ((congrArg (fun (h : M) => (op (op x2 h) x2)) (e63 x1 x0).symm) : (op (op x2 (d1 (d4 x0 x1) x1)) x2) = (op (op x2 (op (op x1 x0) x1)) x2))).trans ((e51 x2 x1 x0) : (op (op x2 (op (op x1 x0) x1)) x2) = (d3 x2 x1)))
  have e217 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d1 (d4 x2 x0) x0) := fun x0 x1 x2 => ((((e209 (d5 x1 (d1 x2 x1)) x1 x0).symm : (d3 x0 x1) = (d1 (d4 (d1 (d4 (d5 x1 (d1 x2 x1)) x1) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 (d4 (d1 h x1) x0) x0)) (e156 x1 x2)) : (d1 (d4 (d1 (d4 (d5 x1 (d1 x2 x1)) x1) x1) x0) x0) = (d1 (d4 (d1 (op x2 x1) x1) x0) x0))).trans ((congrArg (fun (h : M) => (d1 (d4 h x0) x0)) (e7 x2 x1)) : (d1 (d4 (d1 (op x2 x1) x1) x0) x0) = (d1 (d4 x2 x0) x0)))
  have e234 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => ((((e217 x0 x1 (d5 x0 (d1 x2 x0))) : (d3 x0 x1) = (d1 (d4 (d5 x0 (d1 x2 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e156 x0 x2)) : (d1 (d4 (d5 x0 (d1 x2 x0)) x0) x0) = (d1 (op x2 x0) x0))).trans ((e7 x2 x0) : (d1 (op x2 x0) x0) = x2))
  intro ua ub
  exact (e234 ua ua ua).symm.trans (e234 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x1 x2) x1)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
