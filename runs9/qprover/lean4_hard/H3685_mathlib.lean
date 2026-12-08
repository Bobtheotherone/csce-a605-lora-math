import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 x1)) (op (op x0 (op (op x2 x1) x1)) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 x1)) (op (op x0 (op (op x2 x1) x1)) x1)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x0)) (op (op x1 (op (op x2 x0) x0)) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op x0 x0)) (op (op x1 (op (op x2 x0) x0)) x0)) = x1)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) x2)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x2)), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x2)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e10 x0 x1 x2).symm : (op x0 (op (op x1 x2) x2)) = (d1 x0 x1 x2))
  have e18 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x0)) (op (d1 x1 x2 x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) (op h x0))) (e11 x1 x2 x0).symm) : (op (op x0 (op x0 x0)) (op (d1 x1 x2 x0) x0)) = (op (op x0 (op x0 x0)) (op (op x1 (op (op x2 x0) x0)) x0))).trans ((e4 x0 x1 x2) : (op (op x0 (op x0 x0)) (op (op x1 (op (op x2 x0) x0)) x0)) = x1))
  have e19 : ∀ (x0 x2 x3 : M), (op (d1 (op (op x0 (op x0 x0)) x3) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 (op x0 x0)) h)) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e18 x0 h x2)⟩) (op (d1 (op (op x0 (op x0 x0)) x3) x2 x0) x0) x3 (e18 x0 (op (op x0 (op x0 x0)) x3) x2)
  obtain ⟨d2, e20⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (d2 (op (op x0 (op x0 x0)) x1) x0) = x1 := fun x0 x1 => (((e20 (op (op x0 (op x0 x0)) x1) x0) : (d2 (op (op x0 (op x0 x0)) x1) x0) = (op (d1 (op (op x0 (op x0 x0)) x1) (op (op x0 (op x0 x0)) x1) x0) x0)).trans ((e19 x0 (op (op x0 (op x0 x0)) x1) x1) : (op (d1 (op (op x0 (op x0 x0)) x1) (op (op x0 (op x0 x0)) x1) x0) x0) = x1))
  have e24 : ∀ (x0 x1 x2 : M), (op (d1 (op (op x0 (op x0 x0)) x1) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e19 x0 x2 x1) : (op (d1 (op (op x0 (op x0 x0)) x1) x2 x0) x0) = x1)
  have e33 : ∀ (x0 x2 : M), (op (op x0 (op x0 x0)) (d2 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x0)) h), (e23 x0 h)⟩) (op (op x0 (op x0 x0)) (d2 x2 x0)) x2 (e23 x0 (d2 x2 x0))
  obtain ⟨d3, e34⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e35 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) x1) = (d3 x1 x0) := fun x0 x1 => ((e34 x1 x0).symm : (op (op x0 (op x0 x0)) x1) = (d3 x1 x0))
  have e37 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e34 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op x1 (op x1 x1)) (d2 x0 x1))).trans ((e33 x1 x0) : (op (op x1 (op x1 x1)) (d2 x0 x1)) = x0))
  have e40 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d2 x0 x2) := fun x0 x1 x2 => (((e23 x2 (op (d1 x0 x1 x2) x2)).symm : (op (d1 x0 x1 x2) x2) = (d2 (op (op x2 (op x2 x2)) (op (d1 x0 x1 x2) x2)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e18 x2 x0 x1)) : (d2 (op (op x2 (op x2 x2)) (op (d1 x0 x1 x2) x2)) x2) = (d2 x0 x2)))
  have e50 : ∀ (x0 x1 x2 : M), (op (d1 (d3 x0 x1) x2 x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 h x2 x1) x1)) (e35 x1 x0).symm) : (op (d1 (d3 x0 x1) x2 x1) x1) = (op (d1 (op (op x1 (op x1 x1)) x0) x2 x1) x1)).trans ((e24 x1 x0 x2) : (op (d1 (op (op x1 (op x1 x1)) x0) x2 x1) x1) = x0))
  have e51 : ∀ (x1 x2 x3 : M), (d1 (d3 (op x3 x1) x1) x2 x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x1)) (fun (h : M) => ⟨(d1 (d3 h x1) x2 x1), (e50 h x1 x2)⟩) (d1 (d3 (op x3 x1) x1) x2 x1) x3 (e50 (op x3 x1) x1 x2)
  obtain ⟨d4, e52⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (d3 x0 x1) x0 x1) := ⟨fun x0 x1 => (d1 (d3 x0 x1) x0 x1), fun x0 x1 => rfl⟩
  have e54 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e52 x0 x1)) : (op (d4 x0 x1) x1) = (op (d1 (d3 x0 x1) x0 x1) x1)).trans ((e50 x0 x1 x0) : (op (d1 (d3 x0 x1) x0 x1) x1) = x0))
  have e55 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = x0 := fun x0 x1 => (((e52 (op x0 x1) x1) : (d4 (op x0 x1) x1) = (d1 (d3 (op x0 x1) x1) (op x0 x1) x1)).trans ((e51 x1 (op x0 x1) x0) : (d1 (d3 (op x0 x1) x1) (op x0 x1) x1) = x0))
  have e62 : ∀ (x0 x1 x2 : M), (d1 (d4 x0 (op (op x1 x2) x2)) x1 x2) = x0 := fun x0 x1 x2 => (((e11 (d4 x0 (op (op x1 x2) x2)) x1 x2).symm : (d1 (d4 x0 (op (op x1 x2) x2)) x1 x2) = (op (d4 x0 (op (op x1 x2) x2)) (op (op x1 x2) x2))).trans ((e54 x0 (op (op x1 x2) x2)) : (op (d4 x0 (op (op x1 x2) x2)) (op (op x1 x2) x2)) = x0))
  have e67 : ∀ (x0 x1 : M), (op x0 (op x0 x0)) = (d4 (d3 x1 x0) x1) := fun x0 x1 => (((e55 (op x0 (op x0 x0)) x1).symm : (op x0 (op x0 x0)) = (d4 (op (op x0 (op x0 x0)) x1) x1)).trans ((congrArg (fun (h : M) => (d4 h x1)) (e35 x0 x1)) : (d4 (op (op x0 (op x0 x0)) x1) x1) = (d4 (d3 x1 x0) x1)))
  have e97 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 (d2 x0 x2) x2) := fun x0 x1 x2 => (((e55 (d1 x0 x1 x2) x2).symm : (d1 x0 x1 x2) = (d4 (op (d1 x0 x1 x2) x2) x2)).trans ((congrArg (fun (h : M) => (d4 h x2)) (e40 x0 x1 x2)) : (d4 (op (d1 x0 x1 x2) x2) x2) = (d4 (d2 x0 x2) x2)))
  have e105 : ∀ (x0 x1 : M), (op x0 (op x0 x0)) = (d4 x1 (d2 x1 x0)) := fun x0 x1 => (((e67 x0 (d2 x1 x0)) : (op x0 (op x0 x0)) = (d4 (d3 (d2 x1 x0) x0) (d2 x1 x0))).trans ((congrArg (fun (h : M) => (d4 h (d2 x1 x0))) (e37 x1 x0)) : (d4 (d3 (d2 x1 x0) x0) (d2 x1 x0)) = (d4 x1 (d2 x1 x0))))
  have e118 : ∀ (x0 x1 x2 : M), (d4 (d3 x0 x1) x0) = (d4 x2 (d2 x2 x1)) := fun x0 x1 x2 => (((e67 x1 x0).symm : (d4 (d3 x0 x1) x0) = (op x1 (op x1 x1))).trans ((e105 x1 x2) : (op x1 (op x1 x1)) = (d4 x2 (d2 x2 x1))))
  have e155 : ∀ (x0 x1 x2 : M), (d4 (d2 (d4 x0 (op x1 x2)) x2) x2) = x0 := fun x0 x1 x2 => ((((e97 (d4 x0 (op x1 x2)) (d4 x1 x2) x2).symm : (d4 (d2 (d4 x0 (op x1 x2)) x2) x2) = (d1 (d4 x0 (op x1 x2)) (d4 x1 x2) x2)).trans ((congrArg (fun (h : M) => (d1 (d4 x0 (op h x2)) (d4 x1 x2) x2)) (e54 x1 x2).symm) : (d1 (d4 x0 (op x1 x2)) (d4 x1 x2) x2) = (d1 (d4 x0 (op (op (d4 x1 x2) x2) x2)) (d4 x1 x2) x2))).trans ((e62 x0 (d4 x1 x2) x2) : (d1 (d4 x0 (op (op (d4 x1 x2) x2) x2)) (d4 x1 x2) x2) = x0))
  have e224 : ∀ (x0 x1 x2 : M), (d4 (d2 (d4 x0 x1) x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 (d2 (d4 x0 h) x2) x2)) (e54 x1 x2).symm) : (d4 (d2 (d4 x0 x1) x2) x2) = (d4 (d2 (d4 x0 (op (d4 x1 x2) x2)) x2) x2)).trans ((e155 x0 (d4 x1 x2) x2) : (d4 (d2 (d4 x0 (op (d4 x1 x2) x2)) x2) x2) = x0))
  have e327 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => ((((e224 (d3 x0 x1) x0 x0).symm : (d3 x0 x1) = (d4 (d2 (d4 (d3 x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d4 (d2 h x0) x0)) (e118 x0 x1 x2)) : (d4 (d2 (d4 (d3 x0 x1) x0) x0) x0) = (d4 (d2 (d4 x2 (d2 x2 x1)) x0) x0))).trans ((e224 x2 (d2 x2 x1) x0) : (d4 (d2 (d4 x2 (d2 x2 x1)) x0) x0) = x2))
  intro ua ub
  exact (e327 ua ua ua).symm.trans (e327 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op x1 x1)) (op (op x0 (op (op x2 x1) x1)) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
