import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x0 (op (op x0 x2) x0)) x3) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x0 (op (op x0 x2) x0)) x3) x0)) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op (op x1 (op (op x1 x2) x1)) x3) x1)) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op (op x1 (op (op x1 x2) x1)) x3) x1)) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op (op x4 x0) (op (op (op x4 x0) x2) (op x4 x0))) x3) (op x4 x0))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op (op h (op (op h x2) h)) x3) h)) x0), (e2 x0 h x2 x3)⟩) (op (op x0 (op (op (op (op x4 x0) (op (op (op x4 x0) x2) (op x4 x0))) x3) (op x4 x0))) x0) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op (op x0 (op (op x0 x0) x0)) x0) x0)) x1) := ⟨fun x0 x1 => (op (op x1 (op (op (op x0 (op (op x0 x0) x0)) x0) x0)) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op (op x0 (op (op x0 x0) x0)) x0) x0)) x1) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op x1 (op (op (op x0 (op (op x0 x0) x0)) x0) x0)) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op x0 x1)) (op x0 x1))) x1)).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op (op (op x0 x1) (op (op (op x0 x1) (op x0 x1)) (op x0 x1))) (op x0 x1)) (op x0 x1))) x1) = x0))
  have e9 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op (op (op x4 x0) x0) (op (op (op (op x4 x0) x0) x2) (op (op x4 x0) x0))) x3) (op (op x4 x0) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (op (op (op h (op (op h x2) h)) x3) h)), (e2 x0 h x2 x3)⟩) (op x0 (op (op (op (op (op x4 x0) x0) (op (op (op (op x4 x0) x0) x2) (op (op x4 x0) x0))) x3) (op (op x4 x0) x0))) x4 (e2 x0 (op (op x4 x0) x0) x2 x3)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op (op x0 (op (op x0 x0) x0)) x0) x0)) := ⟨fun x0 x1 => (op x1 (op (op (op x0 (op (op x0 x0) x0)) x0) x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e10 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op x1 (op (op (op x0 (op (op x0 x0) x0)) x0) x0)) x1) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op x1 (op (op (op x0 (op (op x0 x0) x0)) x0) x0)) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e10 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op x1 (op (op (op (op (op x0 x1) x1) (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))) (op (op x0 x1) x1)) (op (op x0 x1) x1)))).trans ((e9 x1 (op (op x0 x1) x1) (op (op x0 x1) x1) x0) : (op x1 (op (op (op (op (op x0 x1) x1) (op (op (op (op x0 x1) x1) (op (op x0 x1) x1)) (op (op x0 x1) x1))) (op (op x0 x1) x1)) (op (op x0 x1) x1))) = x0))
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op (op x0 x4) x0) x0) (op (op (op (op (op x0 x4) x0) x0) x2) (op (op (op x0 x4) x0) x0))) x3) (op (op (op x0 x4) x0) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op (op h (op (op h x2) h)) x3) h), (e2 x0 h x2 x3)⟩) (op (op (op (op (op (op x0 x4) x0) x0) (op (op (op (op (op x0 x4) x0) x0) x2) (op (op (op x0 x4) x0) x0))) x3) (op (op (op x0 x4) x0) x0)) x4 (e2 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op (op x0 (op (op x0 x0) x0)) x0) x0) := ⟨fun x0 => (op (op (op x0 (op (op x0 x0) x0)) x0) x0), fun x0 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e16 x1)) : (op (op (op x0 (d3 x1)) x0) x0) = (op (op (op x0 (op (op (op x1 (op (op x1 x1) x1)) x1) x1)) x0) x0)).trans ((e2 x0 x1 x1 x1) : (op (op (op x0 (op (op (op x1 (op (op x1 x1) x1)) x1) x1)) x0) x0) = x1))
  have e19 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0)) = x1 := fun x0 x1 => (((e16 (op (op (op x0 x1) x0) x0)) : (d3 (op (op (op x0 x1) x0) x0)) = (op (op (op (op (op (op x0 x1) x0) x0) (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0))) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0))).trans ((e15 x0 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op (op x0 x1) x0) x0) (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0))) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0)) = x1))
  have e30 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e38 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h)), (e18 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0))) x2 (e18 x0 (op (op x2 x0) x0))
  have e39 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0))) = x1 := fun x0 x1 => ((e38 x0 x1) : (op x0 (d3 (op (op x1 x0) x0))) = x1)
  have e46 : ∀ (x0 x1 : M), (op x0 (d3 x1)) = (d2 x1 x0) := fun x0 x1 => (((e13 (op x0 (d3 x1)) x0).symm : (op x0 (d3 x1)) = (d2 (op (op (op x0 (d3 x1)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e18 x0 x1)) : (d2 (op (op (op x0 (d3 x1)) x0) x0) x0) = (d2 x1 x0)))
  obtain ⟨d4, e50⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op (op x0 x0) x0) x0) := ⟨fun x0 => (op (op (op x0 x0) x0) x0), fun x0 => rfl⟩
  have e52 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e50 x0)) : (d3 (d4 x0)) = (d3 (op (op (op x0 x0) x0) x0))).trans ((e19 x0 x0) : (d3 (op (op (op x0 x0) x0) x0)) = x0))
  have e87 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op h x2)) x0) x0)) (e39 (op x2 (op (op x2 x0) x2)) x1).symm) : (op (op (op x0 (op x1 x2)) x0) x0) = (op (op (op x0 (op (op (op x2 (op (op x2 x0) x2)) (d3 (op (op x1 (op x2 (op (op x2 x0) x2))) (op x2 (op (op x2 x0) x2))))) x2)) x0) x0)).trans ((e2 x0 x2 x0 (d3 (op (op x1 (op x2 (op (op x2 x0) x2))) (op x2 (op (op x2 x0) x2))))) : (op (op (op x0 (op (op (op x2 (op (op x2 x0) x2)) (d3 (op (op x1 (op x2 (op (op x2 x0) x2))) (op x2 (op (op x2 x0) x2))))) x2)) x0) x0) = x2))
  have e115 : ∀ (x0 x1 : M), (d2 (d4 x0) x1) = (op x1 x0) := fun x0 x1 => (((e46 x1 (d4 x0)).symm : (d2 (d4 x0) x1) = (op x1 (d3 (d4 x0)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e52 x0)) : (op x1 (d3 (d4 x0))) = (op x1 x0)))
  have e131 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (d4 x1) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e115 x1 x0).symm) : (op (op x0 x1) x0) = (op (d2 (d4 x1) x0) x0)).trans ((e30 (d4 x1) x0) : (op (d2 (d4 x1) x0) x0) = (d1 (d4 x1) x0)))
  have e502 : ∀ (x0 x1 : M), (d4 (op x0 x1)) = x1 := fun x0 x1 => ((((e6 (d4 (op x0 x1)) x0).symm : (d4 (op x0 x1)) = (op (d1 (d4 (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e131 x0 (op x0 x1)).symm) : (op (d1 (d4 (op x0 x1)) x0) x0) = (op (op (op x0 (op x0 x1)) x0) x0))).trans ((e87 x0 x0 x1) : (op (op (op x0 (op x0 x1)) x0) x0) = x1))
  have e505 : ∀ (x0 x1 : M), (d4 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h)) (e6 x0 x1).symm) : (d4 x0) = (d4 (op (d1 x0 x1) x1))).trans ((e502 (d1 x0 x1) x1) : (d4 (op (d1 x0 x1) x1)) = x1))
  intro ua ub
  exact (e505 ua ua).symm.trans (e505 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x0 (op (op x0 x2) x0)) x3) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
