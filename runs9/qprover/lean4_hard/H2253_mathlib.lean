import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x2 (op x0 x1)) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x2 (op x0 x1)) (op x0 x0)) x1))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 (op x2 x0)) (op x2 x2)) x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op x0 (op (op (op x1 (op x2 x0)) (op x2 x2)) x0))) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op x0 (op (op (op x1 (op (op x0 x3) x0)) (op (op x0 x3) (op x0 x3))) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op x1 (op h x0)) (op h h)) x0)), (e2 x0 x1 h)⟩) (op x0 (op (op (op x1 (op (op x0 x3) x0)) (op (op x0 x3) (op x0 x3))) x0)) x3 (e2 x0 x1 (op x0 x3))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x0 (op x0 x1)) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op x0 (op x0 x1)) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op x1 (op x1 x0)) (op x1 x1)) x0)))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op (op (op x1 (op x1 x0)) (op x1 x1)) x0))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op x0 x1) (op (op x0 x1) x0)) (op (op x0 x1) (op x0 x1))) x0))).trans ((e3 x0 (op x0 x1) x1) : (op x0 (op (op (op (op x0 x1) (op (op x0 x1) x0)) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x0 (op x0 x1)) (op x0 x0)) x1) := ⟨fun x0 x1 => (op (op (op x0 (op x0 x1)) (op x0 x0)) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op (op (op x1 (op x1 x0)) (op x1 x1)) x0)))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op (op (op x1 (op x1 x0)) (op x1 x1)) x0))) = x1))
  have e15 : ∀ (x0 x1 x3 : M), (op (op x1 (op (op x0 (op x0 (op x3 x0))) x0)) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op (op x1 (op h x0)) (op h h)), (e2 x0 x1 h)⟩) (op (op x1 (op (op x0 (op x0 (op x3 x0))) x0)) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) x3 (e2 x0 x1 (op x0 (op x0 (op x3 x0))))
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op x0 x1)) (op x0 x0)) := ⟨fun x0 x1 => (op (op x0 (op x0 x1)) (op x0 x0)), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (op x0 x0)) = (d3 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (op x0 (op x0 x1)) (op x0 x0)) = (d3 x0 x1))
  have e18 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1 x0) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e16 x1 x0)) : (op x0 (op x0 (op (d3 x1 x0) x0))) = (op x0 (op x0 (op (op (op x1 (op x1 x0)) (op x1 x1)) x0)))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op (op (op x1 (op x1 x0)) (op x1 x1)) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0))) x0) = x1 := fun x0 x1 => (((e16 (op x0 (op x0 (op x1 x0))) x0) : (d3 (op x0 (op x0 (op x1 x0))) x0) = (op (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) x0)) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))).trans ((e15 x0 (op x0 (op x0 (op x1 x0))) x1) : (op (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) x0)) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) = x1))
  have e38 : ∀ (x0 x2 : M), (op (d3 (op x0 (op x0 x2)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d3 h x0) x0), (e18 x0 h)⟩) (op (d3 (op x0 (op x0 x2)) x0) x0) x2 (e18 x0 (op x0 (op x0 x2)))
  have e39 : ∀ (x0 x1 : M), (op (d3 (op x0 (op x0 x1)) x0) x0) = x1 := fun x0 x1 => ((e38 x0 x1) : (op (d3 (op x0 (op x0 x1)) x0) x0) = x1)
  have e51 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x1 x1)) = (d3 x1 x2) := fun x0 x1 x2 => (((e19 x2 (op (op x0 (op x1 x2)) (op x1 x1))).symm : (op (op x0 (op x1 x2)) (op x1 x1)) = (d3 (op x2 (op x2 (op (op (op x0 (op x1 x2)) (op x1 x1)) x2))) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e2 x2 x0 x1)) : (d3 (op x2 (op x2 (op (op (op x0 (op x1 x2)) (op x1 x1)) x2))) x2) = (d3 x1 x2)))
  have e71 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e12 x1 x0).symm) : (op x0 (op x1 x1)) = (op (op x1 (op x1 (d2 x0 x1))) (op x1 x1))).trans ((e17 x1 (d2 x0 x1)) : (op (op x1 (op x1 (d2 x0 x1))) (op x1 x1)) = (d3 x1 (d2 x0 x1))))
  have e87 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 (op x1 x0)) x1))) (e39 x1 x0).symm) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1))).trans ((e7 (d3 (op x1 (op x1 x0)) x1) x1) : (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e118 : ∀ (x0 x2 : M), (d3 (op (d1 x0 x2) (op (d1 x0 x2) x0)) (d1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d3 (op h (op h x0)) h), (e87 x0 h)⟩) (d3 (op (d1 x0 x2) (op (d1 x0 x2) x0)) (d1 x0 x2)) x2 (e87 x0 (d1 x0 x2))
  obtain ⟨d5, e119⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (d3 (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e121 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e119 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op x1 (op x1 x0)) x1))).trans ((e87 x0 x1) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e122 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e119 (d1 x0 x1) x0) : (d5 (d1 x0 x1) x0) = (d3 (op (d1 x0 x1) (op (d1 x0 x1) x0)) (d1 x0 x1))).trans ((e118 x0 x1) : (d3 (op (d1 x0 x1) (op (d1 x0 x1) x0)) (d1 x0 x1)) = x1))
  have e128 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e121 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d1 x1 (d5 x0 x1)))).trans ((e6 (d5 x0 x1) x1) : (op (d5 x0 x1) (d1 x1 (d5 x0 x1))) = x1))
  have e131 : ∀ (x0 x1 : M), (d5 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x1 x0))) (e7 x1 x0).symm) : (d5 x0 (op x1 x0)) = (d5 (d1 (op x1 x0) x1) (op x1 x0))).trans ((e122 (op x1 x0) x1) : (d5 (d1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e146 : ∀ (x0 x1 : M), (d5 (op x0 x0) (d3 x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (op x0 x0) h)) (e71 x1 x0).symm) : (d5 (op x0 x0) (d3 x0 (d2 x1 x0))) = (d5 (op x0 x0) (op x1 (op x0 x0)))).trans ((e131 (op x0 x0) x1) : (d5 (op x0 x0) (op x1 (op x0 x0))) = x1))
  have e309 : ∀ (x0 x1 x2 : M), (d3 x0 (d2 (op x1 (op x0 x2)) x0)) = (d3 x0 x2) := fun x0 x1 x2 => (((e71 (op x1 (op x0 x2)) x0).symm : (d3 x0 (d2 (op x1 (op x0 x2)) x0)) = (op (op x1 (op x0 x2)) (op x0 x0))).trans ((e51 x1 x0 x2) : (op (op x1 (op x0 x2)) (op x0 x0)) = (d3 x0 x2)))
  have e321 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 (d2 x2 x0)) := fun x0 x1 x2 => (((e309 x0 (d5 (op x0 x1) x2) x1).symm : (d3 x0 x1) = (d3 x0 (d2 (op (d5 (op x0 x1) x2) (op x0 x1)) x0))).trans ((congrArg (fun (h : M) => (d3 x0 (d2 h x0))) (e128 (op x0 x1) x2)) : (d3 x0 (d2 (op (d5 (op x0 x1) x2) (op x0 x1)) x0)) = (d3 x0 (d2 x2 x0))))
  have e341 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e146 x0 x0).symm : x0 = (d5 (op x0 x0) (d3 x0 (d2 x0 x0)))).trans ((congrArg (fun (h : M) => (d5 (op x0 x0) h)) (e321 x0 (d2 x1 x0) x0).symm) : (d5 (op x0 x0) (d3 x0 (d2 x0 x0))) = (d5 (op x0 x0) (d3 x0 (d2 x1 x0))))).trans ((e146 x0 x1) : (d5 (op x0 x0) (d3 x0 (d2 x1 x0))) = x1))
  intro ua ub
  exact (e341 ua ua).symm.trans (e341 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x2 (op x0 x1)) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
