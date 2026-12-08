import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op (op x2 x3) (op x0 x1)) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op (op x2 x3) (op x0 x1)) x0)) x1))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op x1 (op (op (op x2 x3) (op x1 x0)) x1)) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op (op x1 (op (op (op x2 x3) (op x1 x0)) x1)) x0))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op (op x0 x4) (op (op (op x2 x3) (op (op x0 x4) x0)) (op x0 x4))) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op h (op (op (op x2 x3) (op h x0)) h)) x0)), (e2 x0 h x2 x3)⟩) (op x0 (op (op (op x0 x4) (op (op (op x2 x3) (op (op x0 x4) x0)) (op x0 x4))) x0)) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 (op (op (op x0 x0) (op x0 x1)) x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op x0 (op (op (op x0 x0) (op x0 x1)) x0)) x1)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op x1 (op (op (op x1 x1) (op x1 x0)) x1)) x0)))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 (op (op (op x1 x1) (op x1 x0)) x1)) x0))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x0)) (op x0 x1))) x0))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x0)) (op x0 x1))) x0)) = x1))
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x0 (op x4 x0))) (op (op (op x2 x3) (op (op x0 (op x0 (op x4 x0))) x0)) (op x0 (op x0 (op x4 x0))))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op h (op (op (op x2 x3) (op h x0)) h)), (e2 x0 h x2 x3)⟩) (op (op x0 (op x0 (op x4 x0))) (op (op (op x2 x3) (op (op x0 (op x0 (op x4 x0))) x0)) (op x0 (op x0 (op x4 x0))))) x4 (e2 x0 (op x0 (op x0 (op x4 x0))) x2 x3)
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op (op (op x0 x0) (op x0 x1)) x0)) := ⟨fun x0 x1 => (op x0 (op (op (op x0 x0) (op x0 x1)) x0)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1 x0) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e16 x1 x0)) : (op x0 (op x0 (op (d3 x1 x0) x0))) = (op x0 (op x0 (op (op x1 (op (op (op x1 x1) (op x1 x0)) x1)) x0)))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x0 (op (op x1 (op (op (op x1 x1) (op x1 x0)) x1)) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0))) x0) = x1 := fun x0 x1 => (((e16 (op x0 (op x0 (op x1 x0))) x0) : (d3 (op x0 (op x0 (op x1 x0))) x0) = (op (op x0 (op x0 (op x1 x0))) (op (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))) (op (op x0 (op x0 (op x1 x0))) x0)) (op x0 (op x0 (op x1 x0)))))).trans ((e15 x0 (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))) x1) : (op (op x0 (op x0 (op x1 x0))) (op (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))) (op (op x0 (op x0 (op x1 x0))) x0)) (op x0 (op x0 (op x1 x0))))) = x1))
  have e39 : ∀ (x0 x2 : M), (op (d3 (op x0 (op x0 x2)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d3 h x0) x0), (e18 x0 h)⟩) (op (d3 (op x0 (op x0 x2)) x0) x0) x2 (e18 x0 (op x0 (op x0 x2)))
  have e40 : ∀ (x0 x1 : M), (op (d3 (op x0 (op x0 x1)) x0) x0) = x1 := fun x0 x1 => ((e39 x0 x1) : (op (d3 (op x0 (op x0 x1)) x0) x0) = x1)
  have e47 : ∀ (x0 x2 : M), (op x0 (op x0 (op (d3 x2 x0) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op x0 (op x0 (op h x0))), (e19 x0 h)⟩) (op x0 (op x0 (op (d3 x2 x0) x0))) x2 (e19 x0 (d3 x2 x0))
  obtain ⟨d4, e48⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d4 x1 x0) := fun x0 x1 => ((e48 x1 x0).symm : (op x0 (op x0 (op x1 x0))) = (d4 x1 x0))
  have e51 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e48 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op x1 (op x1 (op (d3 x0 x1) x1)))).trans ((e47 x1 x0) : (op x1 (op x1 (op (d3 x0 x1) x1))) = x0))
  have e52 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op (op x1 x2) (op x0 x3)) x0)) = (d3 x0 x3) := fun x0 x1 x2 x3 => (((e19 x3 (op x0 (op (op (op x1 x2) (op x0 x3)) x0))).symm : (op x0 (op (op (op x1 x2) (op x0 x3)) x0)) = (d3 (op x3 (op x3 (op (op x0 (op (op (op x1 x2) (op x0 x3)) x0)) x3))) x3)).trans ((congrArg (fun (h : M) => (d3 h x3)) (e2 x3 x0 x1 x2)) : (d3 (op x3 (op x3 (op (op x0 (op (op (op x1 x2) (op x0 x3)) x0)) x3))) x3) = (d3 x0 x3)))
  have e63 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e7 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (op x0 (op x0 (op x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e49 x0 x1)) : (d1 (op x0 (op x0 (op x1 x0))) x0) = (d1 (d4 x1 x0) x0)))
  have e75 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 (op x1 x0)) x1))) (e40 x1 x0).symm) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1))).trans ((e7 (d3 (op x1 (op x1 x0)) x1) x1) : (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1)) = x1))
  obtain ⟨d5, e112⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (d3 (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e113 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = (d5 x0 x1) := fun x0 x1 => ((e112 x0 x1).symm : (d3 (op x0 (op x0 x1)) x0) = (d5 x0 x1))
  have e114 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e112 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op x1 (op x1 x0)) x1))).trans ((e75 x0 x1) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e119 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e114 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d1 x1 (d5 x0 x1)))).trans ((e6 (d5 x0 x1) x1) : (op (d5 x0 x1) (d1 x1 (d5 x0 x1))) = x1))
  have e125 : ∀ (x0 x1 : M), (d3 (op x0 x1) x0) = (d5 x0 (d1 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 h) x0)) (e6 x0 x1).symm) : (d3 (op x0 x1) x0) = (d3 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e113 x0 (d1 x1 x0)) : (d3 (op x0 (op x0 (d1 x1 x0))) x0) = (d5 x0 (d1 x1 x0))))
  have e154 : ∀ (x0 x1 : M), (d4 (d5 x0 (d1 x1 x0)) x0) = (op x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x0)) (e125 x0 x1).symm) : (d4 (d5 x0 (d1 x1 x0)) x0) = (d4 (d3 (op x0 x1) x0) x0)).trans ((e51 (op x0 x1) x0) : (d4 (d3 (op x0 x1) x0) x0) = (op x0 x1)))
  have e232 : ∀ (x0 x1 x2 x3 : M), (d1 (d4 (op (op x0 x1) (op x2 x3)) x2) x2) = (d3 x2 x3) := fun x0 x1 x2 x3 => (((e63 x2 (op (op x0 x1) (op x2 x3))).symm : (d1 (d4 (op (op x0 x1) (op x2 x3)) x2) x2) = (op x2 (op (op (op x0 x1) (op x2 x3)) x2))).trans ((e52 x2 x0 x1 x3) : (op x2 (op (op (op x0 x1) (op x2 x3)) x2)) = (d3 x2 x3)))
  have e233 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 (op x1 x2)) x1) x1) = (d3 x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d4 (op h (op x1 x2)) x1) x1)) (e6 x0 x0).symm) : (d1 (d4 (op x0 (op x1 x2)) x1) x1) = (d1 (d4 (op (op x0 (d1 x0 x0)) (op x1 x2)) x1) x1)).trans ((e232 x0 (d1 x0 x0) x1 x2) : (d1 (d4 (op (op x0 (d1 x0 x0)) (op x1 x2)) x1) x1) = (d3 x1 x2)))
  have e265 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d1 (d4 x2 x0) x0) := fun x0 x1 x2 => (((e233 (d5 (op x0 x1) x2) x0 x1).symm : (d3 x0 x1) = (d1 (d4 (op (d5 (op x0 x1) x2) (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 (d4 h x0) x0)) (e119 (op x0 x1) x2)) : (d1 (d4 (op (d5 (op x0 x1) x2) (op x0 x1)) x0) x0) = (d1 (d4 x2 x0) x0)))
  have e286 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => ((((e265 x0 x1 (d5 x0 (d1 x2 x0))) : (d3 x0 x1) = (d1 (d4 (d5 x0 (d1 x2 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e154 x0 x2)) : (d1 (d4 (d5 x0 (d1 x2 x0)) x0) x0) = (d1 (op x0 x2) x0))).trans ((e7 x0 x2) : (d1 (op x0 x2) x0) = x2))
  intro ua ub
  exact (e286 ua ua ua).symm.trans (e286 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op x0 (op (op (op x2 x3) (op x0 x1)) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
