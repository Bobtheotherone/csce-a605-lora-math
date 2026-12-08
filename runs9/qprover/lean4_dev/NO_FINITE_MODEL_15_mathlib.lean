import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 (op x0 (op x0 x2))) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 (op x0 (op x0 x2))) (op x2 x1))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 (op x2 x1))) (op x1 x0))) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op x0 (op (op x1 (op x2 (op x2 x1))) (op x1 x0))) = x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) := ⟨fun x0 x1 => (op (op x0 (op x0 (op x0 x0))) (op x0 x1)), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) = (d1 x0 x1) := fun x0 x1 => ((e4 x0 x1).symm : (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) = (d1 x0 x1))
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op x1 (op x1 x1))) (op x1 x0)))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 (op x1 (op x1 x1))) (op x1 x0))) = x1))
  have e9 : ∀ (x0 x1 x3 : M), (op x1 (op (op x0 (op x3 (op x1 x0))) (op (op x0 (op x3 (op x1 x0))) x1))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x1 x0)))) (fun (h : M) => ⟨(op x1 (op h (op h x1))), (e2 x0 x1 h)⟩) (op x1 (op (op x0 (op x3 (op x1 x0))) (op (op x0 (op x3 (op x1 x0))) x1))) x3 (e2 x0 x1 (op x0 (op x3 (op x1 x0))))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op x0 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d2 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op x0 (op x1 (op x1 x0))) = (d2 x1 x0))
  have e12 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x1 x2) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op x2 x0)))) (e10 x1 x2)) : (op x0 (op (d2 x1 x2) (op x2 x0))) = (op x0 (op (op x2 (op x1 (op x1 x2))) (op x2 x0)))).trans ((e2 x0 x2 x1) : (op x0 (op (op x2 (op x1 (op x1 x2))) (op x2 x0))) = x1))
  have e13 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x1 (op x2 x0))) x2) = x1 := fun x0 x1 x2 => (((e10 (op x0 (op x1 (op x2 x0))) x2) : (d2 (op x0 (op x1 (op x2 x0))) x2) = (op x2 (op (op x0 (op x1 (op x2 x0))) (op (op x0 (op x1 (op x2 x0))) x2)))).trans ((e9 x0 x2 x1) : (op x2 (op (op x0 (op x1 (op x2 x0))) (op (op x0 (op x1 (op x2 x0))) x2))) = x1))
  have e26 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 x3) x2) (op x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x2) (op x2 x0)), (e12 x0 h x2)⟩) (op (d2 (op x0 x3) x2) (op x2 x0)) x3 (e12 x0 (op x0 x3) x2)
  have e27 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) x2) (op x2 x0)) = x1 := fun x0 x1 x2 => ((e26 x0 x2 x1) : (op (d2 (op x0 x1) x2) (op x2 x0)) = x1)
  have e39 : ∀ (x0 x2 x3 : M), (op x0 (op (d2 x3 x2) (op x2 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(op x0 (op h (op x2 x0))), (e13 x0 h x2)⟩) (op x0 (op (d2 x3 x2) (op x2 x0))) x3 (e13 x0 (d2 x3 x2) x2)
  obtain ⟨d3, e40⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op x0 (op x0 (op x1 x0))) := ⟨fun x0 x1 => (op x0 (op x0 (op x1 x0))), fun x0 x1 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d3 x0 x1) := fun x0 x1 => ((e40 x0 x1).symm : (op x0 (op x0 (op x1 x0))) = (d3 x0 x1))
  have e43 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e40 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (d2 x0 x1) (op (d2 x0 x1) (op x1 (d2 x0 x1))))).trans ((e39 (d2 x0 x1) x1 x0) : (op (d2 x0 x1) (op (d2 x0 x1) (op x1 (d2 x0 x1)))) = x0))
  have e59 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e11 x1 x0).symm) : (d2 (d2 x0 x1) x0) = (d2 (op x1 (op x0 (op x0 x1))) x0)).trans ((e13 x1 x0 x0) : (d2 (op x1 (op x0 (op x0 x1))) x0) = x0))
  have e70 : ∀ (x0 : M), (d2 x0 x0) = (d3 x0 x0) := fun x0 => (((e11 x0 x0).symm : (d2 x0 x0) = (op x0 (op x0 (op x0 x0)))).trans ((e41 x0 x0) : (op x0 (op x0 (op x0 x0))) = (d3 x0 x0)))
  have e89 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e11 x1 x0).symm : (d2 x0 x1) = (op x1 (op x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (op x1 (op h (op x0 x1)))) (e59 x0 x2).symm) : (op x1 (op x0 (op x0 x1))) = (op x1 (op (d2 (d2 x0 x2) x0) (op x0 x1))))).trans ((e12 x1 (d2 x0 x2) x0) : (op x1 (op (d2 (d2 x0 x2) x0) (op x0 x1))) = (d2 x0 x2)))
  have e100 : ∀ (x0 x1 x2 : M), (d3 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 h x2)) (e89 x0 x2 x1).symm) : (d3 (d2 x0 x1) x2) = (d3 (d2 x0 x2) x2)).trans ((e43 x0 x2) : (d3 (d2 x0 x2) x2) = x0))
  have e102 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e89 (d2 x0 x1) x0 x2).symm : (d2 (d2 x0 x1) x2) = (d2 (d2 x0 x1) x0)).trans ((e59 x0 x1) : (d2 (d2 x0 x1) x0) = x0))
  have e123 : ∀ (x0 x1 : M), (op (d3 x0 x0) (op x0 x1)) = (d1 x0 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (op h (op x0 x1))) (e70 x0).symm) : (op (d3 x0 x0) (op x0 x1)) = (op (d2 x0 x0) (op x0 x1))).trans ((congrArg (fun (h : M) => (op h (op x0 x1))) (e11 x0 x0).symm) : (op (d2 x0 x0) (op x0 x1)) = (op (op x0 (op x0 (op x0 x0))) (op x0 x1)))).trans ((e5 x0 x1) : (op (op x0 (op x0 (op x0 x0))) (op x0 x1)) = (d1 x0 x1)))
  have e126 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) (op x1 x0)) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 (d2 x0 x1) (op x1 h))) (e100 x0 x1 (d2 x0 x1)).symm) : (d1 (d2 x0 x1) (op x1 x0)) = (d1 (d2 x0 x1) (op x1 (d3 (d2 x0 x1) (d2 x0 x1))))).trans ((e123 (d2 x0 x1) (op x1 (d3 (d2 x0 x1) (d2 x0 x1)))).symm : (d1 (d2 x0 x1) (op x1 (d3 (d2 x0 x1) (d2 x0 x1)))) = (op (d3 (d2 x0 x1) (d2 x0 x1)) (op (d2 x0 x1) (op x1 (d3 (d2 x0 x1) (d2 x0 x1))))))).trans ((e12 (d3 (d2 x0 x1) (d2 x0 x1)) x0 x1) : (op (d3 (d2 x0 x1) (d2 x0 x1)) (op (d2 x0 x1) (op x1 (d3 (d2 x0 x1) (d2 x0 x1))))) = x0))
  have e145 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e126 x1 x0).symm) : (op (op x0 x1) x1) = (op (op x0 x1) (d1 (d2 x1 x0) (op x0 x1)))).trans ((e6 (op x0 x1) (d2 x1 x0)) : (op (op x0 x1) (d1 (d2 x1 x0) (op x0 x1))) = (d2 x1 x0)))
  have e168 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = x0 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h (op x1 (op x2 x0)))) (e102 x0 x2 x1).symm) : (op x0 (op x1 (op x2 x0))) = (op (d2 (d2 x0 x2) x1) (op x1 (op x2 x0)))).trans ((congrArg (fun (h : M) => (op (d2 h x1) (op x1 (op x2 x0)))) (e145 x2 x0).symm) : (op (d2 (d2 x0 x2) x1) (op x1 (op x2 x0))) = (op (d2 (op (op x2 x0) x0) x1) (op x1 (op x2 x0))))).trans ((e27 (op x2 x0) x0 x1) : (op (d2 (op (op x2 x0) x0) x1) (op x1 (op x2 x0))) = x0))
  have e205 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e6 x1 x0).symm : x0 = (op x1 (d1 x0 x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e123 x0 x1).symm) : (op x1 (d1 x0 x1)) = (op x1 (op (d3 x0 x0) (op x0 x1))))).trans ((e168 x1 (d3 x0 x0) x0) : (op x1 (op (d3 x0 x0) (op x0 x1))) = x1))
  intro ua ub
  exact (e205 ua ua).symm.trans (e205 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x2 (op x0 (op x0 x2))) (op x2 x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
