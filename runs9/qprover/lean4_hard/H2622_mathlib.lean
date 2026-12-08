import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x0 (op x1 x1)) x0)) (op x1 x2))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x0 (op x1 x1)) x0)) (op x1 x2)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op (op x2 (op x0 x0)) x2)) (op x0 x1)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 x1) (op (op x2 (op x0 x0)) x2)) (op x0 x1)) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x0), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x0) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 (op x1 x1)) x0) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d1 x2 x0)) (op x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) (op x0 x1))) (e9 x2 x0).symm) : (op (op (op x0 x1) (d1 x2 x0)) (op x0 x1)) = (op (op (op x0 x1) (op (op x2 (op x0 x0)) x2)) (op x0 x1))).trans ((e4 x0 x1 x2) : (op (op (op x0 x1) (op (op x2 (op x0 x0)) x2)) (op x0 x1)) = x2))
  have e22 : ∀ (x0 x1 x3 : M), (d1 (op (op (op x0 x1) x3) (op x0 x1)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 x1) h) (op x0 x1))) (fun (h : M) => ⟨(d1 h x0), (e15 x0 x1 h)⟩) (d1 (op (op (op x0 x1) x3) (op x0 x1)) x0) x3 (e15 x0 x1 (op (op (op x0 x1) x3) (op x0 x1)))
  have e23 : ∀ (x0 x1 x2 : M), (d1 (op (op (op x0 x1) x2) (op x0 x1)) x0) = x2 := fun x0 x1 x2 => ((e22 x0 x1 x2) : (d1 (op (op (op x0 x1) x2) (op x0 x1)) x0) = x2)
  have e45 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) (d1 x3 x0)) (op x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) h) (op x0 x1)), (e23 x0 x1 h)⟩) (op (op (op x0 x1) (d1 x3 x0)) (op x0 x1)) x3 (e23 x0 x1 (d1 x3 x0))
  obtain ⟨d3, e46⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x1 x0) x0) (op x1 x0)) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e49 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e46 (d1 x0 x1) x1) : (d3 (d1 x0 x1) x1) = (op (op (op x1 (d1 x0 x1)) (d1 x0 x1)) (op x1 (d1 x0 x1)))).trans ((e45 x1 (d1 x0 x1) x0) : (op (op (op x1 (d1 x0 x1)) (d1 x0 x1)) (op x1 (d1 x0 x1))) = x0))
  have e50 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (d1 (op x1 x2) x0) x1) := fun x0 x1 x2 => (((e23 x1 x2 (op x0 x0)).symm : (op x0 x0) = (d1 (op (op (op x1 x2) (op x0 x0)) (op x1 x2)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e9 (op x1 x2) x0)) : (d1 (op (op (op x1 x2) (op x0 x0)) (op x1 x2)) x1) = (d1 (d1 (op x1 x2) x0) x1)))
  have e84 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 x1 (op (op x0 x2) x1)) := fun x0 x1 x2 => (((e50 x0 (op (op x0 x2) x1) (op x0 x2)) : (op x0 x0) = (d1 (d1 (op (op (op x0 x2) x1) (op x0 x2)) x0) (op (op x0 x2) x1))).trans ((congrArg (fun (h : M) => (d1 h (op (op x0 x2) x1))) (e23 x0 x2 x1)) : (d1 (d1 (op (op (op x0 x2) x1) (op x0 x2)) x0) (op (op x0 x2) x1)) = (d1 x1 (op (op x0 x2) x1))))
  have e93 : ∀ (x0 x1 : M), (d1 x0 (d1 x0 x1)) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e9 x0 x1).symm) : (d1 x0 (d1 x0 x1)) = (d1 x0 (op (op x0 (op x1 x1)) x0))).trans ((e84 x0 x0 (op x1 x1)).symm : (d1 x0 (op (op x0 (op x1 x1)) x0)) = (op x0 x0)))
  have e123 : ∀ (x0 x1 : M), (d3 (op x0 x0) (d1 x0 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d1 x0 x1))) (e93 x0 x1).symm) : (d3 (op x0 x0) (d1 x0 x1)) = (d3 (d1 x0 (d1 x0 x1)) (d1 x0 x1))).trans ((e49 x0 (d1 x0 x1)) : (d3 (d1 x0 (d1 x0 x1)) (d1 x0 x1)) = x0))
  have e126 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x0 (op x1 x1)) := fun x0 x1 => (((e93 x0 (op (op x1 x0) x0)).symm : (op x0 x0) = (d1 x0 (d1 x0 (op (op x1 x0) x0)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e84 x1 x0 x0).symm) : (d1 x0 (d1 x0 (op (op x1 x0) x0))) = (d1 x0 (op x1 x1))))
  have e133 : ∀ (x0 x1 : M), (d3 (op x0 x0) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op x0 x0) h)) (e84 x1 x0 x0)) : (d3 (op x0 x0) (op x1 x1)) = (d3 (op x0 x0) (d1 x0 (op (op x1 x0) x0)))).trans ((e123 x0 (op (op x1 x0) x0)) : (d3 (op x0 x0) (d1 x0 (op (op x1 x0) x0))) = x0))
  have e157 : ∀ (x1 x2 : M), (op (d3 x2 (op x1 x1)) (d3 x2 (op x1 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d3 h (op x1 x1))) (fun (h : M) => ⟨(op h h), (e133 h x1)⟩) (op (d3 x2 (op x1 x1)) (d3 x2 (op x1 x1))) x2 (e133 (d3 x2 (op x1 x1)) x1)
  have e158 : ∀ (x0 x1 : M), (op (d3 x0 (op x1 x1)) (d3 x0 (op x1 x1))) = x0 := fun x0 x1 => ((e157 x1 x0) : (op (d3 x0 (op x1 x1)) (d3 x0 (op x1 x1))) = x0)
  have e178 : ∀ (x0 x1 : M), (d1 x0 (op x1 x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 x0 (op h x0))) (e158 x1 x0).symm) : (d1 x0 (op x1 x0)) = (d1 x0 (op (op (d3 x1 (op x0 x0)) (d3 x1 (op x0 x0))) x0))).trans ((e84 (d3 x1 (op x0 x0)) x0 (d3 x1 (op x0 x0))).symm : (d1 x0 (op (op (d3 x1 (op x0 x0)) (d3 x1 (op x0 x0))) x0)) = (op (d3 x1 (op x0 x0)) (d3 x1 (op x0 x0))))).trans ((e158 x1 x0) : (op (d3 x1 (op x0 x0)) (d3 x1 (op x0 x0))) = x1))
  have e183 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x0 x1) := fun x0 x1 => (((e126 x0 (d3 x1 (op x0 x0))) : (op x0 x0) = (d1 x0 (op (d3 x1 (op x0 x0)) (d3 x1 (op x0 x0))))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e158 x1 x0)) : (d1 x0 (op (d3 x1 (op x0 x0)) (d3 x1 (op x0 x0)))) = (d1 x0 x1)))
  have e197 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((e93 x0 (op x0 x0)).symm : (op x0 x0) = (d1 x0 (d1 x0 (op x0 x0)))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e126 x0 x0).symm) : (d1 x0 (d1 x0 (op x0 x0))) = (d1 x0 (op x0 x0)))).trans ((e178 x0 x0) : (d1 x0 (op x0 x0)) = x0))
  have e221 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((e183 x0 x1).symm : (d1 x0 x1) = (op x0 x0)).trans ((e197 x0) : (op x0 x0) = x0))
  have e223 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e221 x0 (op x1 x0)).symm : x0 = (d1 x0 (op x1 x0))).trans ((e178 x0 x1) : (d1 x0 (op x1 x0)) = x1))
  intro ua ub
  exact (e223 ua ua).symm.trans (e223 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 x2) (op (op x0 (op x1 x1)) x0)) (op x1 x2))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
