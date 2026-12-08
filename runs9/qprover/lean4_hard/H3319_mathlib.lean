import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x1 x2) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x1 x2) (op x0 x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op (op x0 x2) (op x1 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 x0) (op (op (op x0 x2) (op x1 x1)) x0))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) x0) (op (op (op x0 x2) (op (op x0 x3) (op x0 x3))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h x0) (op (op (op x0 x2) (op h h)) x0)), (e4 x0 h x2)⟩) (op (op (op x0 x3) x0) (op (op (op x0 x2) (op (op x0 x3) (op x0 x3))) x0)) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op (op (op x1 x0) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op (op (op x1 x0) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 x0) (op (op (op x0 x1) (op x1 x1)) x0)))).trans ((e4 x0 x1 x1) : (op x0 (op (op x1 x0) (op (op (op x0 x1) (op x1 x1)) x0))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) x0) (op (op (op x0 (op x0 x1)) (op (op x0 x1) (op x0 x1))) x0))).trans ((e7 x0 (op x0 x1) x1) : (op (op (op x0 x1) x0) (op (op (op x0 (op x0 x1)) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e13 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x0) (op (op x2 (op x1 x1)) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 x0) (op (op h (op x1 x1)) x0)))) (e4 x0 x2 x0).symm) : (op x0 (op (op x1 x0) (op (op x2 (op x1 x1)) x0))) = (op x0 (op (op x1 x0) (op (op (op x0 (op (op x2 x0) (op (op (op x0 x0) (op x2 x2)) x0))) (op x1 x1)) x0)))).trans ((e4 x0 x1 (op (op x2 x0) (op (op (op x0 x0) (op x2 x2)) x0))) : (op x0 (op (op x1 x0) (op (op (op x0 (op (op x2 x0) (op (op (op x0 x0) (op x2 x2)) x0))) (op x1 x1)) x0))) = x1))
  have e26 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x2 (op x0 x0)) x1)) = (d1 x0 x1) := fun x0 x1 x2 => (((e11 x1 (op (op x0 x1) (op (op x2 (op x0 x0)) x1))).symm : (op (op x0 x1) (op (op x2 (op x0 x0)) x1)) = (d1 (op x1 (op (op x0 x1) (op (op x2 (op x0 x0)) x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e13 x1 x0 x2)) : (d1 (op x1 (op (op x0 x1) (op (op x2 (op x0 x0)) x1))) x1) = (d1 x0 x1)))
  have e37 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) x2) = (d1 (d1 x1 x2) (op x1 x2)) := fun x0 x1 x2 => (((e11 (op x1 x2) (op (op x0 (op x1 x1)) x2)).symm : (op (op x0 (op x1 x1)) x2) = (d1 (op (op x1 x2) (op (op x0 (op x1 x1)) x2)) (op x1 x2))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e26 x1 x2 x0)) : (d1 (op (op x1 x2) (op (op x0 (op x1 x1)) x2)) (op x1 x2)) = (d1 (d1 x1 x2) (op x1 x2))))
  have e42 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x2 (op x0 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 (op x0 x0)))) (e37 x2 x0 x1).symm) : (d1 (d1 (d1 x0 x1) (op x0 x1)) (op x2 (op x0 x0))) = (d1 (op (op x2 (op x0 x0)) x1) (op x2 (op x0 x0)))).trans ((e11 (op x2 (op x0 x0)) x1) : (d1 (op (op x2 (op x0 x0)) x1) (op x2 (op x0 x0))) = x1))
  have e50 : ∀ (x0 x2 x3 : M), (d1 (d1 x0 (d1 x3 (op x2 (op x0 x0)))) (op x0 (d1 x3 (op x2 (op x0 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x2 (op x0 x0)))) (fun (h : M) => ⟨(d1 (d1 x0 h) (op x0 h)), (e42 x0 h x2)⟩) (d1 (d1 x0 (d1 x3 (op x2 (op x0 x0)))) (op x0 (d1 x3 (op x2 (op x0 x0))))) x3 (e42 x0 (d1 x3 (op x2 (op x0 x0))) x2)
  obtain ⟨d2, e51⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 x1 x0) (op x1 x0)) := ⟨fun x0 x1 => (d1 (d1 x1 x0) (op x1 x0)), fun x0 x1 => rfl⟩
  have e52 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e51 x1 x0).symm : (d1 (d1 x0 x1) (op x0 x1)) = (d2 x1 x0))
  have e53 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x2 (op x1 x1))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 (op x1 x1)))) (e51 x0 x1)) : (d1 (d2 x0 x1) (op x2 (op x1 x1))) = (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x2 (op x1 x1)))).trans ((e42 x1 x0 x2) : (d1 (d1 (d1 x1 x0) (op x1 x0)) (op x2 (op x1 x1))) = x0))
  have e54 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 (op x2 x2))) x2) = x0 := fun x0 x1 x2 => (((e51 (d1 x0 (op x1 (op x2 x2))) x2) : (d2 (d1 x0 (op x1 (op x2 x2))) x2) = (d1 (d1 x2 (d1 x0 (op x1 (op x2 x2)))) (op x2 (d1 x0 (op x1 (op x2 x2)))))).trans ((e50 x2 x1 x0) : (d1 (d1 x2 (d1 x0 (op x1 (op x2 x2)))) (op x2 (d1 x0 (op x1 (op x2 x2))))) = x0))
  have e69 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) h)) (e53 x2 x1 x0).symm) : (op (op x0 (op x1 x1)) x2) = (op (op x0 (op x1 x1)) (d1 (d2 x2 x1) (op x0 (op x1 x1))))).trans ((e10 (op x0 (op x1 x1)) (d2 x2 x1)) : (op (op x0 (op x1 x1)) (d1 (d2 x2 x1) (op x0 (op x1 x1)))) = (d2 x2 x1)))
  have e74 : ∀ (x1 x2 x3 : M), (d1 (d2 x3 x2) (op x1 (op x2 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d2 h x2)) (fun (h : M) => ⟨(d1 h (op x1 (op x2 x2))), (e54 h x1 x2)⟩) (d1 (d2 x3 x2) (op x1 (op x2 x2))) x3 (e54 (d2 x3 x2) x1 x2)
  obtain ⟨d3, e75⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 x0 (op x0 (op x1 x1))) := ⟨fun x0 x1 => (d1 x0 (op x0 (op x1 x1))), fun x0 x1 => rfl⟩
  have e77 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e75 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (d1 x0 (op x0 (op x1 x1))) x1)).trans ((e54 x0 x0 x1) : (d2 (d1 x0 (op x0 (op x1 x1))) x1) = x0))
  have e78 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e75 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (d1 (d2 x0 x1) (op (d2 x0 x1) (op x1 x1)))).trans ((e74 (d2 x0 x1) x1 x0) : (d1 (d2 x0 x1) (op (d2 x0 x1) (op x1 x1))) = x0))
  have e84 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 (op x2 x2))) = (d3 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 (op x2 x2)))) (e77 x0 x2).symm) : (d1 x0 (op x1 (op x2 x2))) = (d1 (d2 (d3 x0 x2) x2) (op x1 (op x2 x2)))).trans ((e53 (d3 x0 x2) x2 x1) : (d1 (d2 (d3 x0 x2) x2) (op x1 (op x2 x2))) = (d3 x0 x2)))
  have e86 : ∀ (x0 x1 : M), (d1 (d1 x0 (d1 x1 x0)) x1) = (d2 (d1 x1 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 x0 (d1 x1 x0)) h)) (e10 x0 x1).symm) : (d1 (d1 x0 (d1 x1 x0)) x1) = (d1 (d1 x0 (d1 x1 x0)) (op x0 (d1 x1 x0)))).trans ((e52 x0 (d1 x1 x0)) : (d1 (d1 x0 (d1 x1 x0)) (op x0 (d1 x1 x0))) = (d2 (d1 x1 x0) x0)))
  have e103 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x0) x1) x2) = (d2 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e69 x0 x1 (op x0 x0)).symm) : (op (d2 (op x0 x0) x1) x2) = (op (op (op x0 (op x1 x1)) (op x0 x0)) x2)).trans ((e69 (op x0 (op x1 x1)) x0 x2) : (op (op (op x0 (op x1 x1)) (op x0 x0)) x2) = (d2 x2 x0)))
  have e105 : ∀ (x0 x1 : M), (d3 (d1 x0 (op x1 x1)) x1) = (d2 (op x1 x1) x0) := fun x0 x1 => (((e84 (d1 x0 (op x1 x1)) x0 x1).symm : (d3 (d1 x0 (op x1 x1)) x1) = (d1 (d1 x0 (op x1 x1)) (op x0 (op x1 x1)))).trans ((e52 x0 (op x1 x1)) : (d1 (d1 x0 (op x1 x1)) (op x0 (op x1 x1))) = (d2 (op x1 x1) x0)))
  have e107 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (op x1 x1) x2)) = (d3 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h)) (e69 x0 x2 (op x1 x1)).symm) : (d1 x0 (d2 (op x1 x1) x2)) = (d1 x0 (op (op x0 (op x2 x2)) (op x1 x1)))).trans ((e84 x0 (op x0 (op x2 x2)) x1) : (d1 x0 (op (op x0 (op x2 x2)) (op x1 x1))) = (d3 x0 x1)))
  have e145 : ∀ (x0 : M), (d2 (op x0 x0) (d1 x0 x0)) = x0 := fun x0 => ((((e105 (d1 x0 x0) x0).symm : (d2 (op x0 x0) (d1 x0 x0)) = (d3 (d1 (d1 x0 x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e52 x0 x0)) : (d3 (d1 (d1 x0 x0) (op x0 x0)) x0) = (d3 (d2 x0 x0) x0))).trans ((e78 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e153 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e145 x0).symm) : (op x0 x1) = (op (d2 (op x0 x0) (d1 x0 x0)) x1)).trans ((e103 x0 (d1 x0 x0) x1) : (op (d2 (op x0 x0) (d1 x0 x0)) x1) = (d2 x1 x0)))
  have e154 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e145 x1).symm) : (d1 x0 x1) = (d1 x0 (d2 (op x1 x1) (d1 x1 x1)))).trans ((e107 x0 x1 (d1 x1 x1)) : (d1 x0 (d2 (op x1 x1) (d1 x1 x1))) = (d3 x0 x1)))
  have e155 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e153 x1 (d1 x0 x1)).symm : (d2 (d1 x0 x1) x1) = (op x1 (d1 x0 x1))).trans ((e10 x1 x0) : (op x1 (d1 x0 x1)) = x0))
  have e158 : ∀ (x0 x1 : M), (d2 x0 x0) = (d1 x1 (d1 x0 x1)) := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x0)) (e155 x0 x1).symm) : (d2 x0 x0) = (d2 (d2 (d1 x0 x1) x1) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e86 x1 x0).symm) : (d2 (d2 (d1 x0 x1) x1) x0) = (d2 (d1 (d1 x1 (d1 x0 x1)) x0) x0))).trans ((e155 (d1 x1 (d1 x0 x1)) x0) : (d2 (d1 (d1 x1 (d1 x0 x1)) x0) x0) = (d1 x1 (d1 x0 x1))))
  have e163 : ∀ (x0 x1 : M), (d2 x0 x0) = (d3 x1 (d3 x0 x1)) := fun x0 x1 => ((((e158 x0 x1) : (d2 x0 x0) = (d1 x1 (d1 x0 x1))).trans ((congrArg (fun (h : M) => (d1 x1 h)) (e154 x0 x1)) : (d1 x1 (d1 x0 x1)) = (d1 x1 (d3 x0 x1)))).trans ((e154 x1 (d3 x0 x1)) : (d1 x1 (d3 x0 x1)) = (d3 x1 (d3 x0 x1))))
  have e164 : ∀ (x0 x1 : M), (d2 (d2 x0 x0) (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d3 x0 x1))) (e163 x0 x1)) : (d2 (d2 x0 x0) (d3 x0 x1)) = (d2 (d3 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e77 x1 (d3 x0 x1)) : (d2 (d3 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e198 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 (d2 x1 x1) x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((((e153 (d2 (d2 x1 x1) x2) x0).symm : (d2 x0 (d2 (d2 x1 x1) x2)) = (op (d2 (d2 x1 x1) x2) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e153 x2 (d2 x1 x1)).symm) : (op (d2 (d2 x1 x1) x2) x0) = (op (op x2 (d2 x1 x1)) x0))).trans ((congrArg (fun (h : M) => (op (op x2 h) x0)) (e153 x1 x1).symm) : (op (op x2 (d2 x1 x1)) x0) = (op (op x2 (op x1 x1)) x0))).trans ((e69 x2 x1 x0) : (op (op x2 (op x1 x1)) x0) = (d2 x0 x1)))
  have e204 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h)) (e164 x2 x1).symm) : (d2 x0 x1) = (d2 x0 (d2 (d2 x2 x2) (d3 x2 x1)))).trans ((e198 x0 x2 (d3 x2 x1)) : (d2 x0 (d2 (d2 x2 x2) (d3 x2 x1))) = (d2 x0 x2)))
  have e216 : ∀ (x0 x1 x2 : M), (d2 (d2 x0 x0) x1) = x2 := fun x0 x1 x2 => (((e204 (d2 x0 x0) (d3 x0 x2) x1).symm : (d2 (d2 x0 x0) x1) = (d2 (d2 x0 x0) (d3 x0 x2))).trans ((e164 x0 x2) : (d2 (d2 x0 x0) (d3 x0 x2)) = x2))
  intro ua ub
  exact (e216 ua ua ua).symm.trans (e216 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 x1) (op (op (op x1 x2) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
