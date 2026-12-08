import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x0 x1) (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x0 x1) (op x0 x0))) x1) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op x2 x0) (op x2 x2))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op (op x2 x0) (op x2 x2))) x0) = x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op (op x0 x1) (op x0 x0)) = (d1 x0 x1))
  have e25 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e13 x2 x0).symm) : (op (op (op x0 (op x0 x1)) (d1 x2 x0)) x0) = (op (op (op x0 (op x0 x1)) (op (op x2 x0) (op x2 x2))) x0)).trans ((e6 x0 x1 x2) : (op (op (op x0 (op x0 x1)) (op (op x2 x0) (op x2 x2))) x0) = x2))
  have e26 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h x0)), (e25 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (d1 (op x3 x0) x0)) x3 (e25 x0 x1 (op x3 x0))
  obtain ⟨d2, e27⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (d1 x0 x1)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (d1 x0 x1)), fun x0 x1 => rfl⟩
  have e28 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (d1 x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e27 x1 x0).symm : (op (op x0 (op x0 x1)) (d1 x1 x0)) = (d2 x1 x0))
  have e29 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e27 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (op x1 x0)) (d1 x0 x1)) x1)).trans ((e25 x1 x0 x0) : (op (op (op x1 (op x1 x0)) (d1 x0 x1)) x1) = x0))
  have e30 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e27 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1))).trans ((e26 x1 (op x0 x1) x0) : (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1)) = x0))
  have e31 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = x2 := fun x0 x1 x2 => ((e26 x0 x1 x2) : (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) = x2)
  have e41 : ∀ (x0 x1 : M), (op x0 (op (d2 x0 x1) (d2 x0 x1))) = (d1 (d2 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (d2 x0 x1) (d2 x0 x1)))) (e29 x0 x1).symm) : (op x0 (op (d2 x0 x1) (d2 x0 x1))) = (op (op (d2 x0 x1) x1) (op (d2 x0 x1) (d2 x0 x1)))).trans ((e13 (d2 x0 x1) x1) : (op (op (d2 x0 x1) x1) (op (d2 x0 x1) (d2 x0 x1))) = (d1 (d2 x0 x1) x1)))
  have e56 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1)) = (op x1 (op x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1))) (e28 x1 x0).symm) : (d2 (d2 x0 x1) (d1 x0 x1)) = (d2 (op (op x1 (op x1 x0)) (d1 x0 x1)) (d1 x0 x1))).trans ((e30 (op x1 (op x1 x0)) (d1 x0 x1)) : (d2 (op (op x1 (op x1 x0)) (d1 x0 x1)) (d1 x0 x1)) = (op x1 (op x1 x0))))
  have e70 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (d2 x2 (d1 (op x2 x0) x0)) := fun x0 x1 x2 => (((e30 (op x0 (op x0 x1)) (d1 (op x2 x0) x0)).symm : (op x0 (op x0 x1)) = (d2 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x2 x0) x0))) (e31 x0 x1 x2)) : (d2 (op (op x0 (op x0 x1)) (d1 (op x2 x0) x0)) (d1 (op x2 x0) x0)) = (d2 x2 (d1 (op x2 x0) x0))))
  have e128 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e56 x1 x0).symm : (op x0 (op x0 x1)) = (d2 (d2 x1 x0) (d1 x1 x0))).trans ((congrArg (fun (h : M) => (d2 (d2 x1 x0) (d1 h x0))) (e29 x1 x0).symm) : (d2 (d2 x1 x0) (d1 x1 x0)) = (d2 (d2 x1 x0) (d1 (op (d2 x1 x0) x0) x0)))).trans ((e70 x0 x2 (d2 x1 x0)).symm : (d2 (d2 x1 x0) (d1 (op (d2 x1 x0) x0) x0)) = (op x0 (op x0 x2))))
  have e147 : ∀ (x0 x1 x2 : M), (d2 (op x0 (op x0 x1)) (op x0 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x0 x2))) (e128 x0 x2 x1).symm) : (d2 (op x0 (op x0 x1)) (op x0 x2)) = (d2 (op x0 (op x0 x2)) (op x0 x2))).trans ((e30 x0 (op x0 x2)) : (d2 (op x0 (op x0 x2)) (op x0 x2)) = x0))
  have e172 : ∀ (x0 x1 x2 : M), (d2 (op (d2 x0 x1) x0) (op (d2 x0 x1) x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op (d2 x0 x1) h) (op (d2 x0 x1) x2))) (e29 x0 x1).symm) : (d2 (op (d2 x0 x1) x0) (op (d2 x0 x1) x2)) = (d2 (op (d2 x0 x1) (op (d2 x0 x1) x1)) (op (d2 x0 x1) x2))).trans ((e147 (d2 x0 x1) x1 x2) : (d2 (op (d2 x0 x1) (op (d2 x0 x1) x1)) (op (d2 x0 x1) x2)) = (d2 x0 x1)))
  have e976 : ∀ (x0 x1 : M), (d2 x0 (op (d2 x0 x0) x1)) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op (d2 x0 x0) x1))) (e29 x0 x0).symm) : (d2 x0 (op (d2 x0 x0) x1)) = (d2 (op (d2 x0 x0) x0) (op (d2 x0 x0) x1))).trans ((e172 x0 x0 x1) : (d2 (op (d2 x0 x0) x0) (op (d2 x0 x0) x1)) = (d2 x0 x0)))
  have e1001 : ∀ (x0 x1 : M), (d2 x0 (d1 (d2 (d2 x0 x0) x1) x1)) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e41 (d2 x0 x0) x1).symm) : (d2 x0 (d1 (d2 (d2 x0 x0) x1) x1)) = (d2 x0 (op (d2 x0 x0) (op (d2 (d2 x0 x0) x1) (d2 (d2 x0 x0) x1))))).trans ((e976 x0 (op (d2 (d2 x0 x0) x1) (d2 (d2 x0 x0) x1))) : (d2 x0 (op (d2 x0 x0) (op (d2 (d2 x0 x0) x1) (d2 (d2 x0 x0) x1)))) = (d2 x0 x0)))
  have e1005 : ∀ (x0 x1 : M), (op (d2 x0 x0) (d1 (d2 (d2 x0 x0) x1) x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d1 (d2 (d2 x0 x0) x1) x1))) (e1001 x0 x1).symm) : (op (d2 x0 x0) (d1 (d2 (d2 x0 x0) x1) x1)) = (op (d2 x0 (d1 (d2 (d2 x0 x0) x1) x1)) (d1 (d2 (d2 x0 x0) x1) x1))).trans ((e29 x0 (d1 (d2 (d2 x0 x0) x1) x1)) : (op (d2 x0 (d1 (d2 (d2 x0 x0) x1) x1)) (d1 (d2 (d2 x0 x0) x1) x1)) = x0))
  have e1077 : ∀ (x0 x1 : M), (d2 x0 (d1 (op x0 (d2 x1 x1)) (d2 x1 x1))) = x1 := fun x0 x1 => ((((e70 (d2 x1 x1) (d1 (d2 (d2 x1 x1) x0) x0) x0).symm : (d2 x0 (d1 (op x0 (d2 x1 x1)) (d2 x1 x1))) = (op (d2 x1 x1) (op (d2 x1 x1) (d1 (d2 (d2 x1 x1) x0) x0)))).trans ((congrArg (fun (h : M) => (op (d2 x1 x1) h)) (e1005 x1 x0)) : (op (d2 x1 x1) (op (d2 x1 x1) (d1 (d2 (d2 x1 x1) x0) x0))) = (op (d2 x1 x1) x1))).trans ((e29 x1 x1) : (op (d2 x1 x1) x1) = x1))
  have e1105 : ∀ (x0 x2 : M), (d1 (op x0 (d2 (d2 x0 x2) (d2 x0 x2))) (d2 (d2 x0 x2) (d2 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op x0 (d2 h h)) (d2 h h)), (e1077 x0 h)⟩) (d1 (op x0 (d2 (d2 x0 x2) (d2 x0 x2))) (d2 (d2 x0 x2) (d2 x0 x2))) x2 (e1077 x0 (d2 x0 x2))
  obtain ⟨d3, e1106⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x1 (d2 x0 x0)) (d2 x0 x0)) := ⟨fun x0 x1 => (d1 (op x1 (d2 x0 x0)) (d2 x0 x0)), fun x0 x1 => rfl⟩
  have e1108 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e1106 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x0 (d2 x1 x1)) (d2 x1 x1)))).trans ((e1077 x0 x1) : (d2 x0 (d1 (op x0 (d2 x1 x1)) (d2 x1 x1))) = x1))
  have e1109 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e1106 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op x0 (d2 (d2 x0 x1) (d2 x0 x1))) (d2 (d2 x0 x1) (d2 x0 x1)))).trans ((e1105 x0 x1) : (d1 (op x0 (d2 (d2 x0 x1) (d2 x0 x1))) (d2 (d2 x0 x1) (d2 x0 x1))) = x1))
  have e1129 : ∀ (x0 x1 : M), (op x0 (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x0 x1))) (e1108 x1 x0).symm) : (op x0 (d3 x0 x1)) = (op (d2 x1 (d3 x0 x1)) (d3 x0 x1))).trans ((e29 x1 (d3 x0 x1)) : (op (d2 x1 (d3 x0 x1)) (d3 x0 x1)) = x1))
  have e1159 : ∀ (x0 x1 : M), (op (d2 x0 x0) x1) = x0 := fun x0 x1 => ((((e1109 x0 (op (d2 x0 x0) x1)).symm : (op (d2 x0 x0) x1) = (d3 (d2 x0 (op (d2 x0 x0) x1)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e976 x0 x1)) : (d3 (d2 x0 (op (d2 x0 x0) x1)) x0) = (d3 (d2 x0 x0) x0))).trans ((e1109 x0 x0) : (d3 (d2 x0 x0) x0) = x0))
  have e1246 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e1129 (d2 x1 x1) x0).symm : x0 = (op (d2 x1 x1) (d3 (d2 x1 x1) x0))).trans ((e1159 x1 (d3 (d2 x1 x1) x0)) : (op (d2 x1 x1) (d3 (d2 x1 x1) x0)) = x1))
  intro ua ub
  exact (e1246 ua ua).symm.trans (e1246 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x0 x1) (op x0 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
