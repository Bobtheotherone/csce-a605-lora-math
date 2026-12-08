import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x1 x0) x0) x1)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x1 x0) x0) x1)) (op (op x2 x1) x1))) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op (op x0 x1) x1) x0)) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op (op x0 x1) x1) x0)) (op (op x2 x0) x0))) = x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op (op x1 x0) x0) x1)) := ⟨fun x0 x1 => (op x0 (op (op (op x1 x0) x0) x1)), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op x0 (op (op (op x1 x0) x0) x1)) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op x0 (op (op (op x1 x0) x0) x1)) = (d1 x0 x1))
  have e19 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (e13 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 (op (op (op x0 x1) x1) x0)) (op (op x2 x0) x0)))).trans ((e6 x0 x1 x2) : (op x0 (op (op x1 (op (op (op x0 x1) x1) x0)) (op (op x2 x0) x0))) = x1))
  have e20 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op (op x2 x0) x0)), (e19 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) x3 (e19 x0 (op x0 x3) x2)
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e21 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op (op x1 x0) x0)))).trans ((e19 x0 x1 x1) : (op x0 (op (d1 x1 x0) (op (op x1 x0) x0))) = x1))
  have e24 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e21 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0))).trans ((e20 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0)) = x1))
  have e25 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1 := fun x0 x1 x2 => ((e20 x0 x2 x1) : (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1)
  have e26 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op (op x2 x0) x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (fun (h : M) => ⟨(d1 h x0), (e19 x0 h x2)⟩) (d1 (op x0 (op x3 (op (op x2 x0) x0))) x0) x3 (e19 x0 (op x0 (op x3 (op (op x2 x0) x0))) x2)
  have e27 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op (op x2 x0) x0))) x0) = x1 := fun x0 x1 x2 => ((e26 x0 x2 x1) : (d1 (op x0 (op x1 (op (op x2 x0) x0))) x0) = x1)
  have e54 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d2 x2 (d1 (op x1 x2) x1)) := fun x0 x1 x2 => (((e24 (d1 (op x1 x2) x1) (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x1 x2) x1))) (e25 x1 x2 x0)) : (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1)) = (d2 x2 (d1 (op x1 x2) x1))))
  have e61 : ∀ (x0 : M), (d1 (op x0 (d1 x0 x0)) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 (op x0 h) x0)) (e13 x0 x0).symm) : (d1 (op x0 (d1 x0 x0)) x0) = (d1 (op x0 (op x0 (op (op (op x0 x0) x0) x0))) x0)).trans ((e27 x0 x0 (op x0 x0)) : (d1 (op x0 (op x0 (op (op (op x0 x0) x0) x0))) x0) = x0))
  have e73 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = (d1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op x1 x0) x0))) (e61 x0).symm) : (op x0 (op (op x1 x0) x0)) = (op (d1 (op x0 (d1 x0 x0)) x0) (op (op x1 x0) x0))).trans ((e25 x0 (d1 x0 x0) x1) : (op (d1 (op x0 (d1 x0 x0)) x0) (op (op x1 x0) x0)) = (d1 x0 x0)))
  have e85 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 (d1 x1 x1) x1) := fun x0 x1 => (((e24 x1 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op x1 (op (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e73 x1 x0)) : (d2 (op x1 (op (op x0 x1) x1)) x1) = (d2 (d1 x1 x1) x1)))
  have e98 : ∀ (x0 x1 : M), (d2 (d2 (d1 x0 x0) x0) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e85 x1 x0).symm) : (d2 (d2 (d1 x0 x0) x0) (op x1 x0)) = (d2 (op (op x1 x0) x0) (op x1 x0))).trans ((e24 (op x1 x0) x0) : (d2 (op (op x1 x0) x0) (op x1 x0)) = x0))
  have e118 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x1) (op x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x2 x1))) (e85 x0 x1)) : (d2 (op (op x0 x1) x1) (op x2 x1)) = (d2 (d2 (d1 x1 x1) x1) (op x2 x1))).trans ((e98 x1 x2) : (d2 (d2 (d1 x1 x1) x1) (op x2 x1)) = x1))
  have e123 : ∀ (x0 x1 x2 : M), (d2 (op x0 (d2 x0 x1)) (op x2 (d2 x0 x1))) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op h (d2 x0 x1)) (op x2 (d2 x0 x1)))) (e23 x1 x0).symm) : (d2 (op x0 (d2 x0 x1)) (op x2 (d2 x0 x1))) = (d2 (op (op x1 (d2 x0 x1)) (d2 x0 x1)) (op x2 (d2 x0 x1)))).trans ((e118 x1 (d2 x0 x1) x2) : (d2 (op (op x1 (d2 x0 x1)) (d2 x0 x1)) (op x2 (d2 x0 x1))) = (d2 x0 x1)))
  have e1058 : ∀ (x0 x1 : M), (d2 x0 (op x1 (d2 x0 x0))) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 (d2 x0 x0)))) (e23 x0 x0).symm) : (d2 x0 (op x1 (d2 x0 x0))) = (d2 (op x0 (d2 x0 x0)) (op x1 (d2 x0 x0)))).trans ((e123 x0 x0 x1) : (d2 (op x0 (d2 x0 x0)) (op x1 (d2 x0 x0))) = (d2 x0 x0)))
  have e1084 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x1)) (d2 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (d2 x1 x1)) h)) (e1058 x1 x0).symm) : (op (op x0 (d2 x1 x1)) (d2 x1 x1)) = (op (op x0 (d2 x1 x1)) (d2 x1 (op x0 (d2 x1 x1))))).trans ((e23 (op x0 (d2 x1 x1)) x1) : (op (op x0 (d2 x1 x1)) (d2 x1 (op x0 (d2 x1 x1)))) = x1))
  have e1092 : ∀ (x0 x1 : M), (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1))) = x1 := fun x0 x1 => (((e54 x0 (d2 x1 x1) x0).symm : (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1))) = (op (op x0 (d2 x1 x1)) (d2 x1 x1))).trans ((e1084 x0 x1) : (op (op x0 (d2 x1 x1)) (d2 x1 x1)) = x1))
  have e1118 : ∀ (x0 x2 : M), (d1 (op (d2 (d2 x0 x2) (d2 x0 x2)) x0) (d2 (d2 x0 x2) (d2 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op (d2 h h) x0) (d2 h h)), (e1092 x0 h)⟩) (d1 (op (d2 (d2 x0 x2) (d2 x0 x2)) x0) (d2 (d2 x0 x2) (d2 x0 x2))) x2 (e1092 x0 (d2 x0 x2))
  obtain ⟨d5, e1119⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (op (d2 x0 x0) x1) (d2 x0 x0)) := ⟨fun x0 x1 => (d1 (op (d2 x0 x0) x1) (d2 x0 x0)), fun x0 x1 => rfl⟩
  have e1121 : ∀ (x0 x1 : M), (d2 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e1119 x1 x0)) : (d2 x0 (d5 x1 x0)) = (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1)))).trans ((e1092 x0 x1) : (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1))) = x1))
  have e1122 : ∀ (x0 x1 : M), (d5 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e1119 (d2 x0 x1) x0) : (d5 (d2 x0 x1) x0) = (d1 (op (d2 (d2 x0 x1) (d2 x0 x1)) x0) (d2 (d2 x0 x1) (d2 x0 x1)))).trans ((e1118 x0 x1) : (d1 (op (d2 (d2 x0 x1) (d2 x0 x1)) x0) (d2 (d2 x0 x1) (d2 x0 x1))) = x1))
  have e1133 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e1121 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d2 x1 (d5 x0 x1)))).trans ((e23 (d5 x0 x1) x1) : (op (d5 x0 x1) (d2 x1 (d5 x0 x1))) = x1))
  have e1161 : ∀ (x0 x1 : M), (op x0 (d2 x1 x1)) = x1 := fun x0 x1 => ((((e1122 x1 (op x0 (d2 x1 x1))).symm : (op x0 (d2 x1 x1)) = (d5 (d2 x1 (op x0 (d2 x1 x1))) x1)).trans ((congrArg (fun (h : M) => (d5 h x1)) (e1058 x1 x0)) : (d5 (d2 x1 (op x0 (d2 x1 x1))) x1) = (d5 (d2 x1 x1) x1))).trans ((e1122 x1 x1) : (d5 (d2 x1 x1) x1) = x1))
  have e1221 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e1133 (d2 x1 x1) x0).symm : x0 = (op (d5 (d2 x1 x1) x0) (d2 x1 x1))).trans ((e1161 (d5 (d2 x1 x1) x0) x1) : (op (d5 (d2 x1 x1) x0) (d2 x1 x1)) = x1))
  intro ua ub
  exact (e1221 ua ua).symm.trans (e1221 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x1 x0) x0) x1)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
