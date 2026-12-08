import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op (op (op x1 x2) x0) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op (op (op x1 x2) x0) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x2) x1) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x2) x1) x0))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x3) x0) x0) (op (op (op x0 x2) (op x0 x3)) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op h x0) x0) (op (op (op x0 x2) h) x0)), (e4 x0 h x2)⟩) (op (op (op (op x0 x3) x0) x0) (op (op (op x0 x2) (op x0 x3)) x0)) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x0 x1) x1) (op (op (op x1 x0) x0) x1)) := ⟨fun x0 x1 => (op (op (op x0 x1) x1) (op (op (op x1 x0) x0) x1)), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x1) x1) x0)))).trans ((e4 x0 x1 x1) : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 x1) x1) x0))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op (op x0 x1) x0) x0) (op (op (op x0 (op x0 x1)) (op x0 x1)) x0))).trans ((e7 x0 (op x0 x1) x1) : (op (op (op (op x0 x1) x0) x0) (op (op (op x0 (op x0 x1)) (op x0 x1)) x0)) = x1))
  have e13 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op (op x2 x1) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) (op (op h x1) x0)))) (e4 x0 x2 x0).symm) : (op x0 (op (op (op x1 x0) x0) (op (op x2 x1) x0))) = (op x0 (op (op (op x1 x0) x0) (op (op (op x0 (op (op (op x2 x0) x0) (op (op (op x0 x0) x2) x0))) x1) x0)))).trans ((e4 x0 x1 (op (op (op x2 x0) x0) (op (op (op x0 x0) x2) x0))) : (op x0 (op (op (op x1 x0) x0) (op (op (op x0 (op (op (op x2 x0) x0) (op (op (op x0 x0) x2) x0))) x1) x0))) = x1))
  have e34 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op (op x2 x0) x1)) = (d1 x0 x1) := fun x0 x1 x2 => (((e11 x1 (op (op (op x0 x1) x1) (op (op x2 x0) x1))).symm : (op (op (op x0 x1) x1) (op (op x2 x0) x1)) = (d1 (op x1 (op (op (op x0 x1) x1) (op (op x2 x0) x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e13 x1 x0 x2)) : (d1 (op x1 (op (op (op x0 x1) x1) (op (op x2 x0) x1))) x1) = (d1 x0 x1)))
  have e45 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d1 (d1 x1 x2) (op (op x1 x2) x2)) := fun x0 x1 x2 => (((e11 (op (op x1 x2) x2) (op (op x0 x1) x2)).symm : (op (op x0 x1) x2) = (d1 (op (op (op x1 x2) x2) (op (op x0 x1) x2)) (op (op x1 x2) x2))).trans ((congrArg (fun (h : M) => (d1 h (op (op x1 x2) x2))) (e34 x1 x2 x0)) : (d1 (op (op (op x1 x2) x2) (op (op x0 x1) x2)) (op (op x1 x2) x2)) = (d1 (d1 x1 x2) (op (op x1 x2) x2))))
  have e51 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 x0 x1) (op (op x0 x1) x1)) (op x2 x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e45 x2 x0 x1).symm) : (d1 (d1 (d1 x0 x1) (op (op x0 x1) x1)) (op x2 x0)) = (d1 (op (op x2 x0) x1) (op x2 x0))).trans ((e11 (op x2 x0) x1) : (d1 (op (op x2 x0) x1) (op x2 x0)) = x1))
  have e61 : ∀ (x0 x2 x3 : M), (d1 (d1 x0 (d1 x3 (op x2 x0))) (op (op x0 (d1 x3 (op x2 x0))) (d1 x3 (op x2 x0)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x2 x0))) (fun (h : M) => ⟨(d1 (d1 x0 h) (op (op x0 h) h)), (e51 x0 h x2)⟩) (d1 (d1 x0 (d1 x3 (op x2 x0))) (op (op x0 (d1 x3 (op x2 x0))) (d1 x3 (op x2 x0)))) x3 (e51 x0 (d1 x3 (op x2 x0)) x2)
  obtain ⟨d2, e62⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 x1 x0) (op (op x1 x0) x0)) := ⟨fun x0 x1 => (d1 (d1 x1 x0) (op (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e63 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op (op x0 x1) x1)) = (d2 x1 x0) := fun x0 x1 => ((e62 x1 x0).symm : (d1 (d1 x0 x1) (op (op x0 x1) x1)) = (d2 x1 x0))
  have e64 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e62 x0 x1)) : (d1 (d2 x0 x1) (op x2 x1)) = (d1 (d1 (d1 x1 x0) (op (op x1 x0) x0)) (op x2 x1))).trans ((e51 x1 x0 x2) : (d1 (d1 (d1 x1 x0) (op (op x1 x0) x0)) (op x2 x1)) = x0))
  have e65 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 x2)) x2) = x0 := fun x0 x1 x2 => (((e62 (d1 x0 (op x1 x2)) x2) : (d2 (d1 x0 (op x1 x2)) x2) = (d1 (d1 x2 (d1 x0 (op x1 x2))) (op (op x2 (d1 x0 (op x1 x2))) (d1 x0 (op x1 x2))))).trans ((e61 x2 x1 x0) : (d1 (d1 x2 (d1 x0 (op x1 x2))) (op (op x2 (d1 x0 (op x1 x2))) (d1 x0 (op x1 x2)))) = x0))
  have e80 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d1 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 (d1 x1 x2)) h)) (e10 x2 x1).symm) : (d1 (d2 x0 (d1 x1 x2)) x1) = (d1 (d2 x0 (d1 x1 x2)) (op x2 (d1 x1 x2)))).trans ((e64 x0 (d1 x1 x2) x2) : (d1 (d2 x0 (d1 x1 x2)) (op x2 (d1 x1 x2))) = x0))
  have e81 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e64 x2 x1 x0).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1)))).trans ((e10 (op x0 x1) (d2 x2 x1)) : (op (op x0 x1) (d1 (d2 x2 x1) (op x0 x1))) = (d2 x2 x1)))
  have e97 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e63 x1 x0).symm) : (d2 (d2 x0 x1) x0) = (d2 (d1 (d1 x1 x0) (op (op x1 x0) x0)) x0)).trans ((e65 (d1 x1 x0) (op x1 x0) x0) : (d2 (d1 (d1 x1 x0) (op (op x1 x0) x0)) x0) = (d1 x1 x0)))
  have e100 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x1 x0) := fun x0 x1 x2 => (((e10 x1 (d2 x0 (d1 x1 x2))).symm : (d2 x0 (d1 x1 x2)) = (op x1 (d1 (d2 x0 (d1 x1 x2)) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e80 x0 x1 x2)) : (op x1 (d1 (d2 x0 (d1 x1 x2)) x1)) = (op x1 x0)))
  have e107 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d1 x0 h) x1)) (e81 x0 x2 x1).symm) : (d2 (d1 x0 (d2 x1 x2)) x1) = (d2 (d1 x0 (op (op x0 x2) x1)) x1)).trans ((e65 x0 (op x0 x2) x1) : (d2 (d1 x0 (op (op x0 x2) x1)) x1) = x0))
  have e120 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 (op x0 x2) x2) := fun x0 x1 x2 => (((e97 x2 (d1 x0 x1)).symm : (d1 (d1 x0 x1) x2) = (d2 (d2 x2 (d1 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e100 x2 x0 x1)) : (d2 (d2 x2 (d1 x0 x1)) x2) = (d2 (op x0 x2) x2)))
  have e127 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 x1 (d1 x0 (d2 x1 x2))) := fun x0 x1 x2 => ((((e100 x0 x0 (d2 x1 x2)).symm : (op x0 x0) = (d2 x0 (d1 x0 (d2 x1 x2)))).trans ((congrArg (fun (h : M) => (d2 h (d1 x0 (d2 x1 x2)))) (e107 x0 x1 x2).symm) : (d2 x0 (d1 x0 (d2 x1 x2))) = (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))))).trans ((e97 (d1 x0 (d2 x1 x2)) x1) : (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))) = (d1 x1 (d1 x0 (d2 x1 x2)))))
  have e229 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x1 := fun x0 x1 => ((((e120 x0 (d1 x1 (d2 x0 x0)) x1).symm : (d2 (op x0 x1) x1) = (d1 (d1 x0 (d1 x1 (d2 x0 x0))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e127 x1 x0 x0).symm) : (d1 (d1 x0 (d1 x1 (d2 x0 x0))) x1) = (d1 (op x1 x1) x1))).trans ((e11 x1 x1) : (d1 (op x1 x1) x1) = x1))
  have e253 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => ((((e97 x1 x0).symm : (d1 x0 x1) = (d2 (d2 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e81 x0 x0 x1).symm) : (d2 (d2 x1 x0) x1) = (d2 (op (op x0 x0) x1) x1))).trans ((e229 (op x0 x0) x1) : (d2 (op (op x0 x0) x1) x1) = x1))
  have e267 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e253 x1 x0).symm) : (op x0 x0) = (op x0 (d1 x1 x0))).trans ((e10 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  intro ua ub
  exact (e267 ua ua).symm.trans (e267 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x0 x1) x1) (op (op (op x1 x2) x0) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
