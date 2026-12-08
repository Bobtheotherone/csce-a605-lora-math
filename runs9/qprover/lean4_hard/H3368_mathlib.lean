import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 x1)) (op x0 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 x1)) (op x0 x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) (op x2 x0)) (op x2 x2)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) (op x2 x0)) (op x2 x2)) x0) = x2)
  have e7 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) x0) (op (op x3 x0) x0)) (op (op x3 x0) (op x3 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x0) (op h x0)) (op h h)), (e4 x0 x1 h)⟩) (op (op (op (op x0 x1) x0) (op (op x3 x0) x0)) (op (op x3 x0) (op x3 x0))) x3 (e4 x0 x1 (op x3 x0))
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) x1) (op x0 x1)) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x1) (op x0 x1)) (op x0 x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x0) (op x1 x0)) (op x1 x1)) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op (op (op x0 x1) x0) (op x1 x0)) (op x1 x1)) = (d1 x1 x0))
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) x1) (op x0 x1)) (op x0 x0)) x1)).trans ((e4 x1 x0 x0) : (op (op (op (op (op x1 x0) x1) (op x0 x1)) (op x0 x0)) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) x1) (op (op x0 x1) x1)) (op (op x0 x1) (op x0 x1)))).trans ((e7 x1 (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) x1) (op (op x0 x1) x1)) (op (op x0 x1) (op x0 x1))) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x2 x0)) (op x2 x2)) = (d1 x2 x0) := fun x0 x1 x2 => (((e11 (op (op (op (op x0 x1) x0) (op x2 x0)) (op x2 x2)) x0).symm : (op (op (op (op x0 x1) x0) (op x2 x0)) (op x2 x2)) = (d1 (op (op (op (op (op x0 x1) x0) (op x2 x0)) (op x2 x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e4 x0 x1 x2)) : (d1 (op (op (op (op (op x0 x1) x0) (op x2 x0)) (op x2 x2)) x0) x0) = (d1 x2 x0)))
  have e21 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x0 x0)) = (op (op (op x1 x0) x1) (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e9 x1 x0).symm) : (d1 (d1 x0 x1) (op x0 x0)) = (d1 (op (op (op (op x1 x0) x1) (op x0 x1)) (op x0 x0)) (op x0 x0))).trans ((e11 (op (op (op x1 x0) x1) (op x0 x1)) (op x0 x0)) : (d1 (op (op (op (op x1 x0) x1) (op x0 x1)) (op x0 x0)) (op x0 x0)) = (op (op (op x1 x0) x1) (op x0 x1))))
  have e29 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) (op x0 x0)) = (op (op (op x1 x2) x1) (op x0 x1)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e17 x1 x2 x0).symm) : (d1 (d1 x0 x1) (op x0 x0)) = (d1 (op (op (op (op x1 x2) x1) (op x0 x1)) (op x0 x0)) (op x0 x0))).trans ((e11 (op (op (op x1 x2) x1) (op x0 x1)) (op x0 x0)) : (d1 (op (op (op (op x1 x2) x1) (op x0 x1)) (op x0 x0)) (op x0 x0)) = (op (op (op x1 x2) x1) (op x0 x1))))
  have e34 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) (op x0 x0)) (op x0 x1)) = (op (op x1 x0) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e21 x0 x1)) : (d1 (d1 (d1 x0 x1) (op x0 x0)) (op x0 x1)) = (d1 (op (op (op x1 x0) x1) (op x0 x1)) (op x0 x1))).trans ((e11 (op (op x1 x0) x1) (op x0 x1)) : (d1 (op (op (op x1 x0) x1) (op x0 x1)) (op x0 x1)) = (op (op x1 x0) x1)))
  have e60 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (op (op x0 x2) x0) := fun x0 x1 x2 => ((((e11 (op (op x0 x1) x0) (op x2 x0)).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) (op x2 x0)) (op x2 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e29 x2 x0 x1).symm) : (d1 (op (op (op x0 x1) x0) (op x2 x0)) (op x2 x0)) = (d1 (d1 (d1 x2 x0) (op x2 x2)) (op x2 x0)))).trans ((e34 x2 x0) : (d1 (d1 (d1 x2 x0) (op x2 x2)) (op x2 x0)) = (op (op x0 x2) x0)))
  have e63 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e11 (op x0 x1) x0).symm : (op x0 x1) = (d1 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e60 x0 x2 x1).symm) : (d1 (op (op x0 x1) x0) x0) = (d1 (op (op x0 x2) x0) x0))).trans ((e11 (op x0 x2) x0) : (d1 (op (op x0 x2) x0) x0) = (op x0 x2)))
  have e77 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e63 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e10 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e94 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x0) = (op (op x0 x2) x3) := fun x0 x1 x2 x3 => (((e60 x0 x2 x1).symm : (op (op x0 x1) x0) = (op (op x0 x2) x0)).trans ((e63 (op x0 x2) x0 x3) : (op (op x0 x2) x0) = (op (op x0 x2) x3)))
  have e124 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) x2) x3) = (d1 x1 x0) := fun x0 x1 x2 x3 => ((((e94 (op (op x0 x1) x0) (op x1 x0) x2 x3).symm : (op (op (op (op x0 x1) x0) x2) x3) = (op (op (op (op x0 x1) x0) (op x1 x0)) (op (op x0 x1) x0))).trans ((congrArg (fun (h : M) => (op h (op (op x0 x1) x0))) (e21 x1 x0).symm) : (op (op (op (op x0 x1) x0) (op x1 x0)) (op (op x0 x1) x0)) = (op (d1 (d1 x1 x0) (op x1 x1)) (op (op x0 x1) x0)))).trans ((e77 (d1 x1 x0) (op x1 x1) (op (op x0 x1) x0)) : (op (d1 (d1 x1 x0) (op x1 x1)) (op (op x0 x1) x0)) = (d1 x1 x0)))
  have e227 : ∀ (x0 x1 x2 : M), (d1 x0 (op x0 x1)) = x2 := fun x0 x1 x2 => (((((e124 (op x0 x1) x0 x0 x0).symm : (d1 x0 (op x0 x1)) = (op (op (op (op (op x0 x1) x0) (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (op (op (op h (op x0 x1)) x0) x0)) (e60 x0 x1 x2)) : (op (op (op (op (op x0 x1) x0) (op x0 x1)) x0) x0) = (op (op (op (op (op x0 x2) x0) (op x0 x1)) x0) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e124 x0 x2 (op x0 x1) x0)) : (op (op (op (op (op x0 x2) x0) (op x0 x1)) x0) x0) = (op (d1 x2 x0) x0))).trans ((e77 x2 x0 x0) : (op (d1 x2 x0) x0) = x2))
  intro ua ub
  exact (e227 ua ua ua).symm.trans (e227 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) (op x0 x1)) (op x0 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
