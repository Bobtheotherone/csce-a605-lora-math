import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x0 (op x2 (op x3 x2)))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x0 (op x2 (op x3 x2)))) (op x1 x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x2 (op x3 x2)))) (op x0 x1)) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op x1 (op x2 (op x3 x2)))) (op x0 x1)) x0) = x1)
  have e7 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op x4 x0) (op x2 (op x3 x2)))) (op x0 (op x4 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op h (op x2 (op x3 x2)))) (op x0 h)), (e4 x0 h x2 x3)⟩) (op (op x0 (op (op x4 x0) (op x2 (op x3 x2)))) (op x0 (op x4 x0))) x4 (e4 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 (op x0 (op x0 x0)))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 (op x0 (op x0 x0)))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op x0 (op x0 (op x0 x0)))) (op x1 x0)) x1)).trans ((e4 x1 x0 x0 x0) : (op (op (op x1 (op x0 (op x0 (op x0 x0)))) (op x1 x0)) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) (op x0 x1))))) (op x1 (op x0 x1)))).trans ((e7 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) (op x0 x1))))) (op x1 (op x0 x1))) = x0))
  have e13 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x2 x3))) (op x0 x1)) x0) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 (op x2 h))) (op x0 x1)) x0)) (e4 x2 x3 x0 x0).symm) : (op (op (op x0 (op x1 (op x2 x3))) (op x0 x1)) x0) = (op (op (op x0 (op x1 (op x2 (op (op (op x2 (op x3 (op x0 (op x0 x0)))) (op x2 x3)) x2)))) (op x0 x1)) x0)).trans ((e4 x0 x1 x2 (op (op x2 (op x3 (op x0 (op x0 x0)))) (op x2 x3))) : (op (op (op x0 (op x1 (op x2 (op (op (op x2 (op x3 (op x0 (op x0 x0)))) (op x2 x3)) x2)))) (op x0 x1)) x0) = x1))
  have e41 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) (op x0 x1)) x0)) (e10 x2 x0).symm) : (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) = (op (op (op x0 (op x1 (op (d1 x2 x0) x0))) (op x0 x1)) x0)).trans ((e13 x0 x1 (d1 x2 x0) x0) : (op (op (op x0 (op x1 (op (d1 x2 x0) x0))) (op x0 x1)) x0) = x1))
  have e58 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 x1 x0) := fun x0 x1 x2 => (((e11 (op (op x0 (op x1 x2)) (op x0 x1)) x0).symm : (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e41 x0 x1 x2)) : (d1 (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0) = (d1 x1 x0)))
  have e80 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d1 x1 x0) (op x0 x1)) := fun x0 x1 x2 => (((e11 (op x0 (op x1 x2)) (op x0 x1)).symm : (op x0 (op x1 x2)) = (d1 (op (op x0 (op x1 x2)) (op x0 x1)) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e58 x0 x1 x2)) : (d1 (op (op x0 (op x1 x2)) (op x0 x1)) (op x0 x1)) = (d1 (d1 x1 x0) (op x0 x1))))
  have e85 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x2))) (e80 x1 x0 x2).symm) : (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x0 x2)) = (d1 (op x1 (op x0 x2)) (op x0 x2))).trans ((e11 x1 (op x0 x2)) : (d1 (op x1 (op x0 x2)) (op x0 x2)) = x1))
  have e92 : ∀ (x0 x2 x3 : M), (d1 (d1 x0 (d1 x3 (op x0 x2))) (op (d1 x3 (op x0 x2)) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x0 x2))) (fun (h : M) => ⟨(d1 (d1 x0 h) (op h x0)), (e85 x0 h x2)⟩) (d1 (d1 x0 (d1 x3 (op x0 x2))) (op (d1 x3 (op x0 x2)) x0)) x3 (e85 x0 (d1 x3 (op x0 x2)) x2)
  obtain ⟨d2, e93⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 x1 x0) (op x0 x1)) := ⟨fun x0 x1 => (d1 (d1 x1 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e94 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e93 x1 x0).symm : (d1 (d1 x0 x1) (op x1 x0)) = (d2 x1 x0))
  have e95 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e93 x0 x1)) : (d1 (d2 x0 x1) (op x1 x2)) = (d1 (d1 (d1 x1 x0) (op x0 x1)) (op x1 x2))).trans ((e85 x1 x0 x2) : (d1 (d1 (d1 x1 x0) (op x0 x1)) (op x1 x2)) = x0))
  have e96 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((e93 (d1 x0 (op x1 x2)) x1) : (d2 (d1 x0 (op x1 x2)) x1) = (d1 (d1 x1 (d1 x0 (op x1 x2))) (op (d1 x0 (op x1 x2)) x1))).trans ((e92 x1 x2 x0) : (d1 (d1 x1 (d1 x0 (op x1 x2))) (op (d1 x0 (op x1 x2)) x1)) = x0))
  have e110 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d1 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 (d1 x1 x2)) h)) (e10 x1 x2).symm) : (d1 (d2 x0 (d1 x1 x2)) x1) = (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2))).trans ((e95 x0 (d1 x1 x2) x2) : (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2)) = x0))
  have e111 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e95 x0 x1 x2).symm) : (op x0 (op x1 x2)) = (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2))).trans ((e10 (d2 x0 x1) (op x1 x2)) : (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2)) = (d2 x0 x1)))
  have e127 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e94 x1 x0).symm) : (d2 (d2 x0 x1) x0) = (d2 (d1 (d1 x1 x0) (op x0 x1)) x0)).trans ((e96 (d1 x1 x0) x0 x1) : (d2 (d1 (d1 x1 x0) (op x0 x1)) x0) = (d1 x1 x0)))
  have e130 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e10 (d2 x0 (d1 x1 x2)) x1).symm : (d2 x0 (d1 x1 x2)) = (op (d1 (d2 x0 (d1 x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e110 x0 x1 x2)) : (op (d1 (d2 x0 (d1 x1 x2)) x1) x1) = (op x0 x1)))
  have e137 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d1 x0 h) x1)) (e111 x1 x2 x0).symm) : (d2 (d1 x0 (d2 x1 x2)) x1) = (d2 (d1 x0 (op x1 (op x2 x0))) x1)).trans ((e96 x0 x1 (op x2 x0)) : (d2 (d1 x0 (op x1 (op x2 x0))) x1) = x0))
  have e154 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 (op x2 x0) x2) := fun x0 x1 x2 => (((e127 x2 (d1 x0 x1)).symm : (d1 (d1 x0 x1) x2) = (d2 (d2 x2 (d1 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e130 x2 x0 x1)) : (d2 (d2 x2 (d1 x0 x1)) x2) = (d2 (op x2 x0) x2)))
  have e161 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 x1 (d1 x0 (d2 x1 x2))) := fun x0 x1 x2 => ((((e130 x0 x0 (d2 x1 x2)).symm : (op x0 x0) = (d2 x0 (d1 x0 (d2 x1 x2)))).trans ((congrArg (fun (h : M) => (d2 h (d1 x0 (d2 x1 x2)))) (e137 x0 x1 x2).symm) : (d2 x0 (d1 x0 (d2 x1 x2))) = (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))))).trans ((e127 (d1 x0 (d2 x1 x2)) x1) : (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))) = (d1 x1 (d1 x0 (d2 x1 x2)))))
  have e280 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x0 := fun x0 x1 => ((((e154 x1 (d1 x0 (d2 x1 x0)) x0).symm : (d2 (op x0 x1) x0) = (d1 (d1 x1 (d1 x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e161 x0 x1 x0).symm) : (d1 (d1 x1 (d1 x0 (d2 x1 x0))) x0) = (d1 (op x0 x0) x0))).trans ((e11 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e302 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => ((((e127 x1 x0).symm : (d1 x0 x1) = (d2 (d2 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e111 x1 x0 x0).symm) : (d2 (d2 x1 x0) x1) = (d2 (op x1 (op x0 x0)) x1))).trans ((e280 x1 (op x0 x0)) : (d2 (op x1 (op x0 x0)) x1) = x1))
  have e317 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e302 x1 x0).symm) : (op x0 x0) = (op (d1 x1 x0) x0)).trans ((e10 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e317 ua ua).symm.trans (e317 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x0 (op x2 (op x3 x2)))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
