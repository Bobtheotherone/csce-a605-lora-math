import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 (op (op (op x2 x0) x0) x1))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 (op (op (op x2 x0) x0) x1))) (op x1 x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op (op (op x2 x1) x1) x0))) (op x0 x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op x1 (op (op (op x2 x1) x1) x0))) (op x0 x1)) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x3 x0) (op (op (op x2 (op x3 x0)) (op x3 x0)) x0))) (op x0 (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op h (op (op (op x2 h) h) x0))) (op x0 h)), (e2 x0 h x2)⟩) (op (op x0 (op (op x3 x0) (op (op (op x2 (op x3 x0)) (op x3 x0)) x0))) (op x0 (op x3 x0))) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 (op (op (op x0 x0) x0) x1))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 (op (op (op x0 x0) x0) x1))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op x0 (op (op (op x0 x0) x0) x1))) (op x1 x0)) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 (op x0 (op (op (op x0 x0) x0) x1))) (op x1 x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x1))) (op x1 (op x0 x1)))).trans ((e3 x1 (op x0 x1) x0) : (op (op x1 (op (op x0 x1) (op (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x1))) (op x1 (op x0 x1))) = x0))
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op (op x2 x1) x0))) (op x0 x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 (op (op h x1) x0))) (op x0 x1)) x0)) (e2 x1 x2 x0).symm) : (op (op (op x0 (op x1 (op (op x2 x1) x0))) (op x0 x1)) x0) = (op (op (op x0 (op x1 (op (op (op (op (op x1 (op x2 (op (op (op x0 x2) x2) x1))) (op x1 x2)) x1) x1) x0))) (op x0 x1)) x0)).trans ((e2 x0 x1 (op (op x1 (op x2 (op (op (op x0 x2) x2) x1))) (op x1 x2))) : (op (op (op x0 (op x1 (op (op (op (op (op x1 (op x2 (op (op (op x0 x2) x2) x1))) (op x1 x2)) x1) x1) x0))) (op x0 x1)) x0) = x1))
  have e19 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x2 x0))) (op x0 x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 (op h x0))) (op x0 x1)) x0)) (e6 x2 x1).symm) : (op (op (op x0 (op x1 (op x2 x0))) (op x0 x1)) x0) = (op (op (op x0 (op x1 (op (op (d1 x2 x1) x1) x0))) (op x0 x1)) x0)).trans ((e9 x0 x1 (d1 x2 x1)) : (op (op (op x0 (op x1 (op (op (d1 x2 x1) x1) x0))) (op x0 x1)) x0) = x1))
  have e27 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) (op x0 x1)) x0)) (e6 x2 x0).symm) : (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) = (op (op (op x0 (op x1 (op (d1 x2 x0) x0))) (op x0 x1)) x0)).trans ((e19 x0 x1 (d1 x2 x0)) : (op (op (op x0 (op x1 (op (d1 x2 x0) x0))) (op x0 x1)) x0) = x1))
  have e47 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 x1 x0) := fun x0 x1 x2 => (((e7 (op (op x0 (op x1 x2)) (op x0 x1)) x0).symm : (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e27 x0 x1 x2)) : (d1 (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0) = (d1 x1 x0)))
  have e62 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d1 x1 x0) (op x0 x1)) := fun x0 x1 x2 => (((e7 (op x0 (op x1 x2)) (op x0 x1)).symm : (op x0 (op x1 x2)) = (d1 (op (op x0 (op x1 x2)) (op x0 x1)) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e47 x0 x1 x2)) : (d1 (op (op x0 (op x1 x2)) (op x0 x1)) (op x0 x1)) = (d1 (d1 x1 x0) (op x0 x1))))
  have e68 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x2))) (e62 x1 x0 x2).symm) : (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x0 x2)) = (d1 (op x1 (op x0 x2)) (op x0 x2))).trans ((e7 x1 (op x0 x2)) : (d1 (op x1 (op x0 x2)) (op x0 x2)) = x1))
  have e75 : ∀ (x0 x2 x3 : M), (d1 (d1 x0 (d1 x3 (op x0 x2))) (op (d1 x3 (op x0 x2)) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x0 x2))) (fun (h : M) => ⟨(d1 (d1 x0 h) (op h x0)), (e68 x0 h x2)⟩) (d1 (d1 x0 (d1 x3 (op x0 x2))) (op (d1 x3 (op x0 x2)) x0)) x3 (e68 x0 (d1 x3 (op x0 x2)) x2)
  obtain ⟨d2, e76⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 x1 x0) (op x0 x1)) := ⟨fun x0 x1 => (d1 (d1 x1 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e77 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e76 x1 x0).symm : (d1 (d1 x0 x1) (op x1 x0)) = (d2 x1 x0))
  have e78 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e76 x0 x1)) : (d1 (d2 x0 x1) (op x1 x2)) = (d1 (d1 (d1 x1 x0) (op x0 x1)) (op x1 x2))).trans ((e68 x1 x0 x2) : (d1 (d1 (d1 x1 x0) (op x0 x1)) (op x1 x2)) = x0))
  have e79 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((e76 (d1 x0 (op x1 x2)) x1) : (d2 (d1 x0 (op x1 x2)) x1) = (d1 (d1 x1 (d1 x0 (op x1 x2))) (op (d1 x0 (op x1 x2)) x1))).trans ((e75 x1 x2 x0) : (d1 (d1 x1 (d1 x0 (op x1 x2))) (op (d1 x0 (op x1 x2)) x1)) = x0))
  have e93 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d1 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 (d1 x1 x2)) h)) (e6 x1 x2).symm) : (d1 (d2 x0 (d1 x1 x2)) x1) = (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2))).trans ((e78 x0 (d1 x1 x2) x2) : (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2)) = x0))
  have e94 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e78 x0 x1 x2).symm) : (op x0 (op x1 x2)) = (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2))).trans ((e6 (d2 x0 x1) (op x1 x2)) : (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2)) = (d2 x0 x1)))
  have e110 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e77 x1 x0).symm) : (d2 (d2 x0 x1) x0) = (d2 (d1 (d1 x1 x0) (op x0 x1)) x0)).trans ((e79 (d1 x1 x0) x0 x1) : (d2 (d1 (d1 x1 x0) (op x0 x1)) x0) = (d1 x1 x0)))
  have e113 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e6 (d2 x0 (d1 x1 x2)) x1).symm : (d2 x0 (d1 x1 x2)) = (op (d1 (d2 x0 (d1 x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e93 x0 x1 x2)) : (op (d1 (d2 x0 (d1 x1 x2)) x1) x1) = (op x0 x1)))
  have e120 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d1 x0 h) x1)) (e94 x1 x2 x0).symm) : (d2 (d1 x0 (d2 x1 x2)) x1) = (d2 (d1 x0 (op x1 (op x2 x0))) x1)).trans ((e79 x0 x1 (op x2 x0)) : (d2 (d1 x0 (op x1 (op x2 x0))) x1) = x0))
  have e137 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 (op x2 x0) x2) := fun x0 x1 x2 => (((e110 x2 (d1 x0 x1)).symm : (d1 (d1 x0 x1) x2) = (d2 (d2 x2 (d1 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e113 x2 x0 x1)) : (d2 (d2 x2 (d1 x0 x1)) x2) = (d2 (op x2 x0) x2)))
  have e144 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 x1 (d1 x0 (d2 x1 x2))) := fun x0 x1 x2 => ((((e113 x0 x0 (d2 x1 x2)).symm : (op x0 x0) = (d2 x0 (d1 x0 (d2 x1 x2)))).trans ((congrArg (fun (h : M) => (d2 h (d1 x0 (d2 x1 x2)))) (e120 x0 x1 x2).symm) : (d2 x0 (d1 x0 (d2 x1 x2))) = (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))))).trans ((e110 (d1 x0 (d2 x1 x2)) x1) : (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))) = (d1 x1 (d1 x0 (d2 x1 x2)))))
  have e263 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x0 := fun x0 x1 => ((((e137 x1 (d1 x0 (d2 x1 x0)) x0).symm : (d2 (op x0 x1) x0) = (d1 (d1 x1 (d1 x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e144 x0 x1 x0).symm) : (d1 (d1 x1 (d1 x0 (d2 x1 x0))) x0) = (d1 (op x0 x0) x0))).trans ((e7 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e285 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => ((((e110 x1 x0).symm : (d1 x0 x1) = (d2 (d2 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e94 x1 x0 x0).symm) : (d2 (d2 x1 x0) x1) = (d2 (op x1 (op x0 x0)) x1))).trans ((e263 x1 (op x0 x0)) : (d2 (op x1 (op x0 x0)) x1) = x1))
  have e300 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e285 x1 x0).symm) : (op x0 x0) = (op (d1 x1 x0) x0)).trans ((e6 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e300 ua ua).symm.trans (e300 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 (op (op (op x2 x0) x0) x1))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
