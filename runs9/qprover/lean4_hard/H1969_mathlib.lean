import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x0 (op x2 (op x1 x3)))) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x0 (op x2 (op x1 x3)))) (op x1 (op x1 x0))) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 (op x2 (op x0 x3)))) (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op x1 (op x2 (op x0 x3)))) (op x0 (op x0 x1))) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op x4 x0) (op x2 (op x0 x3)))) (op x0 (op x0 (op x4 x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op h (op x2 (op x0 x3)))) (op x0 (op x0 h))), (e2 x0 h x2 x3)⟩) (op (op x0 (op (op x4 x0) (op x2 (op x0 x3)))) (op x0 (op x0 (op x4 x0)))) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 (op x0 (op x1 x0)))) (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op (op x1 (op x0 (op x0 (op x1 x0)))) (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op x0 (op x0 (op x1 x0)))) (op x1 (op x1 x0))) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op x1 (op x0 (op x0 (op x1 x0)))) (op x1 (op x1 x0))) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op x0 x1) (op (op x0 x1) (op x1 (op x0 x1))))) (op x1 (op x1 (op x0 x1))))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op x0 x1) (op (op x0 x1) (op x1 (op x0 x1))))) (op x1 (op x1 (op x0 x1)))) = x0))
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) (op x0 (op x0 x1))) x0)) (e2 (op x0 x0) x2 x0 x0).symm) : (op (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0) = (op (op (op x0 (op x1 (op (op (op (op x0 x0) (op x2 (op x0 (op (op x0 x0) x0)))) (op (op x0 x0) (op (op x0 x0) x2))) (op x0 x0)))) (op x0 (op x0 x1))) x0)).trans ((e2 x0 x1 (op (op (op x0 x0) (op x2 (op x0 (op (op x0 x0) x0)))) (op (op x0 x0) (op (op x0 x0) x2))) x0) : (op (op (op x0 (op x1 (op (op (op (op x0 x0) (op x2 (op x0 (op (op x0 x0) x0)))) (op (op x0 x0) (op (op x0 x0) x2))) (op x0 x0)))) (op x0 (op x0 x1))) x0) = x1))
  have e25 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) = (d1 x1 x0) := fun x0 x1 x2 => (((e7 (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0).symm : (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) = (d1 (op (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e9 x0 x1 x2)) : (d1 (op (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) x0) x0) = (d1 x1 x0)))
  have e43 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d1 x1 x0) (op x0 (op x0 x1))) := fun x0 x1 x2 => (((e7 (op x0 (op x1 x2)) (op x0 (op x0 x1))).symm : (op x0 (op x1 x2)) = (d1 (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) (op x0 (op x0 x1)))).trans ((congrArg (fun (h : M) => (d1 h (op x0 (op x0 x1)))) (e25 x0 x1 x2)) : (d1 (op (op x0 (op x1 x2)) (op x0 (op x0 x1))) (op x0 (op x0 x1))) = (d1 (d1 x1 x0) (op x0 (op x0 x1)))))
  have e48 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 x0 x1) (op x1 (op x1 x0))) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x2))) (e43 x1 x0 x2).symm) : (d1 (d1 (d1 x0 x1) (op x1 (op x1 x0))) (op x0 x2)) = (d1 (op x1 (op x0 x2)) (op x0 x2))).trans ((e7 x1 (op x0 x2)) : (d1 (op x1 (op x0 x2)) (op x0 x2)) = x1))
  have e58 : ∀ (x0 x2 x3 : M), (d1 (d1 x0 (d1 x3 (op x0 x2))) (op (d1 x3 (op x0 x2)) (op (d1 x3 (op x0 x2)) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x0 x2))) (fun (h : M) => ⟨(d1 (d1 x0 h) (op h (op h x0))), (e48 x0 h x2)⟩) (d1 (d1 x0 (d1 x3 (op x0 x2))) (op (d1 x3 (op x0 x2)) (op (d1 x3 (op x0 x2)) x0))) x3 (e48 x0 (d1 x3 (op x0 x2)) x2)
  obtain ⟨d2, e59⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 x1 x0) (op x0 (op x0 x1))) := ⟨fun x0 x1 => (d1 (d1 x1 x0) (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e60 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x1 (op x1 x0))) = (d2 x1 x0) := fun x0 x1 => ((e59 x1 x0).symm : (d1 (d1 x0 x1) (op x1 (op x1 x0))) = (d2 x1 x0))
  have e61 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e59 x0 x1)) : (d1 (d2 x0 x1) (op x1 x2)) = (d1 (d1 (d1 x1 x0) (op x0 (op x0 x1))) (op x1 x2))).trans ((e48 x1 x0 x2) : (d1 (d1 (d1 x1 x0) (op x0 (op x0 x1))) (op x1 x2)) = x0))
  have e62 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((e59 (d1 x0 (op x1 x2)) x1) : (d2 (d1 x0 (op x1 x2)) x1) = (d1 (d1 x1 (d1 x0 (op x1 x2))) (op (d1 x0 (op x1 x2)) (op (d1 x0 (op x1 x2)) x1)))).trans ((e58 x1 x2 x0) : (d1 (d1 x1 (d1 x0 (op x1 x2))) (op (d1 x0 (op x1 x2)) (op (d1 x0 (op x1 x2)) x1))) = x0))
  have e77 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d1 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 (d1 x1 x2)) h)) (e6 x1 x2).symm) : (d1 (d2 x0 (d1 x1 x2)) x1) = (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2))).trans ((e61 x0 (d1 x1 x2) x2) : (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2)) = x0))
  have e78 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e61 x0 x1 x2).symm) : (op x0 (op x1 x2)) = (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2))).trans ((e6 (d2 x0 x1) (op x1 x2)) : (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2)) = (d2 x0 x1)))
  have e94 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e60 x1 x0).symm) : (d2 (d2 x0 x1) x0) = (d2 (d1 (d1 x1 x0) (op x0 (op x0 x1))) x0)).trans ((e62 (d1 x1 x0) x0 (op x0 x1)) : (d2 (d1 (d1 x1 x0) (op x0 (op x0 x1))) x0) = (d1 x1 x0)))
  have e97 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e6 (d2 x0 (d1 x1 x2)) x1).symm : (d2 x0 (d1 x1 x2)) = (op (d1 (d2 x0 (d1 x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e77 x0 x1 x2)) : (op (d1 (d2 x0 (d1 x1 x2)) x1) x1) = (op x0 x1)))
  have e104 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d1 x0 h) x1)) (e78 x1 x2 x0).symm) : (d2 (d1 x0 (d2 x1 x2)) x1) = (d2 (d1 x0 (op x1 (op x2 x0))) x1)).trans ((e62 x0 x1 (op x2 x0)) : (d2 (d1 x0 (op x1 (op x2 x0))) x1) = x0))
  have e117 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 (op x2 x0) x2) := fun x0 x1 x2 => (((e94 x2 (d1 x0 x1)).symm : (d1 (d1 x0 x1) x2) = (d2 (d2 x2 (d1 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e97 x2 x0 x1)) : (d2 (d2 x2 (d1 x0 x1)) x2) = (d2 (op x2 x0) x2)))
  have e124 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 x1 (d1 x0 (d2 x1 x2))) := fun x0 x1 x2 => ((((e97 x0 x0 (d2 x1 x2)).symm : (op x0 x0) = (d2 x0 (d1 x0 (d2 x1 x2)))).trans ((congrArg (fun (h : M) => (d2 h (d1 x0 (d2 x1 x2)))) (e104 x0 x1 x2).symm) : (d2 x0 (d1 x0 (d2 x1 x2))) = (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))))).trans ((e94 (d1 x0 (d2 x1 x2)) x1) : (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))) = (d1 x1 (d1 x0 (d2 x1 x2)))))
  have e226 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x0 := fun x0 x1 => ((((e117 x1 (d1 x0 (d2 x1 x0)) x0).symm : (d2 (op x0 x1) x0) = (d1 (d1 x1 (d1 x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e124 x0 x1 x0).symm) : (d1 (d1 x1 (d1 x0 (d2 x1 x0))) x0) = (d1 (op x0 x0) x0))).trans ((e7 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e250 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => ((((e94 x1 x0).symm : (d1 x0 x1) = (d2 (d2 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e78 x1 x0 x0).symm) : (d2 (d2 x1 x0) x1) = (d2 (op x1 (op x0 x0)) x1))).trans ((e226 x1 (op x0 x0)) : (d2 (op x1 (op x0 x0)) x1) = x1))
  have e264 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e250 x1 x0).symm) : (op x0 x0) = (op (d1 x1 x0) x0)).trans ((e6 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e264 ua ua).symm.trans (e264 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x0 (op x2 (op x1 x3)))) (op x1 (op x1 x0))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
