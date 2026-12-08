import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op (op x0 x2) (op x0 (op x2 x2))) (op x3 x2)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op (op x0 x2) (op x0 (op x2 x2))) (op x3 x2))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) (op x3 x2))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) (op x3 x2))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x1) (op x0 (op x1 x1))) := ⟨fun x0 x1 => (op (op x0 x1) (op x0 (op x1 x1))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 (op x1 x1))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 x1) (op x0 (op x1 x1))) = (d1 x0 x1))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (d1 x1 x2) (op x3 x2))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h (op x3 x2)))) (e9 x1 x2).symm) : (op (op x0 x0) (op (d1 x1 x2) (op x3 x2))) = (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) (op x3 x2)))).trans ((e4 x0 x1 x2 x3) : (op (op x0 x0) (op (op (op x1 x2) (op x1 (op x2 x2))) (op x3 x2))) = x1))
  have e17 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op (op x0 x0) x4) x2) (op x3 x2)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (d1 h x2) (op x3 x2)), (e16 x0 h x2 x3)⟩) (op (d1 (op (op x0 x0) x4) x2) (op x3 x2)) x4 (e16 x0 (op (op x0 x0) x4) x2 x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (d1 x0 x0) (op x0 x0)) := ⟨fun x0 => (op (d1 x0 x0) (op x0 x0)), fun x0 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e18 x1)) : (op (op x0 x0) (d2 x1)) = (op (op x0 x0) (op (d1 x1 x1) (op x1 x1)))).trans ((e16 x0 x1 x1 x1) : (op (op x0 x0) (op (d1 x1 x1) (op x1 x1))) = x1))
  have e21 : ∀ (x0 x1 : M), (d2 (op (op x0 x0) x1)) = x1 := fun x0 x1 => (((e18 (op (op x0 x0) x1)) : (d2 (op (op x0 x0) x1)) = (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1)) (op (op (op x0 x0) x1) (op (op x0 x0) x1)))).trans ((e17 x0 (op (op x0 x0) x1) (op (op x0 x0) x1) x1) : (op (d1 (op (op x0 x0) x1) (op (op x0 x0) x1)) (op (op (op x0 x0) x1) (op (op x0 x0) x1))) = x1))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op (op x0 x0) x1) x2) (op x3 x2)) = x1 := fun x0 x1 x2 x3 => ((e17 x0 x2 x3 x1) : (op (d1 (op (op x0 x0) x1) x2) (op x3 x2)) = x1)
  obtain ⟨d3, e33⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e35 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e33 x0)) : (d2 (d3 x0)) = (d2 (op (op x0 x0) x0))).trans ((e21 x0 x0) : (d2 (op (op x0 x0) x0)) = x0))
  have e41 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e35 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d2 (d3 x1)))).trans ((e20 x0 (d3 x1)) : (op (op x0 x0) (d2 (d3 x1))) = (d3 x1)))
  have e55 : ∀ (x0 x1 x2 : M), (op (d1 (d3 x0) x1) (op x2 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 h x1) (op x2 x1))) (e41 x0 x0).symm) : (op (d1 (d3 x0) x1) (op x2 x1)) = (op (d1 (op (op x0 x0) x0) x1) (op x2 x1))).trans ((e22 x0 x0 x1 x2) : (op (d1 (op (op x0 x0) x0) x1) (op x2 x1)) = x0))
  have e63 : ∀ (x0 x1 : M), (op (d1 (d3 x0) x1) (d3 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 (d3 x0) x1) h)) (e41 x0 x1).symm) : (op (d1 (d3 x0) x1) (d3 x1)) = (op (d1 (d3 x0) x1) (op (op x0 x0) x1))).trans ((e55 x0 x1 (op x0 x0)) : (op (d1 (d3 x0) x1) (op (op x0 x0) x1)) = x0))
  have e86 : ∀ (x0 x1 x2 : M), (op (d1 (d3 x0) (d3 x1)) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 (d3 x0) (d3 x1)) h)) (e63 x2 x1).symm) : (op (d1 (d3 x0) (d3 x1)) x2) = (op (d1 (d3 x0) (d3 x1)) (op (d1 (d3 x2) x1) (d3 x1)))).trans ((e55 x0 (d3 x1) (d1 (d3 x2) x1)) : (op (d1 (d3 x0) (d3 x1)) (op (d1 (d3 x2) x1) (d3 x1))) = x0))
  obtain ⟨d5, e119⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (d1 (d3 x0) (d3 x0)) := ⟨fun x0 => (d1 (d3 x0) (d3 x0)), fun x0 => rfl⟩
  have e121 : ∀ (x0 x1 : M), (op (d5 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e119 x0)) : (op (d5 x0) x1) = (op (d1 (d3 x0) (d3 x0)) x1)).trans ((e86 x0 x0 x1) : (op (d1 (d3 x0) (d3 x0)) x1) = x0))
  have e128 : ∀ (x0 x1 : M), (op x0 x1) = (d3 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e86 x0 x0 (d1 (d3 x0) (d3 x0))).symm) : (op x0 x1) = (op (op (d1 (d3 x0) (d3 x0)) (d1 (d3 x0) (d3 x0))) x1)).trans ((e41 (d1 (d3 x0) (d3 x0)) x1) : (op (op (d1 (d3 x0) (d3 x0)) (d1 (d3 x0) (d3 x0))) x1) = (d3 x1)))
  have e164 : ∀ (x0 x1 : M), (d3 x0) = x1 := fun x0 x1 => (((e128 (d5 x1) x0).symm : (d3 x0) = (op (d5 x1) x0)).trans ((e121 x1 x0) : (op (d5 x1) x0) = x1))
  intro ua ub
  exact (e164 ua ua).symm.trans (e164 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op (op x0 x2) (op x0 (op x2 x2))) (op x3 x2)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
