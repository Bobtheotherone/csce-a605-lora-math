import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 x2)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 x2)) (op x1 x0)) x1) := e0
  have e14 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) = x1)
  obtain ⟨d1, e28⟩ : ∃ d1 : M → M, ∀ (x0 : M), (d1 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e29 : ∀ (x0 : M), (op (op x0 x0) x0) = (d1 x0) := fun x0 => ((e28 x0).symm : (op (op x0 x0) x0) = (d1 x0))
  have e46 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x3 x0) x2)) (op x0 (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op h x2)) (op x0 h)), (e14 x0 h x2)⟩) (op (op x0 (op (op x3 x0) x2)) (op x0 (op x3 x0))) x3 (e14 x0 (op x3 x0) x2)
  obtain ⟨d2, e47⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x0)) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) (op x1 x0)), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e47 x1 x0).symm : (op (op x0 (op x1 x1)) (op x0 x1)) = (d2 x1 x0))
  have e49 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e47 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (op x0 x0)) (op x1 x0)) x1)).trans ((e14 x1 x0 x0) : (op (op (op x1 (op x0 x0)) (op x1 x0)) x1) = x0))
  have e50 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e47 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op (op x0 x1) (op x0 x1))) (op x1 (op x0 x1)))).trans ((e46 x1 (op x0 x1) x0) : (op (op x1 (op (op x0 x1) (op x0 x1))) (op x1 (op x0 x1))) = x0))
  have e51 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x2)) (op x0 (op x1 x0))) = x1 := fun x0 x1 x2 => ((e46 x0 x2 x1) : (op (op x0 (op (op x1 x0) x2)) (op x0 (op x1 x0))) = x1)
  have e74 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 x2 => (((e50 (op (op x0 (op x1 x2)) (op x0 x1)) x0).symm : (op (op x0 (op x1 x2)) (op x0 x1)) = (d2 (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e14 x0 x1 x2)) : (d2 (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0) = (d2 x1 x0)))
  have e91 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (op x1 x0)) = (op x1 (op x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e48 x1 x0).symm) : (d2 (d2 x0 x1) (op x1 x0)) = (d2 (op (op x1 (op x0 x0)) (op x1 x0)) (op x1 x0))).trans ((e50 (op x1 (op x0 x0)) (op x1 x0)) : (d2 (op (op x1 (op x0 x0)) (op x1 x0)) (op x1 x0)) = (op x1 (op x0 x0))))
  have e103 : ∀ (x0 : M), (op (op x0 (d1 x0)) (op x0 (op x0 x0))) = x0 := fun x0 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (op x0 x0)))) (e29 x0).symm) : (op (op x0 (d1 x0)) (op x0 (op x0 x0))) = (op (op x0 (op (op x0 x0) x0)) (op x0 (op x0 x0)))).trans ((e51 x0 x0 x0) : (op (op x0 (op (op x0 x0) x0)) (op x0 (op x0 x0))) = x0))
  have e193 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 (d2 x1 x0) (op x0 x1)) := fun x0 x1 x2 => (((e50 (op x0 (op x1 x2)) (op x0 x1)).symm : (op x0 (op x1 x2)) = (d2 (op (op x0 (op x1 x2)) (op x0 x1)) (op x0 x1))).trans ((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e74 x0 x1 x2)) : (d2 (op (op x0 (op x1 x2)) (op x0 x1)) (op x0 x1)) = (d2 (d2 x1 x0) (op x0 x1))))
  have e223 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (op x0 (op x1 x2)) := fun x0 x1 x2 => (((e91 x1 x0).symm : (op x0 (op x1 x1)) = (d2 (d2 x1 x0) (op x0 x1))).trans ((e193 x0 x1 x2).symm : (d2 (d2 x1 x0) (op x0 x1)) = (op x0 (op x1 x2))))
  have e244 : ∀ (x0 : M), (op (op x0 (d1 x0)) (op x0 x0)) = x0 := fun x0 => (((e223 (op x0 (d1 x0)) x0 (op x0 x0)) : (op (op x0 (d1 x0)) (op x0 x0)) = (op (op x0 (d1 x0)) (op x0 (op x0 x0)))).trans ((e103 x0) : (op (op x0 (d1 x0)) (op x0 (op x0 x0))) = x0))
  have e271 : ∀ (x0 : M), (d2 x0 (op x0 x0)) = (op x0 (d1 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 h (op x0 x0))) (e244 x0).symm) : (d2 x0 (op x0 x0)) = (d2 (op (op x0 (d1 x0)) (op x0 x0)) (op x0 x0))).trans ((e50 (op x0 (d1 x0)) (op x0 x0)) : (d2 (op (op x0 (d1 x0)) (op x0 x0)) (op x0 x0)) = (op x0 (d1 x0))))
  have e287 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = x0 := fun x0 => (((((e91 x0 (op x0 x0)).symm : (op (op x0 x0) (op x0 x0)) = (d2 (d2 x0 (op x0 x0)) (op (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h (op (op x0 x0) x0))) (e271 x0)) : (d2 (d2 x0 (op x0 x0)) (op (op x0 x0) x0)) = (d2 (op x0 (d1 x0)) (op (op x0 x0) x0)))).trans ((congrArg (fun (h : M) => (d2 (op x0 (d1 x0)) h)) (e29 x0)) : (d2 (op x0 (d1 x0)) (op (op x0 x0) x0)) = (d2 (op x0 (d1 x0)) (d1 x0)))).trans ((e50 x0 (d1 x0)) : (d2 (op x0 (d1 x0)) (d1 x0)) = x0))
  have e304 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 x1)) = x0 := fun x0 x1 => (((e223 (op x0 x0) x0 x1).symm : (op (op x0 x0) (op x0 x1)) = (op (op x0 x0) (op x0 x0))).trans ((e287 x0) : (op (op x0 x0) (op x0 x0)) = x0))
  have e377 : ∀ (x0 x1 : M), (d2 x0 (op x0 x1)) = (op x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x0 x1))) (e304 x0 x1).symm) : (d2 x0 (op x0 x1)) = (d2 (op (op x0 x0) (op x0 x1)) (op x0 x1))).trans ((e50 (op x0 x0) (op x0 x1)) : (d2 (op (op x0 x0) (op x0 x1)) (op x0 x1)) = (op x0 x0)))
  have e385 : ∀ (x0 x1 : M), (d2 x0 (op x0 x1)) = (op x0 x1) := fun x0 x1 => (((e74 (op x0 x1) x0 x1).symm : (d2 x0 (op x0 x1)) = (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x0))).trans ((e304 (op x0 x1) x0) : (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x0)) = (op x0 x1)))
  have e434 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => (((e377 x0 x1).symm : (op x0 x0) = (d2 x0 (op x0 x1))).trans ((e385 x0 x1) : (d2 x0 (op x0 x1)) = (op x0 x1)))
  have e456 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => (((((e74 x0 x0 x0).symm : (d2 x0 x0) = (op (op x0 (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) h)) (e434 x0 x0)) : (op (op x0 (op x0 x0)) (op x0 x0)) = (op (op x0 (op x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e434 x0 (op x0 x0)).symm) : (op (op x0 (op x0 x0)) (op x0 x0)) = (op (op x0 x0) (op x0 x0)))).trans ((e304 x0 x0) : (op (op x0 x0) (op x0 x0)) = x0))
  have e457 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => ((((e74 x1 x0 x0).symm : (d2 x0 x1) = (op (op x1 (op x0 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (op h (op x1 x0))) (e434 x1 (op x0 x0)).symm) : (op (op x1 (op x0 x0)) (op x1 x0)) = (op (op x1 x1) (op x1 x0)))).trans ((e304 x1 x0) : (op (op x1 x1) (op x1 x0)) = x1))
  have e475 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op h x0)) (e456 x0).symm) : (op x0 x0) = (op (d2 x0 x0) x0)).trans ((e49 x0 x0) : (op (d2 x0 x0) x0) = x0))
  have e477 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((((e475 (op x0 x1)).symm : (op x0 x1) = (op (op x0 x1) (op x0 x1))).trans ((congrArg (fun (h : M) => (op (op x0 h) (op x0 x1))) (e475 x1).symm) : (op (op x0 x1) (op x0 x1)) = (op (op x0 (op x1 x1)) (op x0 x1)))).trans ((e74 x0 x1 x1) : (op (op x0 (op x1 x1)) (op x0 x1)) = (d2 x1 x0))).trans ((e457 x1 x0) : (d2 x1 x0) = x0))
  have e481 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e477 x0 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e457 x1 x0).symm) : (op x0 x0) = (op (d2 x1 x0) x0))).trans ((e49 x1 x0) : (op (d2 x1 x0) x0) = x1))
  intro ua ub
  exact (e481 ua ua).symm.trans (e481 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 x2)) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
