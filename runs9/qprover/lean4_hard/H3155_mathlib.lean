import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op (op x0 (op x3 x0)) x1) x0) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op (op x0 (op x3 x0)) x1) x0) x1)) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x0)) (op (op (op (op x2 (op x3 x2)) x0) x2) x0)) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 (op x1 x0)) (op (op (op (op x2 (op x3 x2)) x0) x2) x0)) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x0 (op x1 x0)) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x0 (op x1 x0)) x2) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x0)) x2) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op (op x0 (op x1 x0)) x2) x0) = (d1 x0 x1 x2))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x0)) (op (d1 x2 x3 x0) x0)) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) (op h x0))) (e9 x2 x3 x0).symm) : (op (op x0 (op x1 x0)) (op (d1 x2 x3 x0) x0)) = (op (op x0 (op x1 x0)) (op (op (op (op x2 (op x3 x2)) x0) x2) x0))).trans ((e4 x0 x1 x2 x3) : (op (op x0 (op x1 x0)) (op (op (op (op x2 (op x3 x2)) x0) x2) x0)) = x2))
  have e17 : ∀ (x0 x1 x3 x4 : M), (op (d1 (op (op x0 (op x1 x0)) x4) x3 x0) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op x0 (op x1 x0)) h)) (fun (h : M) => ⟨(op (d1 h x3 x0) x0), (e16 x0 x1 h x3)⟩) (op (d1 (op (op x0 (op x1 x0)) x4) x3 x0) x0) x4 (e16 x0 x1 (op (op x0 (op x1 x0)) x4) x3)
  obtain ⟨d2, e18⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => ((e18 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d2 x0 x1))
  have e20 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (d2 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) h)) (e18 x2 x0)) : (op (op x0 (op x1 x0)) (d2 x2 x0)) = (op (op x0 (op x1 x0)) (op (d1 x2 x2 x0) x0))).trans ((e16 x0 x1 x2 x2) : (op (op x0 (op x1 x0)) (op (d1 x2 x2 x0) x0)) = x2))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op (op x0 (op x1 x0)) x2) x3 x0) x0) = x2 := fun x0 x1 x2 x3 => ((e17 x0 x1 x3 x2) : (op (d1 (op (op x0 (op x1 x0)) x2) x3 x0) x0) = x2)
  obtain ⟨d4, e68⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x1 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 x2 : M), (op (d1 (d4 x0 x1) x2 x1) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 h x2 x1) x1)) (e68 x0 x1)) : (op (d1 (d4 x0 x1) x2 x1) x1) = (op (d1 (op (op x1 (op x0 x1)) x0) x2 x1) x1)).trans ((e22 x1 x0 x0 x2) : (op (d1 (op (op x1 (op x0 x1)) x0) x2 x1) x1) = x0))
  have e79 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d2 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (d2 x2 x0))) (e22 x0 x0 x1 x0).symm) : (op (op x0 x1) (d2 x2 x0)) = (op (op x0 (op (d1 (op (op x0 (op x0 x0)) x1) x0 x0) x0)) (d2 x2 x0))).trans ((e20 x0 (d1 (op (op x0 (op x0 x0)) x1) x0 x0) x2) : (op (op x0 (op (d1 (op (op x0 (op x0 x0)) x1) x0 x0) x0)) (d2 x2 x0)) = x2))
  obtain ⟨d5, e87⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (d4 x0 x1) x0 x1) := ⟨fun x0 x1 => (d1 (d4 x0 x1) x0 x1), fun x0 x1 => rfl⟩
  have e89 : ∀ (x0 x1 : M), (op (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e87 x0 x1)) : (op (d5 x0 x1) x1) = (op (d1 (d4 x0 x1) x0 x1) x1)).trans ((e70 x0 x1 x0) : (op (d1 (d4 x0 x1) x0 x1) x1) = x0))
  obtain ⟨d6, e109⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e110 : ∀ (x0 x1 : M), (d2 x0 x1) = (d6 x0 x1) := fun x0 x1 => (((e19 x0 x1).symm : (d2 x0 x1) = (op (d1 x0 x0 x1) x1)).trans ((e109 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d6 x0 x1)))
  have e129 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d6 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e110 x2 x0).symm) : (op (op x0 x1) (d6 x2 x0)) = (op (op x0 x1) (d2 x2 x0))).trans ((e79 x0 x1 x2) : (op (op x0 x1) (d2 x2 x0)) = x2))
  have e143 : ∀ (x0 x1 x2 : M), (op x0 (d6 x1 (d5 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d6 x1 (d5 x0 x2)))) (e89 x0 x2).symm) : (op x0 (d6 x1 (d5 x0 x2))) = (op (op (d5 x0 x2) x2) (d6 x1 (d5 x0 x2)))).trans ((e129 (d5 x0 x2) x2 x1) : (op (op (d5 x0 x2) x2) (d6 x1 (d5 x0 x2))) = x1))
  have e173 : ∀ (x0 x1 x2 : M), (op x0 (d6 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d6 x1 x2))) (e143 x2 x0 x0).symm) : (op x0 (d6 x1 x2)) = (op (op x2 (d6 x0 (d5 x2 x0))) (d6 x1 x2))).trans ((e129 x2 (d6 x0 (d5 x2 x0)) x1) : (op (op x2 (d6 x0 (d5 x2 x0))) (d6 x1 x2)) = x1))
  have e180 : ∀ (x0 x1 x2 : M), (op (op (d6 x0 x1) x0) x0) = x2 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (d6 x0 x1) x0) h)) (e173 (d1 x2 x0 (d6 x0 x1)) x0 x1).symm) : (op (op (d6 x0 x1) x0) x0) = (op (op (d6 x0 x1) x0) (op (d1 x2 x0 (d6 x0 x1)) (d6 x0 x1)))).trans ((congrArg (fun (h : M) => (op (op (d6 x0 x1) h) (op (d1 x2 x0 (d6 x0 x1)) (d6 x0 x1)))) (e173 x0 x0 x1).symm) : (op (op (d6 x0 x1) x0) (op (d1 x2 x0 (d6 x0 x1)) (d6 x0 x1))) = (op (op (d6 x0 x1) (op x0 (d6 x0 x1))) (op (d1 x2 x0 (d6 x0 x1)) (d6 x0 x1))))).trans ((e16 (d6 x0 x1) x0 x2 x0) : (op (op (d6 x0 x1) (op x0 (d6 x0 x1))) (op (d1 x2 x0 (d6 x0 x1)) (d6 x0 x1))) = x2))
  intro ua ub
  exact (e180 ua ua ua).symm.trans (e180 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op x2 x1)) (op (op (op (op x0 (op x3 x0)) x1) x0) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
