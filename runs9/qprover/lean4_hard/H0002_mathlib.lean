import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op (op x1 x3) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op (op x1 x3) x1) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x0 x1)) (op (op (op x0 x2) x0) x3)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x0 x1)) (op (op (op x0 x2) x0) x3)) x0) = x3)
  obtain ⟨d1, e10⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x1) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x1) x0), fun x0 x1 x2 => rfl⟩
  have e11 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e10 x2 x0 x1).symm : (op (op (op x0 x1) x0) x2) = (d1 x2 x0 x1))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x0 x1)) (d1 x2 x0 x3)) x0) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (e11 x0 x3 x2).symm) : (op (op (op x0 (op x0 x1)) (d1 x2 x0 x3)) x0) = (op (op (op x0 (op x0 x1)) (op (op (op x0 x3) x0) x2)) x0)).trans ((e4 x0 x1 x3 x2) : (op (op (op x0 (op x0 x1)) (op (op (op x0 x3) x0) x2)) x0) = x2))
  have e23 : ∀ (x0 x1 x3 x4 : M), (op (op x0 (op x0 x1)) (d1 (op x4 x0) x0 x3)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (d1 h x0 x3)), (e22 x0 x1 h x3)⟩) (op (op x0 (op x0 x1)) (d1 (op x4 x0) x0 x3)) x4 (e22 x0 x1 (op x4 x0) x3)
  obtain ⟨d2, e24⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x1 x0)) (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (d1 x1 x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e24 x1 x0).symm : (op (op x0 (op x0 x1)) (d1 x1 x0 x1)) = (d2 x1 x0))
  have e26 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e24 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 (op x1 x0)) (d1 x0 x1 x0)) x1)).trans ((e22 x1 x0 x0 x0) : (op (op (op x1 (op x1 x0)) (d1 x0 x1 x0)) x1) = x0))
  have e27 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e24 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e23 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op x1 (op x0 x1))) (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e29 : ∀ (x0 x1 x3 x4 : M), (d1 (op (op (op x0 (op x0 x1)) x4) x0) x0 x3) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) h) x0)) (fun (h : M) => ⟨(d1 h x0 x3), (e22 x0 x1 h x3)⟩) (d1 (op (op (op x0 (op x0 x1)) x4) x0) x0 x3) x4 (e22 x0 x1 (op (op (op x0 (op x0 x1)) x4) x0) x3)
  have e30 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0 x3) = x2 := fun x0 x1 x2 x3 => ((e29 x0 x1 x3 x2) : (d1 (op (op (op x0 (op x0 x1)) x2) x0) x0 x3) = x2)
  have e42 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (d2 (d1 x2 x0 x1) x2) := fun x0 x1 x2 => (((e27 (op (op x0 x1) x0) x2).symm : (op (op x0 x1) x0) = (d2 (op (op (op x0 x1) x0) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e11 x0 x1 x2)) : (d2 (op (op (op x0 x1) x0) x2) x2) = (d2 (d1 x2 x0 x1) x2)))
  have e71 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 (op x0 x1)) x0 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e11 x0 (op x0 x1) x0).symm) : (d1 (d1 x0 x0 (op x0 x1)) x0 x2) = (d1 (op (op (op x0 (op x0 x1)) x0) x0) x0 x2)).trans ((e30 x0 x1 x0 x2) : (d1 (op (op (op x0 (op x0 x1)) x0) x0) x0 x2) = x0))
  have e74 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e22 x1 x0 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op (op x1 (op x1 x0)) (d1 x0 x1 x3)) x1) x1 x2)).trans ((e30 x1 x0 (d1 x0 x1 x3) x2) : (d1 (op (op (op x1 (op x1 x0)) (d1 x0 x1 x3)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e78 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((((e30 x1 x0 (d1 x0 x1 x0) x2).symm : (d1 x0 x1 x0) = (d1 (op (op (op x1 (op x1 x0)) (d1 x0 x1 x0)) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (op h x1) x1 x2)) (e25 x1 x0)) : (d1 (op (op (op x1 (op x1 x0)) (d1 x0 x1 x0)) x1) x1 x2) = (d1 (op (d2 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e26 x0 x1)) : (d1 (op (d2 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e94 : ∀ (x0 x1 : M), (d1 (d1 x0 x0 x0) x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x0 x1)) (e78 x0 x0 (op x0 x0))) : (d1 (d1 x0 x0 x0) x0 x1) = (d1 (d1 x0 x0 (op x0 x0)) x0 x1)).trans ((e71 x0 x0 x1) : (d1 (d1 x0 x0 (op x0 x0)) x0 x1) = x0))
  have e96 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x0 x1) x0 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0 x2)) (e74 x0 x0 x0 x1).symm) : (d1 (d1 x0 x0 x1) x0 x2) = (d1 (d1 x0 x0 x0) x0 x2)).trans ((e94 x0 x2) : (d1 (d1 x0 x0 x0) x0 x2) = x0))
  have e98 : ∀ (x0 x1 : M), (d1 x0 x0 x0) = (d1 x0 x0 x1) := fun x0 x1 => (((((e78 x0 x0 (op x0 x0)) : (d1 x0 x0 x0) = (d1 x0 x0 (op x0 x0))).trans ((e11 x0 (op x0 x0) x0).symm : (d1 x0 x0 (op x0 x0)) = (op (op (op x0 (op x0 x0)) x0) x0))).trans ((congrArg (fun (h : M) => (op (op (op x0 (op x0 x0)) h) x0)) (e96 x0 x1 x0).symm) : (op (op (op x0 (op x0 x0)) x0) x0) = (op (op (op x0 (op x0 x0)) (d1 (d1 x0 x0 x1) x0 x0)) x0))).trans ((e22 x0 x0 (d1 x0 x0 x1) x0) : (op (op (op x0 (op x0 x0)) (d1 (d1 x0 x0 x1) x0 x0)) x0) = (d1 x0 x0 x1)))
  have e130 : ∀ (x0 x1 : M), (op (op x0 x0) x0) = (op (op x0 x1) x0) := fun x0 x1 => ((((e42 x0 x0 x0) : (op (op x0 x0) x0) = (d2 (d1 x0 x0 x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e98 x0 x1)) : (d2 (d1 x0 x0 x0) x0) = (d2 (d1 x0 x0 x1) x0))).trans ((e42 x0 x1 x0).symm : (d2 (d1 x0 x0 x1) x0) = (op (op x0 x1) x0)))
  have e143 : ∀ (x0 x1 : M), (op x0 x0) = (op x0 x1) := fun x0 x1 => ((((e27 (op x0 x0) x0).symm : (op x0 x0) = (d2 (op (op x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e130 x0 x1)) : (d2 (op (op x0 x0) x0) x0) = (d2 (op (op x0 x1) x0) x0))).trans ((e27 (op x0 x1) x0) : (d2 (op (op x0 x1) x0) x0) = (op x0 x1)))
  have e161 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x0 x0)) x0) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (op (op (op x0 x0) h) x0)) (e143 x0 (op x0 x0))) : (op (op (op x0 x0) (op x0 x0)) x0) = (op (op (op x0 x0) (op x0 (op x0 x0))) x0)).trans ((congrArg (fun (h : M) => (op (op h (op x0 (op x0 x0))) x0)) (e143 x0 (op x0 x0))) : (op (op (op x0 x0) (op x0 (op x0 x0))) x0) = (op (op (op x0 (op x0 x0)) (op x0 (op x0 x0))) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e143 (op x0 (op x0 x0)) (d1 x1 x0 x0))) : (op (op (op x0 (op x0 x0)) (op x0 (op x0 x0))) x0) = (op (op (op x0 (op x0 x0)) (d1 x1 x0 x0)) x0))).trans ((e22 x0 x0 x1 x0) : (op (op (op x0 (op x0 x0)) (d1 x1 x0 x0)) x0) = x1))
  intro ua ub
  exact (e161 ua ua).symm.trans (e161 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op (op x1 x3) x1) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
