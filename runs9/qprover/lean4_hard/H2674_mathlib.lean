import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) x1) x1) x0) (op x1 (op x1 (op x2 x3))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) x1) x1) x0) (op x1 (op x1 (op x2 x3)))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x0) x0) x0) x1) (op x0 (op x0 (op x2 x3)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op (op x0 x0) x0) x0) x1) (op x0 (op x0 (op x2 x3)))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op x0 x0) x0) x0) (op x4 (op x0 (op x0 (op x2 x3))))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h (op x0 (op x0 (op x2 x3))))) (fun (h : M) => ⟨(op (op (op (op x0 x0) x0) x0) h), (e2 x0 h x2 x3)⟩) (op (op (op (op x0 x0) x0) x0) (op x4 (op x0 (op x0 (op x2 x3))))) x4 (e2 x0 (op x4 (op x0 (op x0 (op x2 x3)))) x2 x3)
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x0) x0) x0) (op x1 (op x0 (op x0 (op x2 x3))))) = x1 := fun x0 x1 x2 x3 => ((e3 x0 x2 x3 x1) : (op (op (op (op x0 x0) x0) x0) (op x1 (op x0 (op x0 (op x2 x3))))) = x1)
  have e5 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x0) x0) x0) x1) (op x0 (op x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 x0) x0) x0) x1) (op x0 (op x0 h)))) (e2 x0 x2 x0 x0).symm) : (op (op (op (op (op x0 x0) x0) x0) x1) (op x0 (op x0 x2))) = (op (op (op (op (op x0 x0) x0) x0) x1) (op x0 (op x0 (op (op (op (op (op x0 x0) x0) x0) x2) (op x0 (op x0 (op x0 x0)))))))).trans ((e2 x0 x1 (op (op (op (op x0 x0) x0) x0) x2) (op x0 (op x0 (op x0 x0)))) : (op (op (op (op (op x0 x0) x0) x0) x1) (op x0 (op x0 (op (op (op (op (op x0 x0) x0) x0) x2) (op x0 (op x0 (op x0 x0))))))) = x1))
  have e12 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 x0) x0) x0) (op x3 (op x0 (op x0 x2)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h (op x0 (op x0 x2)))) (fun (h : M) => ⟨(op (op (op (op x0 x0) x0) x0) h), (e5 x0 h x2)⟩) (op (op (op (op x0 x0) x0) x0) (op x3 (op x0 (op x0 x2)))) x3 (e5 x0 (op x3 (op x0 (op x0 x2))) x2)
  obtain ⟨d1, e13⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x1) x1) x1) x0) := ⟨fun x0 x1 => (op (op (op (op x1 x1) x1) x1) x0), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op (op (op (op x0 x0) x0) x0) x1) = (d1 x1 x0) := fun x0 x1 => ((e13 x1 x0).symm : (op (op (op (op x0 x0) x0) x0) x1) = (d1 x1 x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) (op x1 (op x1 x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 x2)))) (e13 x0 x1)) : (op (d1 x0 x1) (op x1 (op x1 x2))) = (op (op (op (op (op x1 x1) x1) x1) x0) (op x1 (op x1 x2)))).trans ((e5 x1 x0 x2) : (op (op (op (op (op x1 x1) x1) x1) x0) (op x1 (op x1 x2))) = x0))
  have e16 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op x1 x2))) x1) = x0 := fun x0 x1 x2 => (((e13 (op x0 (op x1 (op x1 x2))) x1) : (d1 (op x0 (op x1 (op x1 x2))) x1) = (op (op (op (op x1 x1) x1) x1) (op x0 (op x1 (op x1 x2))))).trans ((e12 x1 x2 x0) : (op (op (op (op x1 x1) x1) x1) (op x0 (op x1 (op x1 x2)))) = x0))
  have e24 : ∀ (x0 x1 x2 : M), (op (d1 x0 (d1 x1 x2)) (op (d1 x1 x2) x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 x0 (d1 x1 x2)) (op (d1 x1 x2) h))) (e15 x1 x2 x0).symm) : (op (d1 x0 (d1 x1 x2)) (op (d1 x1 x2) x1)) = (op (d1 x0 (d1 x1 x2)) (op (d1 x1 x2) (op (d1 x1 x2) (op x2 (op x2 x0)))))).trans ((e15 x0 (d1 x1 x2) (op x2 (op x2 x0))) : (op (d1 x0 (d1 x1 x2)) (op (d1 x1 x2) (op (d1 x1 x2) (op x2 (op x2 x0))))) = x0))
  have e25 : ∀ (x1 x2 x3 : M), (op (d1 x3 x1) (op x1 (op x1 x2))) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h (op x1 (op x1 x2))), (e16 h x1 x2)⟩) (op (d1 x3 x1) (op x1 (op x1 x2))) x3 (e16 (d1 x3 x1) x1 x2)
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op x1 (op x1 x0))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x0))), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x0))) = (d2 x0 x1) := fun x0 x1 => ((e26 x0 x1).symm : (op x0 (op x1 (op x1 x0))) = (d2 x0 x1))
  have e28 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e26 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op x0 (op x1 (op x1 x0))) x1)).trans ((e16 x0 x1 x0) : (d1 (op x0 (op x1 (op x1 x0))) x1) = x0))
  have e29 : ∀ (x0 x1 : M), (d2 (d1 x0 x1) x1) = x0 := fun x0 x1 => (((e26 (d1 x0 x1) x1) : (d2 (d1 x0 x1) x1) = (op (d1 x0 x1) (op x1 (op x1 (d1 x0 x1))))).trans ((e25 x1 (d1 x0 x1) x0) : (op (d1 x0 x1) (op x1 (op x1 (d1 x0 x1)))) = x0))
  have e30 : ∀ (x0 : M), (op (op (op x0 x0) x0) x0) = (d1 x0 x0) := fun x0 => (((e16 (op (op (op x0 x0) x0) x0) x0 (op x0 (op x0 x0))).symm : (op (op (op x0 x0) x0) x0) = (d1 (op (op (op (op x0 x0) x0) x0) (op x0 (op x0 (op x0 (op x0 x0))))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e4 x0 x0 x0 x0)) : (d1 (op (op (op (op x0 x0) x0) x0) (op x0 (op x0 (op x0 (op x0 x0))))) x0) = (d1 x0 x0)))
  have e37 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x1 x2))) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 x2)))) (e28 x0 x1).symm) : (op x0 (op x1 (op x1 x2))) = (op (d1 (d2 x0 x1) x1) (op x1 (op x1 x2)))).trans ((e15 (d2 x0 x1) x1 x2) : (op (d1 (d2 x0 x1) x1) (op x1 (op x1 x2))) = (d2 x0 x1)))
  have e51 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d2 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 x1) h)) (e27 x1 x1).symm) : (op (d1 x0 x1) (d2 x1 x1)) = (op (d1 x0 x1) (op x1 (op x1 (op x1 x1))))).trans ((e15 x0 x1 (op x1 x1)) : (op (d1 x0 x1) (op x1 (op x1 (op x1 x1)))) = x0))
  have e65 : ∀ (x0 x1 : M), (op x0 (d2 x1 x1)) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d2 x1 x1))) (e28 x0 x1).symm) : (op x0 (d2 x1 x1)) = (op (d1 (d2 x0 x1) x1) (d2 x1 x1))).trans ((e51 (d2 x0 x1) x1) : (op (d1 (d2 x0 x1) x1) (d2 x1 x1)) = (d2 x0 x1)))
  have e86 : ∀ (x0 x1 : M), (op (d1 x0 x0) x1) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e30 x0).symm) : (op (d1 x0 x0) x1) = (op (op (op (op x0 x0) x0) x0) x1)).trans ((e14 x0 x1) : (op (op (op (op x0 x0) x0) x0) x1) = (d1 x1 x0)))
  have e119 : ∀ (x0 x1 : M), (op (d1 x0 (d1 x1 x1)) (d1 x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 x0 (d1 x1 x1)) h)) (e86 x1 x1).symm) : (op (d1 x0 (d1 x1 x1)) (d1 x1 x1)) = (op (d1 x0 (d1 x1 x1)) (op (d1 x1 x1) x1))).trans ((e24 x0 x1 x1) : (op (d1 x0 (d1 x1 x1)) (op (d1 x1 x1) x1)) = x0))
  have e136 : ∀ (x0 : M), (d1 (d1 x0 x0) (d1 x0 x0)) = (d1 x0 x0) := fun x0 => (((e86 (d1 x0 x0) (d1 x0 x0)).symm : (d1 (d1 x0 x0) (d1 x0 x0)) = (op (d1 (d1 x0 x0) (d1 x0 x0)) (d1 x0 x0))).trans ((e119 (d1 x0 x0) x0) : (op (d1 (d1 x0 x0) (d1 x0 x0)) (d1 x0 x0)) = (d1 x0 x0)))
  have e161 : ∀ (x0 : M), (d1 (d1 x0 x0) x0) = (d1 x0 x0) := fun x0 => (((((e86 x0 (d1 x0 x0)).symm : (d1 (d1 x0 x0) x0) = (op (d1 x0 x0) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (op (d1 x0 x0) h)) (e86 x0 x0).symm) : (op (d1 x0 x0) (d1 x0 x0)) = (op (d1 x0 x0) (op (d1 x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op h (op (d1 x0 x0) x0))) (e136 x0).symm) : (op (d1 x0 x0) (op (d1 x0 x0) x0)) = (op (d1 (d1 x0 x0) (d1 x0 x0)) (op (d1 x0 x0) x0)))).trans ((e24 (d1 x0 x0) x0 x0) : (op (d1 (d1 x0 x0) (d1 x0 x0)) (op (d1 x0 x0) x0)) = (d1 x0 x0)))
  have e177 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => ((((e29 (d1 x0 x0) x0).symm : (d1 x0 x0) = (d2 (d1 (d1 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e161 x0)) : (d2 (d1 (d1 x0 x0) x0) x0) = (d2 (d1 x0 x0) x0))).trans ((e29 x0 x0) : (d2 (d1 x0 x0) x0) = x0))
  have e180 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e177 x0).symm) : (d2 x0 x0) = (d2 (d1 x0 x0) x0)).trans ((e29 x0 x0) : (d2 (d1 x0 x0) x0) = x0))
  have e185 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e180 x1).symm) : (op x0 x1) = (op x0 (d2 x1 x1))).trans ((e65 x0 x1) : (op x0 (d2 x1 x1)) = (d2 x0 x1)))
  have e186 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 x1 x0) := fun x0 x1 => ((((e86 x1 x0).symm : (d1 x0 x1) = (op (d1 x1 x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e177 x1)) : (op (d1 x1 x1) x0) = (op x1 x0))).trans ((e185 x1 x0) : (op x1 x0) = (d2 x1 x0)))
  have e187 : ∀ (x0 x1 : M), (d2 x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((e186 (d2 x1 x0) x0).symm : (d2 x0 (d2 x1 x0)) = (d1 (d2 x1 x0) x0)).trans ((e28 x1 x0) : (d1 (d2 x1 x0) x0) = x1))
  have e188 : ∀ (x0 x2 : M), (d2 (d2 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d2 h x0), (e187 x0 h)⟩) (d2 (d2 x0 x2) x0) x2 (e187 x0 (d2 x0 x2))
  have e189 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = x1 := fun x0 x1 => ((e188 x0 x1) : (d2 (d2 x0 x1) x0) = x1)
  have e191 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 x1 (d2 x1 x2))) = (d2 x0 x1) := fun x0 x1 x2 => (((((e185 x0 (d2 x1 (d2 x1 x2))).symm : (d2 x0 (d2 x1 (d2 x1 x2))) = (op x0 (d2 x1 (d2 x1 x2)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e185 x1 (d2 x1 x2)).symm) : (op x0 (d2 x1 (d2 x1 x2))) = (op x0 (op x1 (d2 x1 x2))))).trans ((congrArg (fun (h : M) => (op x0 (op x1 h))) (e185 x1 x2).symm) : (op x0 (op x1 (d2 x1 x2))) = (op x0 (op x1 (op x1 x2))))).trans ((e37 x0 x1 x2) : (op x0 (op x1 (op x1 x2))) = (d2 x0 x1)))
  have e193 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e187 (d2 x0 x1) x0).symm : x0 = (d2 (d2 x0 x1) (d2 x0 (d2 x0 x1)))).trans ((e191 (d2 x0 x1) x0 x1) : (d2 (d2 x0 x1) (d2 x0 (d2 x0 x1))) = (d2 (d2 x0 x1) x0))).trans ((e189 x0 x1) : (d2 (d2 x0 x1) x0) = x1))
  intro ua ub
  exact (e193 ua ua).symm.trans (e193 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 x1) x1) x1) x0) (op x1 (op x1 (op x2 x3))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
