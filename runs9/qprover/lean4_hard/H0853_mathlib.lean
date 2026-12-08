import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x1 x2) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x1 x2) x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op x1 x0) (op (op x0 x2) x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op x1 x0) (op (op x0 x2) x1)) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 x1) (op (op x1 x2) x0)) := ⟨fun x0 x1 x2 => (op (op x0 x1) (op (op x1 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op (op x1 x2) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 x1) (op (op x1 x2) x0)) = (d1 x0 x1 x2))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x0 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e9 x1 x0 x2).symm) : (op x0 (op x0 (op (d1 x1 x0 x2) x0))) = (op x0 (op x0 (op (op (op x1 x0) (op (op x0 x2) x1)) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op (op x1 x0) (op (op x0 x2) x1)) x0))) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x0 x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x0 x2) x0)), (e17 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x0 x2) x0)) x3 (e17 x0 (op x0 x3) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x1 x0) x1)) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x1 x0) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x0 x1) x0)))).trans ((e17 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x0 x1) x0))) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) x0 (op x0 x1)) x0))).trans ((e18 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) x0 (op x0 x1)) x0)) = x1))
  have e24 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op x0 x3)) x0 x2) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x0 x2) x0), (e17 x0 h x2)⟩) (op (d1 (op x0 (op x0 x3)) x0 x2) x0) x3 (e17 x0 (op x0 (op x0 x3)) x2)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op x0 (op x0 (d3 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e25 x1 x0)) : (op x0 (op x0 (d3 x1 x0))) = (op x0 (op x0 (op (d1 x1 x0 x1) x0)))).trans ((e17 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x0 x1) x0))) = x1))
  have e28 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e25 (op x0 (op x0 x1)) x0) : (d3 (op x0 (op x0 x1)) x0) = (op (d1 (op x0 (op x0 x1)) x0 (op x0 (op x0 x1))) x0)).trans ((e24 x0 (op x0 (op x0 x1)) x1) : (op (d1 (op x0 (op x0 x1)) x0 (op x0 (op x0 x1))) x0) = x1))
  have e29 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 (op x0 x1)) x0 x2) x0) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (op (d1 (op x0 (op x0 x1)) x0 x2) x0) = x1)
  have e39 : ∀ (x0 x1 x2 : M), (d1 x0 x1 (d2 x2 x1)) = (op (op x0 x1) (op x2 x0)) := fun x0 x1 x2 => (((e9 x0 x1 (d2 x2 x1)).symm : (d1 x0 x1 (d2 x2 x1)) = (op (op x0 x1) (op (op x1 (d2 x2 x1)) x0))).trans ((congrArg (fun (h : M) => (op (op x0 x1) (op h x0))) (e21 x1 x2)) : (op (op x0 x1) (op (op x1 (d2 x2 x1)) x0)) = (op (op x0 x1) (op x2 x0))))
  have e49 : ∀ (x0 x1 : M), (op x0 (d3 x1 x0)) = (d2 x1 x0) := fun x0 x1 => (((e22 x0 (op x0 (d3 x1 x0))).symm : (op x0 (d3 x1 x0)) = (d2 (op x0 (op x0 (d3 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e27 x0 x1)) : (d2 (op x0 (op x0 (d3 x1 x0))) x0) = (d2 x1 x0)))
  have e53 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x1) = (d3 x0 x1) := fun x0 x1 x2 => (((e28 x1 (op (d1 x0 x1 x2) x1)).symm : (op (d1 x0 x1 x2) x1) = (d3 (op x1 (op x1 (op (d1 x0 x1 x2) x1))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e17 x1 x0 x2)) : (d3 (op x1 (op x1 (op (d1 x0 x1 x2) x1))) x1) = (d3 x0 x1)))
  have e83 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 (op x1 x0)) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 (op x1 x0)) x1 x2))) (e29 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 (op x1 x0)) x1 x2)) = (d2 (op (d1 (op x1 (op x1 x0)) x1 x2) x1) (d1 (op x1 (op x1 x0)) x1 x2))).trans ((e22 (d1 (op x1 (op x1 x0)) x1 x2) x1) : (d2 (op (d1 (op x1 (op x1 x0)) x1 x2) x1) (d1 (op x1 (op x1 x0)) x1 x2)) = x1))
  have e123 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1) (d1 x0 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1 x2))) (e53 x0 x1 x2).symm) : (d2 (d3 x0 x1) (d1 x0 x1 x2)) = (d2 (op (d1 x0 x1 x2) x1) (d1 x0 x1 x2))).trans ((e22 (d1 x0 x1 x2) x1) : (d2 (op (d1 x0 x1 x2) x1) (d1 x0 x1 x2)) = x1))
  have e143 : ∀ (x0 x2 x3 : M), (d1 (op (d2 x0 x3) (op (d2 x0 x3) x0)) (d2 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op h (op h x0)) h x2), (e83 x0 h x2)⟩) (d1 (op (d2 x0 x3) (op (d2 x0 x3) x0)) (d2 x0 x3) x2) x3 (e83 x0 (d2 x0 x3) x2)
  obtain ⟨d4, e144⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op x0 (op x0 x1)) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 (op x0 x1)) x0 x0), fun x0 x1 => rfl⟩
  have e145 : ∀ (x0 x1 : M), (d1 (op x0 (op x0 x1)) x0 x0) = (d4 x0 x1) := fun x0 x1 => ((e144 x0 x1).symm : (d1 (op x0 (op x0 x1)) x0 x0) = (d4 x0 x1))
  have e146 : ∀ (x0 x1 : M), (d2 x0 (d4 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e144 x1 x0)) : (d2 x0 (d4 x1 x0)) = (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1))).trans ((e83 x0 x1 x1) : (d2 x0 (d1 (op x1 (op x1 x0)) x1 x1)) = x1))
  have e147 : ∀ (x0 x1 : M), (d4 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e144 (d2 x0 x1) x0) : (d4 (d2 x0 x1) x0) = (d1 (op (d2 x0 x1) (op (d2 x0 x1) x0)) (d2 x0 x1) (d2 x0 x1))).trans ((e143 x0 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) (op (d2 x0 x1) x0)) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e153 : ∀ (x0 x1 : M), (op (d4 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 x0 x1) h)) (e146 x1 x0).symm) : (op (d4 x0 x1) x0) = (op (d4 x0 x1) (d2 x1 (d4 x0 x1)))).trans ((e21 (d4 x0 x1) x1) : (op (d4 x0 x1) (d2 x1 (d4 x0 x1))) = x1))
  have e158 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d4 x1 (d3 x0 x1)) := fun x0 x1 x2 => (((e147 (d3 x0 x1) (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d4 (d2 (d3 x0 x1) (d1 x0 x1 x2)) (d3 x0 x1))).trans ((congrArg (fun (h : M) => (d4 h (d3 x0 x1))) (e123 x0 x1 x2)) : (d4 (d2 (d3 x0 x1) (d1 x0 x1 x2)) (d3 x0 x1)) = (d4 x1 (d3 x0 x1))))
  have e164 : ∀ (x0 x1 : M), (d4 x0 (d3 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => ((((e145 x0 (d3 x1 x0)).symm : (d4 x0 (d3 x1 x0)) = (d1 (op x0 (op x0 (d3 x1 x0))) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x0 x0)) (e49 x0 x1)) : (d1 (op x0 (op x0 (d3 x1 x0))) x0 x0) = (d1 (op x0 (d2 x1 x0)) x0 x0))).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e21 x0 x1)) : (d1 (op x0 (d2 x1 x0)) x0 x0) = (d1 x1 x0 x0)))
  have e188 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e164 x1 x0).symm : (d1 x0 x1 x1) = (d4 x1 (d3 x0 x1))).trans ((e158 x0 x1 x2).symm : (d4 x1 (d3 x0 x1)) = (d1 x0 x1 x2)))
  have e278 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (op (op x0 x1) (op x2 x0)) := fun x0 x1 x2 => (((e188 x0 x1 (d2 x2 x1)) : (d1 x0 x1 x1) = (d1 x0 x1 (d2 x2 x1))).trans ((e39 x0 x1 x2) : (d1 x0 x1 (d2 x2 x1)) = (op (op x0 x1) (op x2 x0))))
  have e302 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (op (op x0 x1) x2) := fun x0 x1 x2 => (((e278 x0 x1 (d4 x0 x2)) : (d1 x0 x1 x1) = (op (op x0 x1) (op (d4 x0 x2) x0))).trans ((congrArg (fun (h : M) => (op (op x0 x1) h)) (e153 x0 x2)) : (op (op x0 x1) (op (d4 x0 x2) x0)) = (op (op x0 x1) x2)))
  have e323 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = x2 := fun x0 x1 x2 => (((e302 x0 x1 (d2 x2 (op x0 x1))) : (d1 x0 x1 x1) = (op (op x0 x1) (d2 x2 (op x0 x1)))).trans ((e21 (op x0 x1) x2) : (op (op x0 x1) (d2 x2 (op x0 x1))) = x2))
  intro ua ub
  exact (e323 ua ua ua).symm.trans (e323 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op x0 x1) (op (op x1 x2) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
