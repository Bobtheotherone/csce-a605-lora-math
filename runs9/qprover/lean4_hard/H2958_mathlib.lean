import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op (op (op x2 x1) x3) x2))) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op (op (op x2 x1) x3) x2))) x1) x1) := e0
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op (op x1 x1) (op (op (op x2 x0) x3) x2))) x0) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 (op (op x1 x1) (op (op (op x2 x0) x3) x2))) x0) x0) = x1)
  have e15 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op (op x4 x0) (op x4 x0)) (op (op (op x2 x0) x3) x2))) x0) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h h) (op (op (op x2 x0) x3) x2))) x0), (e6 x0 h x2 x3)⟩) (op (op x0 (op (op (op x4 x0) (op x4 x0)) (op (op (op x2 x0) x3) x2))) x0) x4 (e6 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 x0) (op (op (op x0 x1) x0) x0))) x1) := ⟨fun x0 x1 => (op (op x1 (op (op x0 x0) (op (op (op x0 x1) x0) x0))) x1), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e16 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 x0) (op (op (op x0 x1) x0) x0))) x1) x1)).trans ((e6 x1 x0 x0 x0) : (op (op (op x1 (op (op x0 x0) (op (op (op x0 x1) x0) x0))) x1) x1) = x0))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e16 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op (op (op (op x0 x1) x1) (op x0 x1)) (op x0 x1)))) x1)).trans ((e15 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op x0 x1)) (op (op (op (op x0 x1) x1) (op x0 x1)) (op x0 x1)))) x1) = x0))
  have e27 : ∀ (x0 x2 x3 x4 : M), (op (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0)) (op (op (op x2 x0) x3) x2)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op h h) (op (op (op x2 x0) x3) x2)), (e6 x0 h x2 x3)⟩) (op (op (op (op (op x0 x4) x0) x0) (op (op (op x0 x4) x0) x0)) (op (op (op x2 x0) x3) x2)) x4 (e6 x0 (op (op (op x0 x4) x0) x0) x2 x3)
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 x0) (op (op (op x0 x1) x0) x0)) := ⟨fun x0 x1 => (op (op x0 x0) (op (op (op x0 x1) x0) x0)), fun x0 x1 => rfl⟩
  have e29 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op (op x0 x1) x0) x0)) = (d3 x0 x1) := fun x0 x1 => ((e28 x0 x1).symm : (op (op x0 x0) (op (op (op x0 x1) x0) x0)) = (d3 x0 x1))
  have e30 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1 x0)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e28 x1 x0)) : (op (op (op x0 (d3 x1 x0)) x0) x0) = (op (op (op x0 (op (op x1 x1) (op (op (op x1 x0) x1) x1))) x0) x0)).trans ((e6 x0 x1 x1 x1) : (op (op (op x0 (op (op x1 x1) (op (op (op x1 x0) x1) x1))) x0) x0) = x1))
  have e31 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0) x0) = x1 := fun x0 x1 => (((e28 (op (op (op x0 x1) x0) x0) x0) : (d3 (op (op (op x0 x1) x0) x0) x0) = (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op (op (op x0 x1) x0) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0)))).trans ((e27 x0 (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op x0 x1) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op (op (op (op x0 x1) x0) x0) x0) (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0))) = x1))
  have e64 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h x0)), (e30 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0) x0)) x2 (e30 x0 (op (op x2 x0) x0))
  have e65 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0) x0)) = x1 := fun x0 x1 => ((e64 x0 x1) : (op x0 (d3 (op (op x1 x0) x0) x0)) = x1)
  have e74 : ∀ (x0 x2 : M), (op (op (op x0 (d3 x2 x0)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op (op x0 h) x0) x0), (e31 x0 h)⟩) (op (op (op x0 (d3 x2 x0)) x0) x0) x2 (e31 x0 (d3 x2 x0))
  obtain ⟨d4, e75⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e76 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d4 x1 x0) := fun x0 x1 => ((e75 x1 x0).symm : (op (op (op x0 x1) x0) x0) = (d4 x1 x0))
  have e78 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e75 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (op x1 (d3 x0 x1)) x1) x1)).trans ((e74 x1 x0) : (op (op (op x1 (d3 x0 x1)) x1) x1) = x0))
  have e81 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op (op x1 x2) x3) x1)) = (d3 x0 x2) := fun x0 x1 x2 x3 => (((e31 x2 (op (op x0 x0) (op (op (op x1 x2) x3) x1))).symm : (op (op x0 x0) (op (op (op x1 x2) x3) x1)) = (d3 (op (op (op x2 (op (op x0 x0) (op (op (op x1 x2) x3) x1))) x2) x2) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e6 x2 x0 x1 x3)) : (d3 (op (op (op x2 (op (op x0 x0) (op (op (op x1 x2) x3) x1))) x2) x2) x2) = (d3 x0 x2)))
  have e96 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e19 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e76 x0 x1)) : (d1 (op (op (op x0 x1) x0) x0) x0) = (d1 (d4 x1 x0) x0)))
  have e110 : ∀ (x0 x1 : M), (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op (op x0 x1) x1) x1))) (e65 x1 x0).symm) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1))).trans ((e19 x1 (d3 (op (op x0 x1) x1) x1)) : (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1)) = x1))
  have e116 : ∀ (x0 x1 : M), (op (op x0 x0) (d4 x1 x0)) = (d3 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e76 x0 x1).symm) : (op (op x0 x0) (d4 x1 x0)) = (op (op x0 x0) (op (op (op x0 x1) x0) x0))).trans ((e29 x0 x1) : (op (op x0 x0) (op (op (op x0 x1) x0) x0)) = (d3 x0 x1)))
  have e120 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d3 x0 (d3 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e78 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d4 (d3 x1 x0) x0))).trans ((e116 x0 (d3 x1 x0)) : (op (op x0 x0) (d4 (d3 x1 x0) x0)) = (d3 x0 (d3 x1 x0))))
  have e143 : ∀ (x0 x2 : M), (d3 (op (op x0 (d1 x0 x2)) (d1 x0 x2)) (d1 x0 x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d3 (op (op x0 h) h) h), (e110 x0 h)⟩) (d3 (op (op x0 (d1 x0 x2)) (d1 x0 x2)) (d1 x0 x2)) x2 (e110 x0 (d1 x0 x2))
  obtain ⟨d5, e144⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e146 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e144 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op (op x0 x1) x1) x1))).trans ((e110 x0 x1) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1))
  have e147 : ∀ (x0 x1 : M), (d5 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e144 (d1 x0 x1) x0) : (d5 (d1 x0 x1) x0) = (d3 (op (op x0 (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1))).trans ((e143 x0 x1) : (d3 (op (op x0 (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) = x1))
  have e153 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e146 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e18 x1 (d5 x0 x1)) : (op (d1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e156 : ∀ (x0 x1 : M), (d5 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d5 h (op x0 x1))) (e19 x0 x1).symm) : (d5 x0 (op x0 x1)) = (d5 (d1 (op x0 x1) x1) (op x0 x1))).trans ((e147 (op x0 x1) x1) : (d5 (d1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e171 : ∀ (x0 x1 : M), (d5 (op x0 x0) (d3 x0 x1)) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d5 (op x0 x0) h)) (e116 x0 x1).symm) : (d5 (op x0 x0) (d3 x0 x1)) = (d5 (op x0 x0) (op (op x0 x0) (d4 x1 x0)))).trans ((e156 (op x0 x0) (d4 x1 x0)) : (d5 (op x0 x0) (op (op x0 x0) (d4 x1 x0))) = (d4 x1 x0)))
  have e194 : ∀ (x0 x1 : M), (d3 x0 (d3 (d5 (op x0 x0) x1) x0)) = x1 := fun x0 x1 => (((e120 x0 (d5 (op x0 x0) x1)).symm : (d3 x0 (d3 (d5 (op x0 x0) x1) x0)) = (op (op x0 x0) (d5 (op x0 x0) x1))).trans ((e153 (op x0 x0) x1) : (op (op x0 x0) (d5 (op x0 x0) x1)) = x1))
  have e275 : ∀ (x0 x1 : M), (d4 x0 (d3 (d5 (op x1 x1) x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d3 (d5 (op x1 x1) x0) x1))) (e194 x1 x0).symm) : (d4 x0 (d3 (d5 (op x1 x1) x0) x1)) = (d4 (d3 x1 (d3 (d5 (op x1 x1) x0) x1)) (d3 (d5 (op x1 x1) x0) x1))).trans ((e78 x1 (d3 (d5 (op x1 x1) x0) x1)) : (d4 (d3 x1 (d3 (d5 (op x1 x1) x0) x1)) (d3 (d5 (op x1 x1) x0) x1)) = x1))
  obtain ⟨d6, e327⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d3 (d5 (op x0 x0) x1) x0) := ⟨fun x0 x1 => (d3 (d5 (op x0 x0) x1) x0), fun x0 x1 => rfl⟩
  have e329 : ∀ (x0 x1 : M), (d4 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e327 x1 x0)) : (d4 x0 (d6 x1 x0)) = (d4 x0 (d3 (d5 (op x1 x1) x0) x1))).trans ((e275 x0 x1) : (d4 x0 (d3 (d5 (op x1 x1) x0) x1)) = x1))
  have e592 : ∀ (x0 x1 x2 x3 : M), (d3 x0 (d3 (op (op (op x1 x2) x3) x1) x0)) = (d3 x0 x2) := fun x0 x1 x2 x3 => (((e120 x0 (op (op (op x1 x2) x3) x1)).symm : (d3 x0 (d3 (op (op (op x1 x2) x3) x1) x0)) = (op (op x0 x0) (op (op (op x1 x2) x3) x1))).trans ((e81 x0 x1 x2 x3) : (op (op x0 x0) (op (op (op x1 x2) x3) x1)) = (d3 x0 x2)))
  have e601 : ∀ (x0 x1 x2 : M), (d3 x0 (d3 (d4 x1 x2) x0)) = (d3 x0 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (d3 x0 (d3 h x0))) (e18 (d4 x1 x2) x2).symm) : (d3 x0 (d3 (d4 x1 x2) x0)) = (d3 x0 (d3 (op (d1 (d4 x1 x2) x2) x2) x0))).trans ((congrArg (fun (h : M) => (d3 x0 (d3 (op h x2) x0))) (e96 x2 x1).symm) : (d3 x0 (d3 (op (d1 (d4 x1 x2) x2) x2) x0)) = (d3 x0 (d3 (op (op (op x2 x1) x2) x2) x0)))).trans ((e592 x0 x2 x1 x2) : (d3 x0 (d3 (op (op (op x2 x1) x2) x2) x0)) = (d3 x0 x1)))
  have e636 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = (d4 x0 x2) := fun x0 x1 x2 => (((((e171 x1 x0).symm : (d4 x0 x1) = (d5 (op x1 x1) (d3 x1 x0))).trans ((congrArg (fun (h : M) => (d5 (op x1 x1) h)) (e601 x1 x0 x2).symm) : (d5 (op x1 x1) (d3 x1 x0)) = (d5 (op x1 x1) (d3 x1 (d3 (d4 x0 x2) x1))))).trans ((e171 x1 (d3 (d4 x0 x2) x1)) : (d5 (op x1 x1) (d3 x1 (d3 (d4 x0 x2) x1))) = (d4 (d3 (d4 x0 x2) x1) x1))).trans ((e78 (d4 x0 x2) x1) : (d4 (d3 (d4 x0 x2) x1) x1) = (d4 x0 x2)))
  have e671 : ∀ (x0 x1 x2 : M), (d4 x0 x1) = x2 := fun x0 x1 x2 => (((e636 x0 (d6 x2 x0) x1).symm : (d4 x0 x1) = (d4 x0 (d6 x2 x0))).trans ((e329 x0 x2) : (d4 x0 (d6 x2 x0)) = x2))
  intro ua ub
  exact (e671 ua ua ua).symm.trans (e671 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op x0 x0) (op (op (op x2 x1) x3) x2))) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
