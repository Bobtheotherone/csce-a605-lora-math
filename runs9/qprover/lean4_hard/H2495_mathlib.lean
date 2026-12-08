import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 x2) (op (op x0 (op (op x3 x2) x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 x2) (op (op x0 (op (op x3 x2) x0)) (op x1 x1)))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 x1) (op (op x2 (op (op x3 x1) x2)) (op x0 x0)))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op (op x0 x1) (op (op x2 (op (op x3 x1) x2)) (op x0 x0)))) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) x0)) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x1 x2) x0)) = (d1 x0 x1 x2))
  have e33 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 x1) (op (d1 x2 x3 x1) (op x0 x0)))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x1) (op h (op x0 x0))))) (e9 x2 x3 x1).symm) : (op x0 (op (op x0 x1) (op (d1 x2 x3 x1) (op x0 x0)))) = (op x0 (op (op x0 x1) (op (op x2 (op (op x3 x1) x2)) (op x0 x0))))).trans ((e4 x0 x1 x2 x3) : (op x0 (op (op x0 x1) (op (op x2 (op (op x3 x1) x2)) (op x0 x0)))) = x2))
  have e34 : ∀ (x0 x1 x3 x4 : M), (op (op x0 x1) (op (d1 (op x0 x4) x3 x1) (op x0 x0))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 x1) (op (d1 h x3 x1) (op x0 x0))), (e33 x0 x1 h x3)⟩) (op (op x0 x1) (op (d1 (op x0 x4) x3 x1) (op x0 x0))) x4 (e33 x0 x1 (op x0 x4) x3)
  obtain ⟨d2, e35⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x0) (op (d1 x0 x0 x0) (op x1 x1))) := ⟨fun x0 x1 => (op (op x1 x0) (op (d1 x0 x0 x0) (op x1 x1))), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e35 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op x0 (op x0 x1)) (op (d1 (op x0 x1) (op x0 x1) (op x0 x1)) (op x0 x0)))).trans ((e34 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 (op x0 x1)) (op (d1 (op x0 x1) (op x0 x1) (op x0 x1)) (op x0 x0))) = x1))
  have e39 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (d1 (op x0 x2) x3 x1) (op x0 x0))) = x2 := fun x0 x1 x2 x3 => ((e34 x0 x1 x3 x2) : (op (op x0 x1) (op (d1 (op x0 x2) x3 x1) (op x0 x0))) = x2)
  have e70 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) x0) = (op (op x1 x2) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (op x0 (op (op x1 x2) x0)) x0)).trans ((e38 x0 (op (op x1 x2) x0)) : (d2 (op x0 (op (op x1 x2) x0)) x0) = (op (op x1 x2) x0)))
  obtain ⟨d4, e92⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (op x1 (op (op x1 x2) x0)) := ⟨fun x0 x1 x2 => (op x1 (op (op x1 x2) x0)), fun x0 x1 x2 => rfl⟩
  have e93 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x1) x2)) = (d4 x2 x0 x1) := fun x0 x1 x2 => ((e92 x2 x0 x1).symm : (op x0 (op (op x0 x1) x2)) = (d4 x2 x0 x1))
  have e176 : ∀ (x0 x1 x3 x4 : M), (op x0 (op (op x0 x1) (op (d1 x4 x3 x1) (op x0 x0)))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x1) (op (d1 h x3 x1) (op x0 x0)))) (fun (h : M) => ⟨(op x0 h), (e39 x0 x1 h x3)⟩) (op x0 (op (op x0 x1) (op (d1 x4 x3 x1) (op x0 x0)))) x4 (e39 x0 x1 (op (op x0 x1) (op (d1 x4 x3 x1) (op x0 x0))) x3)
  have e177 : ∀ (x0 x1 x2 x3 : M), (d4 (op (d1 x0 x1 x2) (op x3 x3)) x3 x2) = x0 := fun x0 x1 x2 x3 => (((e93 x3 x2 (op (d1 x0 x1 x2) (op x3 x3))).symm : (d4 (op (d1 x0 x1 x2) (op x3 x3)) x3 x2) = (op x3 (op (op x3 x2) (op (d1 x0 x1 x2) (op x3 x3))))).trans ((e176 x3 x2 x1 x0) : (op x3 (op (op x3 x2) (op (d1 x0 x1 x2) (op x3 x3)))) = x0))
  have e211 : ∀ (x1 x2 x3 x4 : M), (d1 (d4 (op x4 (op x3 x3)) x3 x2) x1 x2) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d4 (op h (op x3 x3)) x3 x2)) (fun (h : M) => ⟨(d1 h x1 x2), (e177 h x1 x2 x3)⟩) (d1 (d4 (op x4 (op x3 x3)) x3 x2) x1 x2) x4 (e177 (d4 (op x4 (op x3 x3)) x3 x2) x1 x2 x3)
  have e212 : ∀ (x0 x1 x2 x3 : M), (d1 (d4 (op x0 (op x1 x1)) x1 x2) x3 x2) = x0 := fun x0 x1 x2 x3 => ((e211 x3 x2 x1 x0) : (d1 (d4 (op x0 (op x1 x1)) x1 x2) x3 x2) = x0)
  have e251 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e177 x0 x3 x2 x0).symm) : (d1 x0 x1 x2) = (d1 (d4 (op (d1 x0 x3 x2) (op x0 x0)) x0 x2) x1 x2)).trans ((e212 (d1 x0 x3 x2) x0 x2 x1) : (d1 (d4 (op (d1 x0 x3 x2) (op x0 x0)) x0 x2) x1 x2) = (d1 x0 x3 x2)))
  have e319 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x3 x1) x2) := fun x0 x1 x2 x3 => ((((e70 x2 x0 x1).symm : (op (op x0 x1) x2) = (d2 (d1 x2 x0 x1) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e251 x2 x3 x1 x0).symm) : (d2 (d1 x2 x0 x1) x2) = (d2 (d1 x2 x3 x1) x2))).trans ((e70 x2 x3 x1) : (d2 (d1 x2 x3 x1) x2) = (op (op x3 x1) x2)))
  have e347 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => ((((e212 (op x0 x1) x0 x0 x0).symm : (op x0 x1) = (d1 (d4 (op (op x0 x1) (op x0 x0)) x0 x0) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (d4 h x0 x0) x0 x0)) (e319 x2 x1 (op x0 x0) x0).symm) : (d1 (d4 (op (op x0 x1) (op x0 x0)) x0 x0) x0 x0) = (d1 (d4 (op (op x2 x1) (op x0 x0)) x0 x0) x0 x0))).trans ((e212 (op x2 x1) x0 x0 x0) : (d1 (d4 (op (op x2 x1) (op x0 x0)) x0 x0) x0 x0) = (op x2 x1)))
  have e366 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op x2 (op x0 x0))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e347 (d1 (op x0 x3) x0 x1) (op x0 x0) x2).symm) : (op (op x0 x1) (op x2 (op x0 x0))) = (op (op x0 x1) (op (d1 (op x0 x3) x0 x1) (op x0 x0)))).trans ((e39 x0 x1 x3 x0) : (op (op x0 x1) (op (d1 (op x0 x3) x0 x1) (op x0 x0))) = x3))
  intro ua ub
  exact (e366 ua ua ua ua).symm.trans (e366 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 x2) (op (op x0 (op (op x3 x2) x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
