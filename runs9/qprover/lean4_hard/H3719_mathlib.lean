import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op (op (op x0 (op x1 x2)) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op (op (op x0 (op x1 x2)) x0) x1)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (op (op x3 (op x0 x1)) x3) x0)) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op x0 (op x1 x2)) (op (op (op x3 (op x0 x1)) x3) x0)) x0) = x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x0 (op x1 x2)) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 x2)) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op (op x0 (op x1 x2)) x0) = (d1 x0 x1 x2))
  have e33 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) (op (d1 x3 x0 x1) x0)) x0) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 x2)) (op h x0)) x0)) (e9 x3 x0 x1).symm) : (op (op (op x0 (op x1 x2)) (op (d1 x3 x0 x1) x0)) x0) = (op (op (op x0 (op x1 x2)) (op (op (op x3 (op x0 x1)) x3) x0)) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 (op x1 x2)) (op (op (op x3 (op x0 x1)) x3) x0)) x0) = x3))
  have e34 : ∀ (x0 x1 x2 x4 : M), (op (op x0 (op x1 x2)) (op (d1 (op x4 x0) x0 x1) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op x1 x2)) (op (d1 h x0 x1) x0)), (e33 x0 x1 x2 h)⟩) (op (op x0 (op x1 x2)) (op (d1 (op x4 x0) x0 x1) x0)) x4 (e33 x0 x1 x2 (op x4 x0))
  obtain ⟨d2, e35⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 (op x0 x0)) (op (d1 x0 x1 x0) x1)) := ⟨fun x0 x1 => (op (op x1 (op x0 x0)) (op (d1 x0 x1 x0) x1)), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e35 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op (op x0 x1) (op x0 x1))) (op (d1 (op x0 x1) x1 (op x0 x1)) x1))).trans ((e34 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op (op x0 x1) (op x0 x1))) (op (d1 (op x0 x1) x1 (op x0 x1)) x1)) = x0))
  have e39 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x2)) (op (d1 (op x3 x0) x0 x1) x0)) = x3 := fun x0 x1 x2 x3 => ((e34 x0 x1 x2 x3) : (op (op x0 (op x1 x2)) (op (d1 (op x3 x0) x0 x1) x0)) = x3)
  have e40 : ∀ (x0 x1 x2 x4 : M), (op (d1 (op (op (op x0 (op x1 x2)) x4) x0) x0 x1) x0) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op x0 (op x1 x2)) h) x0)) (fun (h : M) => ⟨(op (d1 h x0 x1) x0), (e33 x0 x1 x2 h)⟩) (op (d1 (op (op (op x0 (op x1 x2)) x4) x0) x0 x1) x0) x4 (e33 x0 x1 x2 (op (op (op x0 (op x1 x2)) x4) x0))
  have e41 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op (op (op x0 (op x1 x2)) x3) x0) x0 x1) x0) = x3 := fun x0 x1 x2 x3 => ((e40 x0 x1 x2 x3) : (op (d1 (op (op (op x0 (op x1 x2)) x3) x0) x0 x1) x0) = x3)
  have e67 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x2) x0) = (op x0 (op x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x0)) (e9 x0 x1 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (op (op x0 (op x1 x2)) x0) x0)).trans ((e38 (op x0 (op x1 x2)) x0) : (d2 (op (op x0 (op x1 x2)) x0) x0) = (op x0 (op x1 x2))))
  have e108 : ∀ (x0 x1 x2 : M), (op (d1 (op (d1 x0 x1 x2) x0) x0 x1) x0) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 (op h x0) x0 x1) x0)) (e9 x0 x1 x2).symm) : (op (d1 (op (d1 x0 x1 x2) x0) x0 x1) x0) = (op (d1 (op (op (op x0 (op x1 x2)) x0) x0) x0 x1) x0)).trans ((e41 x0 x1 x2 x0) : (op (d1 (op (op (op x0 (op x1 x2)) x0) x0) x0 x1) x0) = x0))
  have e215 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => ((((e9 x0 x1 x2).symm : (d1 x0 x1 x2) = (op (op x0 (op x1 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 (op x1 x2)) h)) (e108 x0 x1 x3).symm) : (op (op x0 (op x1 x2)) x0) = (op (op x0 (op x1 x2)) (op (d1 (op (d1 x0 x1 x3) x0) x0 x1) x0)))).trans ((e39 x0 x1 x2 (d1 x0 x1 x3)) : (op (op x0 (op x1 x2)) (op (d1 (op (d1 x0 x1 x3) x0) x0 x1) x0)) = (d1 x0 x1 x3)))
  have e234 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 x2)) = (op x0 (op x1 x3)) := fun x0 x1 x2 x3 => ((((e67 x0 x1 x2).symm : (op x0 (op x1 x2)) = (d2 (d1 x0 x1 x2) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e215 x0 x1 x3 x2).symm) : (d2 (d1 x0 x1 x2) x0) = (d2 (d1 x0 x1 x3) x0))).trans ((e67 x0 x1 x3) : (d2 (d1 x0 x1 x3) x0) = (op x0 (op x1 x3))))
  have e274 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e41 x0 x0 x0 (op x0 x1)).symm : (op x0 x1) = (op (d1 (op (op (op x0 (op x0 x0)) (op x0 x1)) x0) x0 x0) x0)).trans ((congrArg (fun (h : M) => (op (d1 (op h x0) x0 x0) x0)) (e234 (op x0 (op x0 x0)) x0 x2 x1).symm) : (op (d1 (op (op (op x0 (op x0 x0)) (op x0 x1)) x0) x0 x0) x0) = (op (d1 (op (op (op x0 (op x0 x0)) (op x0 x2)) x0) x0 x0) x0))).trans ((e41 x0 x0 x0 (op x0 x2)) : (op (d1 (op (op (op x0 (op x0 x0)) (op x0 x2)) x0) x0 x0) x0) = (op x0 x2)))
  have e296 : ∀ (x0 x1 x2 x3 x4 : M), (op (op (op x0 (op x1 x2)) x3) x0) = x4 := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (op h x0)) (e274 (op x0 (op x1 x2)) (op (d1 x4 x0 x1) x0) x3).symm) : (op (op (op x0 (op x1 x2)) x3) x0) = (op (op (op x0 (op x1 x2)) (op (d1 x4 x0 x1) x0)) x0)).trans ((e33 x0 x1 x2 x4) : (op (op (op x0 (op x1 x2)) (op (d1 x4 x0 x1) x0)) x0) = x4))
  intro ua ub
  exact (e296 ua ua ua ua ua).symm.trans (e296 ua ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op x2 x3)) (op (op (op x0 (op x1 x2)) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
