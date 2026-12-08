import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op (op x2 x0) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op (op x2 x0) x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (op x1 (op (op x2 x1) x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x0 x0) (op (op x1 (op (op x2 x1) x1)) x0))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 x0) x0)) := ⟨fun x0 x1 => (op x0 (op (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op (op x1 x0) x0)) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 x0) (op (d1 x1 x2) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 x0) (op h x0)))) (e9 x1 x2).symm) : (op x0 (op (op x0 x0) (op (d1 x1 x2) x0))) = (op x0 (op (op x0 x0) (op (op x1 (op (op x2 x1) x1)) x0)))).trans ((e4 x0 x1 x2) : (op x0 (op (op x0 x0) (op (op x1 (op (op x2 x1) x1)) x0))) = x1))
  have e16 : ∀ (x0 x2 x3 : M), (op (op x0 x0) (op (d1 (op x0 x3) x2) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 x0) (op (d1 h x2) x0)), (e15 x0 h x2)⟩) (op (op x0 x0) (op (d1 (op x0 x3) x2) x0)) x3 (e15 x0 (op x0 x3) x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x1) (op (d1 x0 x0) x1)) := ⟨fun x0 x1 => (op (op x1 x1) (op (d1 x0 x0) x1)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op (op x0 x0) (op (d1 x1 x1) x0)) = (d2 x1 x0) := fun x0 x1 => ((e17 x1 x0).symm : (op (op x0 x0) (op (d1 x1 x1) x0)) = (d2 x1 x0))
  have e19 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e17 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (op x0 x0) (op (d1 x1 x1) x0)))).trans ((e15 x0 x1 x1) : (op x0 (op (op x0 x0) (op (d1 x1 x1) x0))) = x1))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e17 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (op x0 x0) (op (d1 (op x0 x1) (op x0 x1)) x0))).trans ((e16 x0 (op x0 x1) x1) : (op (op x0 x0) (op (d1 (op x0 x1) (op x0 x1)) x0)) = x1))
  have e21 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op (d1 (op x0 x1) x2) x0)) = x1 := fun x0 x1 x2 => ((e16 x0 x2 x1) : (op (op x0 x0) (op (d1 (op x0 x1) x2) x0)) = x1)
  have e22 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op (op x0 x0) x3)) x2) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 x0) h))) (fun (h : M) => ⟨(op (d1 h x2) x0), (e15 x0 h x2)⟩) (op (d1 (op x0 (op (op x0 x0) x3)) x2) x0) x3 (e15 x0 (op x0 (op (op x0 x0) x3)) x2)
  have e23 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 (op (op x0 x0) x1)) x2) x0) = x1 := fun x0 x1 x2 => ((e22 x0 x2 x1) : (op (d1 (op x0 (op (op x0 x0) x1)) x2) x0) = x1)
  have e24 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op (op x0 x0) (op x3 x0))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 x0) (op h x0)))) (fun (h : M) => ⟨(d1 h x2), (e15 x0 h x2)⟩) (d1 (op x0 (op (op x0 x0) (op x3 x0))) x2) x3 (e15 x0 (op x0 (op (op x0 x0) (op x3 x0))) x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op (op x0 x0) (op x1 x0))) x2) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (d1 (op x0 (op (op x0 x0) (op x1 x0))) x2) = x1)
  have e33 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 (d1 x1 x0) x1) := fun x0 x1 => (((e20 x1 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op x1 (op (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e9 x1 x0)) : (d2 (op x1 (op (op x0 x1) x1)) x1) = (d2 (d1 x1 x0) x1)))
  have e49 : ∀ (x0 x1 : M), (op (d1 (d1 x0 x0) x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d1 h x1) x0)) (e9 x0 x0).symm) : (op (d1 (d1 x0 x0) x1) x0) = (op (d1 (op x0 (op (op x0 x0) x0)) x1) x0)).trans ((e23 x0 x0 x1) : (op (d1 (op x0 (op (op x0 x0) x0)) x1) x0) = x0))
  have e59 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e15 x0 x0 x2).symm) : (d1 x0 x1) = (d1 (op x0 (op (op x0 x0) (op (d1 x0 x2) x0))) x1)).trans ((e25 x0 (d1 x0 x2) x1) : (d1 (op x0 (op (op x0 x0) (op (d1 x0 x2) x0))) x1) = (d1 x0 x2)))
  have e63 : ∀ (x0 x1 : M), (d1 x0 x0) = (d1 x0 x1) := fun x0 x1 => ((((e25 x0 (d1 x0 x0) x1).symm : (d1 x0 x0) = (d1 (op x0 (op (op x0 x0) (op (d1 x0 x0) x0))) x1)).trans ((congrArg (fun (h : M) => (d1 (op x0 h) x1)) (e18 x0 x0)) : (d1 (op x0 (op (op x0 x0) (op (d1 x0 x0) x0))) x1) = (d1 (op x0 (d2 x0 x0)) x1))).trans ((congrArg (fun (h : M) => (d1 h x1)) (e19 x0 x0)) : (d1 (op x0 (d2 x0 x0)) x1) = (d1 x0 x1)))
  have e78 : ∀ (x0 : M), (op x0 (op x0 x0)) = (d1 x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (op x0 (op h x0))) (e49 x0 x0).symm) : (op x0 (op x0 x0)) = (op x0 (op (op (d1 (d1 x0 x0) x0) x0) x0))).trans ((e9 x0 (d1 (d1 x0 x0) x0)) : (op x0 (op (op (d1 (d1 x0 x0) x0) x0) x0)) = (d1 x0 (d1 (d1 x0 x0) x0)))).trans ((e63 x0 (d1 (d1 x0 x0) x0)).symm : (d1 x0 (d1 (d1 x0 x0) x0)) = (d1 x0 x0)))
  have e91 : ∀ (x0 : M), (op (op x0 x0) x0) = (op x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e49 x0 x0).symm) : (op (op x0 x0) x0) = (op (op x0 x0) (op (d1 (d1 x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (op (op x0 x0) (op (d1 h x0) x0))) (e78 x0).symm) : (op (op x0 x0) (op (d1 (d1 x0 x0) x0) x0)) = (op (op x0 x0) (op (d1 (op x0 (op x0 x0)) x0) x0)))).trans ((e21 x0 (op x0 x0) x0) : (op (op x0 x0) (op (d1 (op x0 (op x0 x0)) x0) x0)) = (op x0 x0)))
  have e106 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((e25 x0 (op x0 x0) x0).symm : (op x0 x0) = (d1 (op x0 (op (op x0 x0) (op (op x0 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (d1 (op x0 (op (op x0 x0) h)) x0)) (e91 x0)) : (d1 (op x0 (op (op x0 x0) (op (op x0 x0) x0))) x0) = (d1 (op x0 (op (op x0 x0) (op x0 x0))) x0))).trans ((e25 x0 x0 x0) : (d1 (op x0 (op (op x0 x0) (op x0 x0))) x0) = x0))
  have e107 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((((e9 x0 x0).symm : (d1 x0 x0) = (op x0 (op (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (e106 x0)) : (op x0 (op (op x0 x0) x0)) = (op x0 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e106 x0)) : (op x0 (op x0 x0)) = (op x0 x0))).trans ((e106 x0) : (op x0 x0) = x0))
  have e108 : ∀ (x0 : M), (d2 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h x0)) (e106 x0).symm) : (d2 x0 x0) = (d2 (op x0 x0) x0)).trans ((e20 x0 x0) : (d2 (op x0 x0) x0) = x0))
  have e109 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((e59 x0 x0 x1).symm : (d1 x0 x1) = (d1 x0 x0)).trans ((e107 x0) : (d1 x0 x0) = x0))
  have e112 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = x1 := fun x0 x1 => ((((e33 x0 x1) : (op (op x0 x1) x1) = (d2 (d1 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e109 x1 x0)) : (d2 (d1 x1 x0) x1) = (d2 x1 x1))).trans ((e108 x1) : (d2 x1 x1) = x1))
  have e116 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e109 x1 x0).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (d1 x1 x0) x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h (op (d1 x1 x0) x0)))) (e106 x0).symm) : (op x0 (op x0 (op (d1 x1 x0) x0))) = (op x0 (op (op x0 x0) (op (d1 x1 x0) x0))))).trans ((e15 x0 x1 x0) : (op x0 (op (op x0 x0) (op (d1 x1 x0) x0))) = x1))
  have e123 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((((e116 x1 (op x0 x1)).symm : (op x0 x1) = (op x1 (op x1 (op (op x0 x1) x1)))).trans ((congrArg (fun (h : M) => (op x1 (op x1 h))) (e112 x0 x1)) : (op x1 (op x1 (op (op x0 x1) x1))) = (op x1 (op x1 x1)))).trans ((congrArg (fun (h : M) => (op x1 h)) (e106 x1)) : (op x1 (op x1 x1)) = (op x1 x1))).trans ((e106 x1) : (op x1 x1) = x1))
  have e141 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e123 x0 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op x0 h)) (e123 x0 x0).symm) : (op x0 x0) = (op x0 (op x0 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op x0 h))) (e123 x1 x0).symm) : (op x0 (op x0 x0)) = (op x0 (op x0 (op x1 x0))))).trans ((e116 x0 x1) : (op x0 (op x0 (op x1 x0))) = x1))
  intro ua ub
  exact (e141 ua ua).symm.trans (e141 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x1 x1) (op (op x0 (op (op x2 x0) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
