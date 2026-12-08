import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) (op x0 x1)) (op x1 x0))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) (op x0 x1)) (op x1 x0))) x1)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op (op x2 x0) (op x1 x0)) (op x0 x1))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op (op x2 x0) (op x1 x0)) (op x0 x1))) x0)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op (op x1 x2) (op x0 x2)) (op x2 x0))) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x1 x2) (op x0 x2)) (op x2 x0))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x2) (op x0 x2)) (op x2 x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op (op x1 x2) (op x0 x2)) (op x2 x0))) = (d1 x0 x1 x2))
  have e14 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x2 x0) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e9 x1 x2 x0).symm) : (op x0 (op (d1 x1 x2 x0) x0)) = (op x0 (op (op x1 (op (op (op x2 x0) (op x1 x0)) (op x0 x1))) x0))).trans ((e4 x0 x1 x2) : (op x0 (op (op x1 (op (op (op x2 x0) (op x1 x0)) (op x0 x1))) x0)) = x1))
  have e15 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x2 x0) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x2 x0) x0), (e14 x0 h x2)⟩) (op (d1 (op x0 x3) x2 x0) x0) x3 (e14 x0 (op x0 x3) x2)
  obtain ⟨d2, e16⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x0 x1) x1) := ⟨fun x0 x1 => (op (d1 x0 x0 x1) x1), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (d1 x0 x0 x1) x1) = (d2 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (d1 x0 x0 x1) x1) = (d2 x0 x1))
  have e18 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x1 x0) x0))).trans ((e14 x0 x1 x1) : (op x0 (op (d1 x1 x1 x0) x0)) = x1))
  have e19 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) (op x0 x1) x0) x0)).trans ((e15 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) (op x0 x1) x0) x0) = x1))
  have e20 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x2 x0) x0) = x1 := fun x0 x1 x2 => ((e15 x0 x2 x1) : (op (d1 (op x0 x1) x2 x0) x0) = x1)
  have e21 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 x0)) x2 x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(d1 h x2 x0), (e14 x0 h x2)⟩) (d1 (op x0 (op x3 x0)) x2 x0) x3 (e14 x0 (op x0 (op x3 x0)) x2)
  have e22 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x0)) x2 x0) = x1 := fun x0 x1 x2 => ((e21 x0 x2 x1) : (d1 (op x0 (op x1 x0)) x2 x0) = x1)
  have e32 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x2 x1)) (op x1 x2)) = (d2 (d1 x2 x0 x1) x2) := fun x0 x1 x2 => (((e19 x2 (op (op (op x0 x1) (op x2 x1)) (op x1 x2))).symm : (op (op (op x0 x1) (op x2 x1)) (op x1 x2)) = (d2 (op x2 (op (op (op x0 x1) (op x2 x1)) (op x1 x2))) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e9 x2 x0 x1)) : (d2 (op x2 (op (op (op x0 x1) (op x2 x1)) (op x1 x2))) x2) = (d2 (d1 x2 x0 x1) x2)))
  have e37 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x0 x1))) (e17 x0 x1).symm) : (d2 (d2 x0 x1) (d1 x0 x0 x1)) = (d2 (op (d1 x0 x0 x1) x1) (d1 x0 x0 x1))).trans ((e19 (d1 x0 x0 x1) x1) : (d2 (op (d1 x0 x0 x1) x1) (d1 x0 x0 x1)) = x1))
  have e44 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 x0) x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 x0) x2 x1))) (e20 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 x0) x2 x1)) = (d2 (op (d1 (op x1 x0) x2 x1) x1) (d1 (op x1 x0) x2 x1))).trans ((e19 (d1 (op x1 x0) x2 x1) x1) : (d2 (op (d1 (op x1 x0) x2 x1) x1) (d1 (op x1 x0) x2 x1)) = x1))
  have e48 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x3 x2) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e14 x2 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x2 (op (d1 x0 x3 x2) x2)) x1 x2)).trans ((e22 x2 (d1 x0 x3 x2) x1) : (d1 (op x2 (op (d1 x0 x3 x2) x2)) x1 x2) = (d1 x0 x3 x2)))
  have e76 : ∀ (x0 x2 x3 : M), (d1 (op (d2 x0 x3) x0) x2 (d2 x0 x3)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op h x0) x2 h), (e44 x0 h x2)⟩) (d1 (op (d2 x0 x3) x0) x2 (d2 x0 x3)) x3 (e44 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e77⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x0 x1) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 x1) x0 x0), fun x0 x1 => rfl⟩
  have e78 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0 x0) = (d3 x0 x1) := fun x0 x1 => ((e77 x0 x1).symm : (d1 (op x0 x1) x0 x0) = (d3 x0 x1))
  have e79 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e77 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x1 x0) x1 x1))).trans ((e44 x0 x1 x1) : (d2 x0 (d1 (op x1 x0) x1 x1)) = x1))
  have e80 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e77 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1))).trans ((e76 x0 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e85 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e79 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e18 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e89 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((e80 (d2 x0 x1) (d1 x0 x0 x1)).symm : (d1 x0 x0 x1) = (d3 (d2 (d2 x0 x1) (d1 x0 x0 x1)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e37 x0 x1)) : (d3 (d2 (d2 x0 x1) (d1 x0 x0 x1)) (d2 x0 x1)) = (d3 x1 (d2 x0 x1))))
  have e92 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((e78 x0 (d2 x1 x0)).symm : (d3 x0 (d2 x1 x0)) = (d1 (op x0 (d2 x1 x0)) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e18 x0 x1)) : (d1 (op x0 (d2 x1 x0)) x0 x0) = (d1 x1 x0 x0)))
  have e111 : ∀ (x0 x1 : M), (d1 x0 x0 x1) = (d1 x0 x1 x1) := fun x0 x1 => (((e89 x0 x1) : (d1 x0 x0 x1) = (d3 x1 (d2 x0 x1))).trans ((e92 x1 x0) : (d3 x1 (d2 x0 x1)) = (d1 x0 x1 x1)))
  have e112 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x2 x1) := fun x0 x1 x2 => (((e111 x0 x1).symm : (d1 x0 x1 x1) = (d1 x0 x0 x1)).trans ((e48 x0 x0 x1 x2) : (d1 x0 x0 x1) = (d1 x0 x2 x1)))
  have e445 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x2 x1)) = (d2 (d1 x1 x2 x2) x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op h (op x1 x2)) (op x2 x1))) (e85 x2 x0).symm) : (op (op x0 (op x1 x2)) (op x2 x1)) = (op (op (op (d3 x2 x0) x2) (op x1 x2)) (op x2 x1))).trans ((e32 (d3 x2 x0) x2 x1) : (op (op (op (d3 x2 x0) x2) (op x1 x2)) (op x2 x1)) = (d2 (d1 x1 (d3 x2 x0) x2) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e112 x1 x2 (d3 x2 x0)).symm) : (d2 (d1 x1 (d3 x2 x0) x2) x1) = (d2 (d1 x1 x2 x2) x1)))
  have e498 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 (d1 x2 x1 x1) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e85 (op x2 x1) x0).symm) : (op x0 (op x1 x2)) = (op (op (d3 (op x2 x1) x0) (op x2 x1)) (op x1 x2))).trans ((e445 (d3 (op x2 x1) x0) x2 x1) : (op (op (d3 (op x2 x1) x0) (op x2 x1)) (op x1 x2)) = (d2 (d1 x2 x1 x1) x2)))
  have e549 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1 x1) x0) = x2 := fun x0 x1 x2 => (((e498 (d3 (op x1 x0) x2) x1 x0).symm : (d2 (d1 x0 x1 x1) x0) = (op (d3 (op x1 x0) x2) (op x1 x0))).trans ((e85 (op x1 x0) x2) : (op (d3 (op x1 x0) x2) (op x1 x0)) = x2))
  intro ua ub
  exact (e549 ua ua ua).symm.trans (e549 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) (op x0 x1)) (op x1 x0))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
