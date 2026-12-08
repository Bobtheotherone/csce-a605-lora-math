import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x2) (op (op x1 x1) x0))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x2) (op (op x1 x1) x0))) x1)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x0 x2) (op (op x0 x0) x1))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x0 x2) (op (op x0 x0) x1))) x0)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op x1 x2) (op (op x1 x1) x0))) := ⟨fun x0 x1 x2 => (op x0 (op (op x1 x2) (op (op x1 x1) x0))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) (op (op x1 x1) x0))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op x1 x2) (op (op x1 x1) x0))) = (d1 x0 x1 x2))
  have e17 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0 x2) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e9 x1 x0 x2).symm) : (op x0 (op (d1 x1 x0 x2) x0)) = (op x0 (op (op x1 (op (op x0 x2) (op (op x0 x0) x1))) x0))).trans ((e4 x0 x1 x2) : (op x0 (op (op x1 (op (op x0 x2) (op (op x0 x0) x1))) x0)) = x1))
  have e18 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0 x2) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0 x2) x0), (e17 x0 h x2)⟩) (op (d1 (op x0 x3) x0 x2) x0) x3 (e17 x0 (op x0 x3) x2)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e20 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d2 x0 x1) := fun x0 x1 => ((e19 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d2 x0 x1))
  have e21 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e19 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0 x1) x0))).trans ((e17 x0 x1 x1) : (op x0 (op (d1 x1 x0 x1) x0)) = x1))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e19 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0 (op x0 x1)) x0)).trans ((e18 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0 (op x0 x1)) x0) = x1))
  have e23 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0 x2) x0) = x1 := fun x0 x1 x2 => ((e18 x0 x2 x1) : (op (d1 (op x0 x1) x0 x2) x0) = x1)
  have e24 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 x0)) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h x0))) (fun (h : M) => ⟨(d1 h x0 x2), (e17 x0 h x2)⟩) (d1 (op x0 (op x3 x0)) x0 x2) x3 (e17 x0 (op x0 (op x3 x0)) x2)
  have e25 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 x0)) x0 x2) = x1 := fun x0 x1 x2 => ((e24 x0 x2 x1) : (d1 (op x0 (op x1 x0)) x0 x2) = x1)
  have e30 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x2) x0))) = (d1 x0 x2 (d2 x1 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 x2) x0)))) (e21 x2 x1).symm) : (op x0 (op x1 (op (op x2 x2) x0))) = (op x0 (op (op x2 (d2 x1 x2)) (op (op x2 x2) x0)))).trans ((e9 x0 x2 (d2 x1 x2)) : (op x0 (op (op x2 (d2 x1 x2)) (op (op x2 x2) x0))) = (d1 x0 x2 (d2 x1 x2))))
  have e36 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) (d1 x0 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d1 x0 x1 x0))) (e20 x0 x1).symm) : (d2 (d2 x0 x1) (d1 x0 x1 x0)) = (d2 (op (d1 x0 x1 x0) x1) (d1 x0 x1 x0))).trans ((e22 (d1 x0 x1 x0) x1) : (d2 (op (d1 x0 x1 x0) x1) (d1 x0 x1 x0)) = x1))
  have e41 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 x0) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 x0) x1 x2))) (e23 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 x0) x1 x2)) = (d2 (op (d1 (op x1 x0) x1 x2) x1) (d1 (op x1 x0) x1 x2))).trans ((e22 (d1 (op x1 x0) x1 x2) x1) : (d2 (op (d1 (op x1 x0) x1 x2) x1) (d1 (op x1 x0) x1 x2)) = x1))
  have e45 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e17 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op x1 (op (d1 x0 x1 x3) x1)) x1 x2)).trans ((e25 x1 (d1 x0 x1 x3) x2) : (d1 (op x1 (op (d1 x0 x1 x3) x1)) x1 x2) = (d1 x0 x1 x3)))
  have e71 : ∀ (x0 x2 x3 : M), (d1 (op (d2 x0 x3) x0) (d2 x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op h x0) h x2), (e41 x0 h x2)⟩) (d1 (op (d2 x0 x3) x0) (d2 x0 x3) x2) x3 (e41 x0 (d2 x0 x3) x2)
  obtain ⟨d3, e72⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op x0 x1) x0 x0) := ⟨fun x0 x1 => (d1 (op x0 x1) x0 x0), fun x0 x1 => rfl⟩
  have e73 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0 x0) = (d3 x0 x1) := fun x0 x1 => ((e72 x0 x1).symm : (d1 (op x0 x1) x0 x0) = (d3 x0 x1))
  have e74 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e72 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op x1 x0) x1 x1))).trans ((e41 x0 x1 x1) : (d2 x0 (d1 (op x1 x0) x1 x1)) = x1))
  have e75 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e72 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1))).trans ((e71 x0 (d2 x0 x1) x1) : (d1 (op (d2 x0 x1) x0) (d2 x0 x1) (d2 x0 x1)) = x1))
  have e80 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e74 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e21 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e84 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((e75 (d2 x0 x1) (d1 x0 x1 x0)).symm : (d1 x0 x1 x0) = (d3 (d2 (d2 x0 x1) (d1 x0 x1 x0)) (d2 x0 x1))).trans ((congrArg (fun (h : M) => (d3 h (d2 x0 x1))) (e36 x0 x1)) : (d3 (d2 (d2 x0 x1) (d1 x0 x1 x0)) (d2 x0 x1)) = (d3 x1 (d2 x0 x1))))
  have e87 : ∀ (x0 x1 : M), (d3 x0 (d2 x1 x0)) = (d1 x1 x0 x0) := fun x0 x1 => (((e73 x0 (d2 x1 x0)).symm : (d3 x0 (d2 x1 x0)) = (d1 (op x0 (d2 x1 x0)) x0 x0)).trans ((congrArg (fun (h : M) => (d1 h x0 x0)) (e21 x0 x1)) : (d1 (op x0 (d2 x1 x0)) x0 x0) = (d1 x1 x0 x0)))
  have e104 : ∀ (x0 x1 : M), (d1 x0 x1 x0) = (d1 x0 x1 x1) := fun x0 x1 => (((e84 x0 x1) : (d1 x0 x1 x0) = (d3 x1 (d2 x0 x1))).trans ((e87 x1 x0) : (d3 x1 (d2 x0 x1)) = (d1 x0 x1 x1)))
  have e105 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((e104 x0 x1).symm : (d1 x0 x1 x1) = (d1 x0 x1 x0)).trans ((e45 x0 x1 x0 x2) : (d1 x0 x1 x0) = (d1 x0 x1 x2)))
  have e197 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op (op x2 x2) x0))) = (d1 x0 x2 x2) := fun x0 x1 x2 => (((e30 x0 x1 x2) : (op x0 (op x1 (op (op x2 x2) x0))) = (d1 x0 x2 (d2 x1 x2))).trans ((e105 x0 x2 (d2 x1 x2)).symm : (d1 x0 x2 (d2 x1 x2)) = (d1 x0 x2 x2)))
  have e204 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x0 x2 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e80 (op (op x2 x2) x0) x1).symm) : (op x0 x1) = (op x0 (op (d3 (op (op x2 x2) x0) x1) (op (op x2 x2) x0)))).trans ((e197 x0 (d3 (op (op x2 x2) x0) x1) x2) : (op x0 (op (d3 (op (op x2 x2) x0) x1) (op (op x2 x2) x0))) = (d1 x0 x2 x2)))
  have e217 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x1) = x2 := fun x0 x1 x2 => (((e204 x0 (d2 x2 x0) x1).symm : (d1 x0 x1 x1) = (op x0 (d2 x2 x0))).trans ((e21 x0 x2) : (op x0 (d2 x2 x0)) = x2))
  intro ua ub
  exact (e217 ua ua ua).symm.trans (e217 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x1 x2) (op (op x1 x1) x0))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
