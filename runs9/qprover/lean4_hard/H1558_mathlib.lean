import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op (op (op x0 (op (op x1 x3) x2)) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op (op (op x0 (op (op x1 x3) x2)) x0) x1)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (op (op x2 (op (op x0 x3) x1)) x2) x0)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op (op x0 x1) (op (op (op x2 (op (op x0 x3) x1)) x2) x0)) x0) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M → M, ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (op (op x0 (op (op x1 x2) x3)) x0) := ⟨fun x0 x1 x2 x3 => (op (op x0 (op (op x1 x2) x3)) x0), fun x0 x1 x2 x3 => rfl⟩
  have e9 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) x3)) x0) = (d1 x0 x1 x2 x3) := fun x0 x1 x2 x3 => ((e8 x0 x1 x2 x3).symm : (op (op x0 (op (op x1 x2) x3)) x0) = (d1 x0 x1 x2 x3))
  have e17 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (d1 x2 x0 x3 x1) x0)) x0) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op h x0)) x0)) (e9 x2 x0 x3 x1).symm) : (op (op (op x0 x1) (op (d1 x2 x0 x3 x1) x0)) x0) = (op (op (op x0 x1) (op (op (op x2 (op (op x0 x3) x1)) x2) x0)) x0)).trans ((e4 x0 x1 x2 x3) : (op (op (op x0 x1) (op (op (op x2 (op (op x0 x3) x1)) x2) x0)) x0) = x2))
  have e18 : ∀ (x0 x1 x3 x4 : M), (op (op x0 x1) (op (d1 (op x4 x0) x0 x3 x1) x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x1) (op (d1 h x0 x3 x1) x0)), (e17 x0 x1 h x3)⟩) (op (op x0 x1) (op (d1 (op x4 x0) x0 x3 x1) x0)) x4 (e17 x0 x1 (op x4 x0) x3)
  obtain ⟨d2, e19⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x1 x0) (op (d1 x0 x1 x0 x0) x1)) := ⟨fun x0 x1 => (op (op x1 x0) (op (d1 x0 x1 x0 x0) x1)), fun x0 x1 => rfl⟩
  have e21 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e19 x0 x1)) : (op (d2 x0 x1) x1) = (op (op (op x1 x0) (op (d1 x0 x1 x0 x0) x1)) x1)).trans ((e17 x1 x0 x0 x0) : (op (op (op x1 x0) (op (d1 x0 x1 x0 x0) x1)) x1) = x0))
  have e22 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = x0 := fun x0 x1 => (((e19 (op x0 x1) x1) : (d2 (op x0 x1) x1) = (op (op x1 (op x0 x1)) (op (d1 (op x0 x1) x1 (op x0 x1) (op x0 x1)) x1))).trans ((e18 x1 (op x0 x1) (op x0 x1) x0) : (op (op x1 (op x0 x1)) (op (d1 (op x0 x1) x1 (op x0 x1) (op x0 x1)) x1)) = x0))
  have e23 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (d1 (op x2 x0) x0 x3 x1) x0)) = x2 := fun x0 x1 x2 x3 => ((e18 x0 x1 x3 x2) : (op (op x0 x1) (op (d1 (op x2 x0) x0 x3 x1) x0)) = x2)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (d1 x0 x1 x0 x2) x1) := ⟨fun x0 x1 x2 => (op (d1 x0 x1 x0 x2) x1), fun x0 x1 x2 => rfl⟩
  have e26 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x0 x2) x1) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e25 x0 x1 x2).symm : (op (d1 x0 x1 x0 x2) x1) = (d3 x0 x1 x2))
  have e27 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (d3 x2 x0 x1)) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) h) x0)) (e25 x2 x0 x1)) : (op (op (op x0 x1) (d3 x2 x0 x1)) x0) = (op (op (op x0 x1) (op (d1 x2 x0 x2 x1) x0)) x0)).trans ((e17 x0 x1 x2 x2) : (op (op (op x0 x1) (op (d1 x2 x0 x2 x1) x0)) x0) = x2))
  have e44 : ∀ (x0 x1 x3 : M), (op (op x0 x1) (d3 (op x3 x0) x0 x1)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 x1) (d3 h x0 x1)), (e27 x0 x1 h)⟩) (op (op x0 x1) (d3 (op x3 x0) x0 x1)) x3 (e27 x0 x1 (op x3 x0))
  have e45 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d3 (op x2 x0) x0 x1)) = x2 := fun x0 x1 x2 => ((e44 x0 x1 x2) : (op (op x0 x1) (d3 (op x2 x0) x0 x1)) = x2)
  have e53 : ∀ (x0 x1 x2 : M), (op (op x0 (d3 x1 (d2 x0 x2) x2)) (d2 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h (d3 x1 (d2 x0 x2) x2)) (d2 x0 x2))) (e21 x0 x2).symm) : (op (op x0 (d3 x1 (d2 x0 x2) x2)) (d2 x0 x2)) = (op (op (op (d2 x0 x2) x2) (d3 x1 (d2 x0 x2) x2)) (d2 x0 x2))).trans ((e27 (d2 x0 x2) x2 x1) : (op (op (op (d2 x0 x2) x2) (d3 x1 (d2 x0 x2) x2)) (d2 x0 x2)) = x1))
  obtain ⟨d4, e57⟩ : ∃ d4 : M → M → M → M, ∀ (x0 x1 x2 : M), (d4 x0 x1 x2) = (op (op (op x1 x2) x0) x1) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) x1), fun x0 x1 x2 => rfl⟩
  have e58 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x0) = (d4 x2 x0 x1) := fun x0 x1 x2 => ((e57 x2 x0 x1).symm : (op (op (op x0 x1) x2) x0) = (d4 x2 x0 x1))
  have e74 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0 x2) = (d2 (d3 x0 x1 x2) x1) := fun x0 x1 x2 => (((e22 (d1 x0 x1 x0 x2) x1).symm : (d1 x0 x1 x0 x2) = (d2 (op (d1 x0 x1 x0 x2) x1) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e26 x0 x1 x2)) : (d2 (op (d1 x0 x1 x0 x2) x1) x1) = (d2 (d3 x0 x1 x2) x1)))
  have e113 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 x1) (op (d1 x4 x0 x3 x1) x0)) x0) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x1) (op (d1 h x0 x3 x1) x0))) (fun (h : M) => ⟨(op h x0), (e23 x0 x1 h x3)⟩) (op (op (op x0 x1) (op (d1 x4 x0 x3 x1) x0)) x0) x4 (e23 x0 x1 (op (op x0 x1) (op (d1 x4 x0 x3 x1) x0)) x3)
  have e114 : ∀ (x0 x1 x2 x3 : M), (d4 (op (d1 x0 x1 x2 x3) x1) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e58 x1 x3 (op (d1 x0 x1 x2 x3) x1)).symm : (d4 (op (d1 x0 x1 x2 x3) x1) x1 x3) = (op (op (op x1 x3) (op (d1 x0 x1 x2 x3) x1)) x1)).trans ((e113 x1 x3 x2 x0) : (op (op (op x1 x3) (op (d1 x0 x1 x2 x3) x1)) x1) = x0))
  obtain ⟨d5, e137⟩ : ∃ d5 : M → M → M → M, ∀ (x0 x1 x2 : M), (d5 x0 x1 x2) = (op (d1 x0 x1 x0 x2) x1) := ⟨fun x0 x1 x2 => (op (d1 x0 x1 x0 x2) x1), fun x0 x1 x2 => rfl⟩
  have e138 : ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (d5 x0 x1 x2) := fun x0 x1 x2 => (((e26 x0 x1 x2).symm : (d3 x0 x1 x2) = (op (d1 x0 x1 x0 x2) x1)).trans ((e137 x0 x1 x2).symm : (op (d1 x0 x1 x0 x2) x1) = (d5 x0 x1 x2)))
  have e142 : ∀ (x1 x2 x3 x4 : M), (d1 (d4 (op x4 x1) x1 x3) x1 x2 x3) = x4 := by
    intro x1 x2 x3 x4
    exact hfin (fun (h : M) => (d4 (op h x1) x1 x3)) (fun (h : M) => ⟨(d1 h x1 x2 x3), (e114 h x1 x2 x3)⟩) (d1 (d4 (op x4 x1) x1 x3) x1 x2 x3) x4 (e114 (d4 (op x4 x1) x1 x3) x1 x2 x3)
  have e143 : ∀ (x0 x1 x2 x3 : M), (d1 (d4 (op x0 x1) x1 x2) x1 x3 x2) = x0 := fun x0 x1 x2 x3 => ((e142 x1 x3 x2 x0) : (d1 (d4 (op x0 x1) x1 x2) x1 x3 x2) = x0)
  have e160 : ∀ (x0 x1 x2 x3 x4 : M), (d1 x0 x1 x2 x3) = (d1 x0 x1 x4 x3) := fun x0 x1 x2 x3 x4 => (((congrArg (fun (h : M) => (d1 h x1 x2 x3)) (e114 x0 x1 x4 x3).symm) : (d1 x0 x1 x2 x3) = (d1 (d4 (op (d1 x0 x1 x4 x3) x1) x1 x3) x1 x2 x3)).trans ((e143 (d1 x0 x1 x4 x3) x1 x3 x2) : (d1 (d4 (op (d1 x0 x1 x4 x3) x1) x1 x3) x1 x2 x3) = (d1 x0 x1 x4 x3)))
  have e168 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d5 (op x2 x0) x0 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e138 (op x2 x0) x0 x1).symm) : (op (op x0 x1) (d5 (op x2 x0) x0 x1)) = (op (op x0 x1) (d3 (op x2 x0) x0 x1))).trans ((e45 x0 x1 x2) : (op (op x0 x1) (d3 (op x2 x0) x0 x1)) = x2))
  have e177 : ∀ (x0 x1 x2 : M), (d2 x0 (d5 (op x0 x1) x1 x2)) = (op x1 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d5 (op x0 x1) x1 x2))) (e168 x1 x2 x0).symm) : (d2 x0 (d5 (op x0 x1) x1 x2)) = (d2 (op (op x1 x2) (d5 (op x0 x1) x1 x2)) (d5 (op x0 x1) x1 x2))).trans ((e22 (op x1 x2) (d5 (op x0 x1) x1 x2)) : (d2 (op (op x1 x2) (d5 (op x0 x1) x1 x2)) (d5 (op x0 x1) x1 x2)) = (op x1 x2)))
  have e192 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0 x2) = (d2 (d5 x0 x1 x2) x1) := fun x0 x1 x2 => (((e74 x0 x1 x2) : (d1 x0 x1 x0 x2) = (d2 (d3 x0 x1 x2) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e138 x0 x1 x2)) : (d2 (d3 x0 x1 x2) x1) = (d2 (d5 x0 x1 x2) x1)))
  have e193 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2 x3) = (d2 (d5 x0 x1 x3) x1) := fun x0 x1 x2 x3 => (((e160 x0 x1 x0 x3 x2).symm : (d1 x0 x1 x2 x3) = (d1 x0 x1 x0 x3)).trans ((e192 x0 x1 x3) : (d1 x0 x1 x0 x3) = (d2 (d5 x0 x1 x3) x1)))
  have e256 : ∀ (x0 x1 x2 : M), (op (op x0 (d5 x1 (d2 x0 x2) x2)) (d2 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (d2 x0 x2))) (e138 x1 (d2 x0 x2) x2).symm) : (op (op x0 (d5 x1 (d2 x0 x2) x2)) (d2 x0 x2)) = (op (op x0 (d3 x1 (d2 x0 x2) x2)) (d2 x0 x2))).trans ((e53 x0 x1 x2) : (op (op x0 (d3 x1 (d2 x0 x2) x2)) (d2 x0 x2)) = x1))
  have e264 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x0) = (d2 (d5 x0 x2 (d2 x2 x3)) x2) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op x0 h) x0)) (e256 x2 x1 x3).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op x2 (d5 x1 (d2 x2 x3) x3)) (d2 x2 x3))) x0)).trans ((e9 x0 x2 (d5 x1 (d2 x2 x3) x3) (d2 x2 x3)) : (op (op x0 (op (op x2 (d5 x1 (d2 x2 x3) x3)) (d2 x2 x3))) x0) = (d1 x0 x2 (d5 x1 (d2 x2 x3) x3) (d2 x2 x3)))).trans ((e193 x0 x2 (d5 x1 (d2 x2 x3) x3) (d2 x2 x3)) : (d1 x0 x2 (d5 x1 (d2 x2 x3) x3) (d2 x2 x3)) = (d2 (d5 x0 x2 (d2 x2 x3)) x2)))
  have e511 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x0) = (d1 x0 x2 x0 (d2 x2 x3)) := fun x0 x1 x2 x3 => (((e264 x0 x1 x2 x3) : (op (op x0 x1) x0) = (d2 (d5 x0 x2 (d2 x2 x3)) x2)).trans ((e192 x0 x2 (d2 x2 x3)).symm : (d2 (d5 x0 x2 (d2 x2 x3)) x2) = (d1 x0 x2 x0 (d2 x2 x3))))
  have e521 : ∀ (x0 x1 x2 x3 x4 : M), (op (op x0 x1) x0) = (d1 x0 x2 x3 (d2 x2 x4)) := fun x0 x1 x2 x3 x4 => (((e264 x0 x1 x2 x4) : (op (op x0 x1) x0) = (d2 (d5 x0 x2 (d2 x2 x4)) x2)).trans ((e193 x0 x2 x3 (d2 x2 x4)).symm : (d2 (d5 x0 x2 (d2 x2 x4)) x2) = (d1 x0 x2 x3 (d2 x2 x4))))
  have e634 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x0) = (op (op x0 x2) x0) := fun x0 x1 x2 => (((e511 x0 x1 x0 x0) : (op (op x0 x1) x0) = (d1 x0 x0 x0 (d2 x0 x0))).trans ((e521 x0 x2 x0 x0 x0).symm : (d1 x0 x0 x0 (d2 x0 x0)) = (op (op x0 x2) x0)))
  have e643 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e22 (op x0 x1) x0).symm : (op x0 x1) = (d2 (op (op x0 x1) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e634 x0 x2 x1).symm) : (d2 (op (op x0 x1) x0) x0) = (d2 (op (op x0 x2) x0) x0))).trans ((e22 (op x0 x2) x0) : (d2 (op (op x0 x2) x0) x0) = (op x0 x2)))
  have e671 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e643 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) x1)).trans ((e21 x0 x1) : (op (d2 x0 x1) x1) = x0))
  have e703 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x2)) (e177 x3 x0 x1).symm) : (op (op x0 x1) x2) = (op (d2 x3 (d5 (op x3 x0) x0 x1)) x2)).trans ((e671 x3 (d5 (op x3 x0) x0 x1) x2) : (op (d2 x3 (d5 (op x3 x0) x0 x1)) x2) = x3))
  intro ua ub
  exact (e703 ua ua ua ua).symm.trans (e703 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x2) (op (op (op x0 (op (op x1 x3) x2)) x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
