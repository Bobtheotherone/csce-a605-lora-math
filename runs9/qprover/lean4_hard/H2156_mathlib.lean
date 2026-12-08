import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op x0 (op (op (op x2 x0) x0) (op x3 x3))) x3))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op x0 (op (op (op x2 x0) x0) (op x3 x3))) x3)) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (op x1 (op (op (op x2 x1) x1) (op x3 x3))) x3)) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op x0 x0) (op (op x1 (op (op (op x2 x1) x1) (op x3 x3))) x3)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op x0 (op (op (op x1 x0) x0) (op x2 x2))) := ⟨fun x0 x1 x2 => (op x0 (op (op (op x1 x0) x0) (op x2 x2))), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x1 x0) x0) (op x2 x2))) = (d1 x0 x1 x2) := fun x0 x1 x2 => ((e8 x0 x1 x2).symm : (op x0 (op (op (op x1 x0) x0) (op x2 x2))) = (d1 x0 x1 x2))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x0) (op (d1 x1 x2 x3) x3)) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 x0) (op h x3))) (e9 x1 x2 x3).symm) : (op (op x0 x0) (op (d1 x1 x2 x3) x3)) = (op (op x0 x0) (op (op x1 (op (op (op x2 x1) x1) (op x3 x3))) x3))).trans ((e4 x0 x1 x2 x3) : (op (op x0 x0) (op (op x1 (op (op (op x2 x1) x1) (op x3 x3))) x3)) = x1))
  have e16 : ∀ (x0 x2 x3 x4 : M), (op (d1 (op (op x0 x0) x4) x2 x3) x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(op (d1 h x2 x3) x3), (e15 x0 h x2 x3)⟩) (op (d1 (op (op x0 x0) x4) x2 x3) x3) x4 (e15 x0 (op (op x0 x0) x4) x2 x3)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (op (d1 x0 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0 x0) x0), fun x0 => rfl⟩
  have e18 : ∀ (x0 : M), (op (d1 x0 x0 x0) x0) = (d2 x0) := fun x0 => ((e17 x0).symm : (op (d1 x0 x0 x0) x0) = (d2 x0))
  have e19 : ∀ (x0 x1 : M), (op (op x0 x0) (d2 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e17 x1)) : (op (op x0 x0) (d2 x1)) = (op (op x0 x0) (op (d1 x1 x1 x1) x1))).trans ((e15 x0 x1 x1 x1) : (op (op x0 x0) (op (d1 x1 x1 x1) x1)) = x1))
  have e21 : ∀ (x0 x1 x2 x3 : M), (op (d1 (op (op x0 x0) x1) x2 x3) x3) = x1 := fun x0 x1 x2 x3 => ((e16 x0 x2 x3 x1) : (op (d1 (op (op x0 x0) x1) x2 x3) x3) = x1)
  have e22 : ∀ (x0 x2 x3 x4 : M), (d1 (op (op x0 x0) (op x4 x3)) x2 x3) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op (op x0 x0) (op h x3))) (fun (h : M) => ⟨(d1 h x2 x3), (e15 x0 h x2 x3)⟩) (d1 (op (op x0 x0) (op x4 x3)) x2 x3) x4 (e15 x0 (op (op x0 x0) (op x4 x3)) x2 x3)
  have e23 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 x0) (op x1 x2)) x3 x2) = x1 := fun x0 x1 x2 x3 => ((e22 x0 x3 x2 x1) : (d1 (op (op x0 x0) (op x1 x2)) x3 x2) = x1)
  obtain ⟨d3, e31⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e32 : ∀ (x0 : M), (op (op x0 x0) x0) = (d3 x0) := fun x0 => ((e31 x0).symm : (op (op x0 x0) x0) = (d3 x0))
  have e43 : ∀ (x0 x1 x2 : M), (d3 (op (d1 x0 x1 x2) x2)) = x0 := fun x0 x1 x2 => (((e32 (op (d1 x0 x1 x2) x2)).symm : (d3 (op (d1 x0 x1 x2) x2)) = (op (op (op (d1 x0 x1 x2) x2) (op (d1 x0 x1 x2) x2)) (op (d1 x0 x1 x2) x2))).trans ((e15 (op (d1 x0 x1 x2) x2) x0 x1 x2) : (op (op (op (d1 x0 x1 x2) x2) (op (d1 x0 x1 x2) x2)) (op (d1 x0 x1 x2) x2)) = x0))
  obtain ⟨d4, e46⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e47 : ∀ (x0 : M), (d3 x0) = (d4 x0) := fun x0 => (((e32 x0).symm : (d3 x0) = (op (op x0 x0) x0)).trans ((e46 x0).symm : (op (op x0 x0) x0) = (d4 x0)))
  have e48 : ∀ (x0 x1 x2 : M), (op (d1 (d4 x0) x1 x2) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (d1 h x1 x2) x2)) (e46 x0)) : (op (d1 (d4 x0) x1 x2) x2) = (op (d1 (op (op x0 x0) x0) x1 x2) x2)).trans ((e21 x0 x0 x1 x2) : (op (d1 (op (op x0 x0) x0) x1 x2) x2) = x0))
  have e54 : ∀ (x1 x2 x3 : M), (d1 (d4 (op x3 x2)) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(d1 (d4 h) x1 x2), (e48 h x1 x2)⟩) (d1 (d4 (op x3 x2)) x1 x2) x3 (e48 (op x3 x2) x1 x2)
  have e55 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1)) x2 x1) = x0 := fun x0 x1 x2 => ((e54 x2 x1 x0) : (d1 (d4 (op x0 x1)) x2 x1) = x0)
  obtain ⟨d5, e61⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op (d1 x0 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0 x0) x0), fun x0 => rfl⟩
  have e62 : ∀ (x0 : M), (d2 x0) = (d5 x0) := fun x0 => (((e18 x0).symm : (d2 x0) = (op (d1 x0 x0 x0) x0)).trans ((e61 x0).symm : (op (d1 x0 x0 x0) x0) = (d5 x0)))
  have e73 : ∀ (x0 x1 : M), (d1 (d4 (d4 x0)) x1 x0) = (op x0 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 (d4 h) x1 x0)) (e47 x0).symm) : (d1 (d4 (d4 x0)) x1 x0) = (d1 (d4 (d3 x0)) x1 x0)).trans ((congrArg (fun (h : M) => (d1 (d4 h) x1 x0)) (e32 x0).symm) : (d1 (d4 (d3 x0)) x1 x0) = (d1 (d4 (op (op x0 x0) x0)) x1 x0))).trans ((e55 (op x0 x0) x0 x1) : (d1 (d4 (op (op x0 x0) x0)) x1 x0) = (op x0 x0)))
  have e78 : ∀ (x0 x1 : M), (op (op x0 x0) (d5 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e62 x1).symm) : (op (op x0 x0) (d5 x1)) = (op (op x0 x0) (d2 x1))).trans ((e19 x0 x1) : (op (op x0 x0) (d2 x1)) = x1))
  have e79 : ∀ (x0 x2 : M), (d5 (op (op x0 x0) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op x0 x0) h)) (fun (h : M) => ⟨(d5 h), (e78 x0 h)⟩) (d5 (op (op x0 x0) x2)) x2 (e78 x0 (op (op x0 x0) x2))
  have e80 : ∀ (x0 x1 : M), (d5 (op (op x0 x0) x1)) = x1 := fun x0 x1 => ((e79 x0 x1) : (d5 (op (op x0 x0) x1)) = x1)
  have e83 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (d4 x1) x2 (d5 x1)) := fun x0 x1 x2 => (((e55 (op x0 x0) (d5 x1) x2).symm : (op x0 x0) = (d1 (d4 (op (op x0 x0) (d5 x1))) x2 (d5 x1))).trans ((congrArg (fun (h : M) => (d1 (d4 h) x2 (d5 x1))) (e78 x0 x1)) : (d1 (d4 (op (op x0 x0) (d5 x1))) x2 (d5 x1)) = (d1 (d4 x1) x2 (d5 x1))))
  obtain ⟨d6, e85⟩ : ∃ d6 : M → M, ∀ (x0 : M), (d6 x0) = (op (op x0 x0) x0) := ⟨fun x0 => (op (op x0 x0) x0), fun x0 => rfl⟩
  have e86 : ∀ (x0 : M), (d4 x0) = (d6 x0) := fun x0 => ((((e47 x0).symm : (d4 x0) = (d3 x0)).trans ((e32 x0).symm : (d3 x0) = (op (op x0 x0) x0))).trans ((e85 x0).symm : (op (op x0 x0) x0) = (d6 x0)))
  have e87 : ∀ (x0 : M), (d5 (d6 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d5 h)) (e85 x0)) : (d5 (d6 x0)) = (d5 (op (op x0 x0) x0))).trans ((e80 x0 x0) : (d5 (op (op x0 x0) x0)) = x0))
  have e91 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = (d6 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 x0) h)) (e87 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (d5 (d6 x1)))).trans ((e78 x0 (d6 x1)) : (op (op x0 x0) (d5 (d6 x1))) = (d6 x1)))
  have e97 : ∀ (x0 x1 x2 : M), (d1 (d6 (op x0 x1)) x2 x1) = x0 := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d1 h x2 x1)) (e86 (op x0 x1)).symm) : (d1 (d6 (op x0 x1)) x2 x1) = (d1 (d4 (op x0 x1)) x2 x1)).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e47 (op x0 x1)).symm) : (d1 (d4 (op x0 x1)) x2 x1) = (d1 (d3 (op x0 x1)) x2 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 x1)) (e32 (op x0 x1)).symm) : (d1 (d3 (op x0 x1)) x2 x1) = (d1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x2 x1))).trans ((e23 (op x0 x1) x0 x1 x2) : (d1 (op (op (op x0 x1) (op x0 x1)) (op x0 x1)) x2 x1) = x0))
  have e106 : ∀ (x0 x1 x2 : M), (d6 (op (d1 x0 x1 x2) x2)) = x0 := fun x0 x1 x2 => ((((e86 (op (d1 x0 x1 x2) x2)).symm : (d6 (op (d1 x0 x1 x2) x2)) = (d4 (op (d1 x0 x1 x2) x2))).trans ((e47 (op (d1 x0 x1 x2) x2)).symm : (d4 (op (d1 x0 x1 x2) x2)) = (d3 (op (d1 x0 x1 x2) x2)))).trans ((e43 x0 x1 x2) : (d3 (op (d1 x0 x1 x2) x2)) = x0))
  have e107 : ∀ (x1 x2 x3 : M), (op (d1 (d6 x3) x1 x2) x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d6 h)) (fun (h : M) => ⟨(op (d1 h x1 x2) x2), (e106 h x1 x2)⟩) (op (d1 (d6 x3) x1 x2) x2) x3 (e106 (d6 x3) x1 x2)
  obtain ⟨d7, e108⟩ : ∃ d7 : M → M, ∀ (x0 : M), (d7 x0) = (op (d1 x0 x0 x0) x0) := ⟨fun x0 => (op (d1 x0 x0 x0) x0), fun x0 => rfl⟩
  have e109 : ∀ (x0 : M), (d5 x0) = (d7 x0) := fun x0 => ((((e62 x0).symm : (d5 x0) = (d2 x0)).trans ((e18 x0).symm : (d2 x0) = (op (d1 x0 x0 x0) x0))).trans ((e108 x0).symm : (op (d1 x0 x0 x0) x0) = (d7 x0)))
  have e111 : ∀ (x0 : M), (d7 (d6 x0)) = x0 := fun x0 => (((e108 (d6 x0)) : (d7 (d6 x0)) = (op (d1 (d6 x0) (d6 x0) (d6 x0)) (d6 x0))).trans ((e107 (d6 x0) (d6 x0) x0) : (op (d1 (d6 x0) (d6 x0) (d6 x0)) (d6 x0)) = x0))
  have e136 : ∀ (x0 x1 : M), (d1 (d6 (d6 x0)) x1 x0) = (op x0 x0) := fun x0 x1 => ((((congrArg (fun (h : M) => (d1 h x1 x0)) (e86 (d6 x0)).symm) : (d1 (d6 (d6 x0)) x1 x0) = (d1 (d4 (d6 x0)) x1 x0)).trans ((congrArg (fun (h : M) => (d1 (d4 h) x1 x0)) (e86 x0).symm) : (d1 (d4 (d6 x0)) x1 x0) = (d1 (d4 (d4 x0)) x1 x0))).trans ((e73 x0 x1) : (d1 (d4 (d4 x0)) x1 x0) = (op x0 x0)))
  have e138 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 (d6 x1) x2 (d7 x1)) := fun x0 x1 x2 => ((((e83 x0 x1 x2) : (op x0 x0) = (d1 (d4 x1) x2 (d5 x1))).trans ((congrArg (fun (h : M) => (d1 h x2 (d5 x1))) (e86 x1)) : (d1 (d4 x1) x2 (d5 x1)) = (d1 (d6 x1) x2 (d5 x1)))).trans ((congrArg (fun (h : M) => (d1 (d6 x1) x2 h)) (e109 x1)) : (d1 (d6 x1) x2 (d5 x1)) = (d1 (d6 x1) x2 (d7 x1))))
  have e144 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => ((((e136 x0 x0).symm : (op x0 x0) = (d1 (d6 (d6 x0)) x0 x0)).trans ((congrArg (fun (h : M) => (d1 (d6 (d6 x0)) x0 h)) (e111 x0).symm) : (d1 (d6 (d6 x0)) x0 x0) = (d1 (d6 (d6 x0)) x0 (d7 (d6 x0))))).trans ((e138 x1 (d6 x0) x0).symm : (d1 (d6 (d6 x0)) x0 (d7 (d6 x0))) = (op x1 x1)))
  have e148 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => ((((e9 x0 x1 x2).symm : (d1 x0 x1 x2) = (op x0 (op (op (op x1 x0) x0) (op x2 x2)))).trans ((congrArg (fun (h : M) => (op x0 (op (op (op x1 x0) x0) h))) (e144 x3 x2).symm) : (op x0 (op (op (op x1 x0) x0) (op x2 x2))) = (op x0 (op (op (op x1 x0) x0) (op x3 x3))))).trans ((e9 x0 x1 x3) : (op x0 (op (op (op x1 x0) x0) (op x3 x3))) = (d1 x0 x1 x3)))
  have e149 : ∀ (x0 x1 : M), (op x0 x0) = (d6 (op x1 x1)) := fun x0 x1 => (((e144 (op x1 x1) x0).symm : (op x0 x0) = (op (op x1 x1) (op x1 x1))).trans ((e91 x1 (op x1 x1)) : (op (op x1 x1) (op x1 x1)) = (d6 (op x1 x1))))
  have e156 : ∀ (x0 x1 x2 : M), (d1 (op x0 x0) x1 x2) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e149 x0 x2)) : (d1 (op x0 x0) x1 x2) = (d1 (d6 (op x2 x2)) x1 x2)).trans ((e97 x2 x2 x1) : (d1 (d6 (op x2 x2)) x1 x2) = x2))
  have e181 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e156 x0 x0 x0).symm : x0 = (d1 (op x0 x0) x0 x0)).trans ((e148 (op x0 x0) x0 x0 x1) : (d1 (op x0 x0) x0 x0) = (d1 (op x0 x0) x0 x1))).trans ((e156 x0 x0 x1) : (d1 (op x0 x0) x0 x1) = x1))
  intro ua ub
  exact (e181 ua ua).symm.trans (e181 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 x1) (op (op x0 (op (op (op x2 x0) x0) (op x3 x3))) x3))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
