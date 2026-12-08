import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x1 x2) (op x0 x0)) (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x1 x2) (op x0 x0)) (op x3 x1))))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op (op x0 x2) (op x1 x1)) (op x3 x0))))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x1 (op x0 (op (op (op x0 x2) (op x1 x1)) (op x3 x0))))) = x1)
  have e7 : ∀ (x0 x2 x3 x4 : M), (op (op x0 x4) (op x0 (op (op (op x0 x2) (op (op x0 x4) (op x0 x4))) (op x3 x0)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 (op (op (op x0 x2) (op h h)) (op x3 x0)))), (e4 x0 h x2 x3)⟩) (op (op x0 x4) (op x0 (op (op (op x0 x2) (op (op x0 x4) (op x0 x4))) (op x3 x0)))) x4 (e4 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op (op x1 x0) (op x0 x0)) (op x0 x1)))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op (op x1 x0) (op x0 x0)) (op x0 x1)))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op x0 (op (op (op x0 x1) (op x1 x1)) (op x1 x0)))))).trans ((e4 x0 x1 x1 x1) : (op x0 (op x1 (op x0 (op (op (op x0 x1) (op x1 x1)) (op x1 x0))))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op x0 (op (op (op x0 (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x0))))).trans ((e7 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 x1) (op x0 (op (op (op x0 (op x0 x1)) (op (op x0 x1) (op x0 x1))) (op (op x0 x1) x0)))) = x1))
  have e13 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x0 (op (op x2 (op x1 x1)) (op x3 x0))))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 (op x0 (op (op h (op x1 x1)) (op x3 x0)))))) (e4 x0 x2 x0 x0).symm) : (op x0 (op x1 (op x0 (op (op x2 (op x1 x1)) (op x3 x0))))) = (op x0 (op x1 (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) (op x2 x2)) (op x0 x0))))) (op x1 x1)) (op x3 x0)))))).trans ((e4 x0 x1 (op x2 (op x0 (op (op (op x0 x0) (op x2 x2)) (op x0 x0)))) x3) : (op x0 (op x1 (op x0 (op (op (op x0 (op x2 (op x0 (op (op (op x0 x0) (op x2 x2)) (op x0 x0))))) (op x1 x1)) (op x3 x0))))) = x1))
  have e25 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op (op x2 (op x0 x0)) (op x3 x1)))) = (d1 x0 x1) := fun x0 x1 x2 x3 => (((e11 x1 (op x0 (op x1 (op (op x2 (op x0 x0)) (op x3 x1))))).symm : (op x0 (op x1 (op (op x2 (op x0 x0)) (op x3 x1)))) = (d1 (op x1 (op x0 (op x1 (op (op x2 (op x0 x0)) (op x3 x1))))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e13 x1 x0 x2 x3)) : (d1 (op x1 (op x0 (op x1 (op (op x2 (op x0 x0)) (op x3 x1))))) x1) = (d1 x0 x1)))
  have e37 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x1 (op x2 x2)) (op x3 x0))) = (d1 (d1 x2 x0) x2) := fun x0 x1 x2 x3 => (((e11 x2 (op x0 (op (op x1 (op x2 x2)) (op x3 x0)))).symm : (op x0 (op (op x1 (op x2 x2)) (op x3 x0))) = (d1 (op x2 (op x0 (op (op x1 (op x2 x2)) (op x3 x0)))) x2)).trans ((congrArg (fun (h : M) => (d1 h x2)) (e25 x2 x0 x1 x3)) : (d1 (op x2 (op x0 (op (op x1 (op x2 x2)) (op x3 x0)))) x2) = (d1 (d1 x2 x0) x2)))
  have e41 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (d1 x0 x1) x0) x1) = (op (op x2 (op x0 x0)) (op x3 x1)) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1)) (e37 x1 x2 x0 x3).symm) : (d1 (d1 (d1 x0 x1) x0) x1) = (d1 (op x1 (op (op x2 (op x0 x0)) (op x3 x1))) x1)).trans ((e11 x1 (op (op x2 (op x0 x0)) (op x3 x1))) : (d1 (op x1 (op (op x2 (op x0 x0)) (op x3 x1))) x1) = (op (op x2 (op x0 x0)) (op x3 x1))))
  have e47 : ∀ (x0 x1 x2 x3 : M), (op x0 x1) = (d1 (d1 (d1 (d1 x2 x1) x2) x1) (op x3 (op x2 x2))) := fun x0 x1 x2 x3 => (((e11 (op x3 (op x2 x2)) (op x0 x1)).symm : (op x0 x1) = (d1 (op (op x3 (op x2 x2)) (op x0 x1)) (op x3 (op x2 x2)))).trans ((congrArg (fun (h : M) => (d1 h (op x3 (op x2 x2)))) (e41 x2 x1 x3 x0).symm) : (d1 (op (op x3 (op x2 x2)) (op x0 x1)) (op x3 (op x2 x2))) = (d1 (d1 (d1 (d1 x2 x1) x2) x1) (op x3 (op x2 x2)))))
  have e59 : ∀ (x0 x1 x2 x3 : M), (d1 (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 (op x0 x0))) x3) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x3)) (e47 x3 x1 x0 x2).symm) : (d1 (d1 (d1 (d1 (d1 x0 x1) x0) x1) (op x2 (op x0 x0))) x3) = (d1 (op x3 x1) x3)).trans ((e11 x3 x1) : (d1 (op x3 x1) x3) = x1))
  have e74 : ∀ (x0 x2 x3 x4 : M), (d1 (d1 (d1 (d1 x0 (d1 x4 x3)) x0) (d1 x4 x3)) (op x2 (op x0 x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (d1 h x3)) (fun (h : M) => ⟨(d1 (d1 (d1 (d1 x0 h) x0) h) (op x2 (op x0 x0))), (e59 x0 h x2 x3)⟩) (d1 (d1 (d1 (d1 x0 (d1 x4 x3)) x0) (d1 x4 x3)) (op x2 (op x0 x0))) x4 (e59 x0 (d1 x4 x3) x2 x3)
  obtain ⟨d2, e75⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) := ⟨fun x0 => (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))), fun x0 => rfl⟩
  have e76 : ∀ (x0 : M), (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) = (d2 x0) := fun x0 => ((e75 x0).symm : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) = (d2 x0))
  have e77 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e75 x0)) : (d1 (d2 x0) x1) = (d1 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) x1)).trans ((e59 x0 x0 x0 x1) : (d1 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) x1) = x0))
  have e78 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = x0 := fun x0 x1 => (((e75 (d1 x0 x1)) : (d2 (d1 x0 x1)) = (d1 (d1 (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) (op (d1 x0 x1) (op (d1 x0 x1) (d1 x0 x1))))).trans ((e74 (d1 x0 x1) (d1 x0 x1) x1 x0) : (d1 (d1 (d1 (d1 (d1 x0 x1) (d1 x0 x1)) (d1 x0 x1)) (d1 x0 x1)) (op (d1 x0 x1) (op (d1 x0 x1) (d1 x0 x1)))) = x0))
  have e95 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e77 x1 x0).symm) : (op x0 x1) = (op x0 (d1 (d2 x1) x0))).trans ((e10 x0 (d2 x1)) : (op x0 (d1 (d2 x1) x0)) = (d2 x1)))
  have e101 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1)) = (d1 (d1 (d1 x2 x1) x2) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h)) (e47 x0 x1 x2 x0)) : (d2 (op x0 x1)) = (d2 (d1 (d1 (d1 (d1 x2 x1) x2) x1) (op x0 (op x2 x2))))).trans ((e78 (d1 (d1 (d1 x2 x1) x2) x1) (op x0 (op x2 x2))) : (d2 (d1 (d1 (d1 (d1 x2 x1) x2) x1) (op x0 (op x2 x2)))) = (d1 (d1 (d1 x2 x1) x2) x1)))
  have e104 : ∀ (x0 : M), (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))) = (d2 x0) := fun x0 => ((((congrArg (fun (h : M) => (d1 (d1 (d1 (d1 x0 x0) x0) x0) h)) (e95 x0 (d2 x0)).symm) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (d2 x0)))).trans ((congrArg (fun (h : M) => (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 h))) (e95 x0 x0).symm) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (d2 x0))) = (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))))).trans ((e76 x0) : (d1 (d1 (d1 (d1 x0 x0) x0) x0) (op x0 (op x0 x0))) = (d2 x0)))
  have e107 : ∀ (x0 : M), (d1 (d1 (d1 x0 x0) x0) x0) = (d2 (d2 x0)) := fun x0 => (((e78 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))).symm : (d1 (d1 (d1 x0 x0) x0) x0) = (d2 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0))))).trans ((congrArg (fun (h : M) => (d2 h)) (e104 x0)) : (d2 (d1 (d1 (d1 (d1 x0 x0) x0) x0) (d2 (d2 x0)))) = (d2 (d2 x0))))
  have e113 : ∀ (x0 : M), (d1 (d1 x0 x0) x0) = (d2 (d2 (d2 x0))) := fun x0 => (((e78 (d1 (d1 x0 x0) x0) x0).symm : (d1 (d1 x0 x0) x0) = (d2 (d1 (d1 (d1 x0 x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h)) (e107 x0)) : (d2 (d1 (d1 (d1 x0 x0) x0) x0)) = (d2 (d2 (d2 x0)))))
  have e118 : ∀ (x0 : M), (d1 x0 x0) = (d2 (d2 (d2 (d2 x0)))) := fun x0 => (((e78 (d1 x0 x0) x0).symm : (d1 x0 x0) = (d2 (d1 (d1 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d2 h)) (e113 x0)) : (d2 (d1 (d1 x0 x0) x0)) = (d2 (d2 (d2 (d2 x0))))))
  have e121 : ∀ (x0 : M), (d2 (d2 (d2 (d2 (d2 x0))))) = x0 := fun x0 => (((e118 (d2 x0)).symm : (d2 (d2 (d2 (d2 (d2 x0))))) = (d1 (d2 x0) (d2 x0))).trans ((e77 x0 (d2 x0)) : (d1 (d2 x0) (d2 x0)) = x0))
  have e123 : ∀ (x1 : M), (d2 (d2 (d2 (d2 (d2 x1))))) = x1 := by
    intro x1
    exact hfin (fun (h : M) => (d2 h)) (fun (h : M) => ⟨(d2 (d2 (d2 (d2 h)))), (e121 h)⟩) (d2 (d2 (d2 (d2 (d2 x1))))) x1 (e121 (d2 x1))
  obtain ⟨d3, e124⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d2 (d2 (d2 x0)))) := ⟨fun x0 => (d2 (d2 (d2 (d2 x0)))), fun x0 => rfl⟩
  have e125 : ∀ (x0 : M), (d2 (d2 (d2 (d2 x0)))) = (d3 x0) := fun x0 => ((e124 x0).symm : (d2 (d2 (d2 (d2 x0)))) = (d3 x0))
  have e126 : ∀ (x0 : M), (d2 (d3 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h)) (e124 x0)) : (d2 (d3 x0)) = (d2 (d2 (d2 (d2 (d2 x0)))))).trans ((e121 x0) : (d2 (d2 (d2 (d2 (d2 x0))))) = x0))
  have e127 : ∀ (x0 : M), (d3 (d2 x0)) = x0 := fun x0 => (((e124 (d2 x0)) : (d3 (d2 x0)) = (d2 (d2 (d2 (d2 (d2 x0)))))).trans ((e123 x0) : (d2 (d2 (d2 (d2 (d2 x0))))) = x0))
  have e129 : ∀ (x0 x1 : M), (d1 x0 x1) = (d3 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e126 x0).symm) : (d1 x0 x1) = (d1 (d2 (d3 x0)) x1)).trans ((e77 (d3 x0) x1) : (d1 (d2 (d3 x0)) x1) = (d3 x0)))
  have e135 : ∀ (x0 : M), (d2 (d2 (d2 x0))) = (d3 (d3 x0)) := fun x0 => (((congrArg (fun (h : M) => (d2 (d2 (d2 h)))) (e126 x0).symm) : (d2 (d2 (d2 x0))) = (d2 (d2 (d2 (d2 (d3 x0)))))).trans ((e125 (d3 x0)) : (d2 (d2 (d2 (d2 (d3 x0))))) = (d3 (d3 x0))))
  have e136 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = (d2 (d2 x0)) := fun x0 => (((e135 (d3 x0)).symm : (d3 (d3 (d3 x0))) = (d2 (d2 (d2 (d3 x0))))).trans ((congrArg (fun (h : M) => (d2 (d2 h))) (e126 x0)) : (d2 (d2 (d2 (d3 x0)))) = (d2 (d2 x0))))
  have e137 : ∀ (x0 x1 : M), (d2 (d2 x0)) = (d2 (d2 x1)) := fun x0 x1 => (((((((congrArg (fun (h : M) => (d2 h)) (e95 x0 x0).symm) : (d2 (d2 x0)) = (d2 (op x0 x0))).trans ((e101 x0 x0 x1) : (d2 (op x0 x0)) = (d1 (d1 (d1 x1 x0) x1) x0))).trans ((congrArg (fun (h : M) => (d1 (d1 h x1) x0)) (e129 x1 x0)) : (d1 (d1 (d1 x1 x0) x1) x0) = (d1 (d1 (d3 x1) x1) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e129 (d3 x1) x1)) : (d1 (d1 (d3 x1) x1) x0) = (d1 (d3 (d3 x1)) x0))).trans ((e129 (d3 (d3 x1)) x0) : (d1 (d3 (d3 x1)) x0) = (d3 (d3 (d3 x1))))).trans ((e136 x1) : (d3 (d3 (d3 x1))) = (d2 (d2 x1))))
  have e139 : ∀ (x0 x1 : M), (d2 x0) = (d2 x1) := fun x0 x1 => ((((e127 (d2 x0)).symm : (d2 x0) = (d3 (d2 (d2 x0)))).trans ((congrArg (fun (h : M) => (d3 h)) (e137 x1 x0).symm) : (d3 (d2 (d2 x0))) = (d3 (d2 (d2 x1))))).trans ((e127 (d2 x1)) : (d3 (d2 (d2 x1))) = (d2 x1)))
  have e144 : ∀ (x0 x1 : M), (d2 x0) = x1 := fun x0 x1 => (((e139 (d3 x1) x0).symm : (d2 x0) = (d2 (d3 x1))).trans ((e126 x1) : (d2 (d3 x1)) = x1))
  intro ua ub
  exact (e144 ua ua).symm.trans (e144 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op x1 (op (op (op x1 x2) (op x0 x0)) (op x3 x1)))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
