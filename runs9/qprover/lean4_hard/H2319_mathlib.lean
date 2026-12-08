import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) x0) (op (op x2 x0) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) x0) (op (op x2 x0) (op x0 x1)))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op (op (op x0 x1) x1) (op (op x2 x1) (op x1 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op (op x0 x1) x1) (op (op x2 x1) (op x1 x0)))) = x1)
  have e7 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x0 x3)) (op x0 x3)) (op (op x2 (op x0 x3)) (op (op x0 x3) x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op (op x0 h) h) (op (op x2 h) (op h x0))), (e4 x0 h x2)⟩) (op (op (op x0 (op x0 x3)) (op x0 x3)) (op (op x2 (op x0 x3)) (op (op x0 x3) x0))) x3 (e4 x0 (op x0 x3) x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 x0) x0) (op (op x0 x0) (op x0 x1))) := ⟨fun x0 x1 => (op (op (op x1 x0) x0) (op (op x0 x0) (op x0 x1))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op (op x0 x1) x1) (op (op x1 x1) (op x1 x0))) = (d1 x1 x0) := fun x0 x1 => ((e8 x1 x0).symm : (op (op (op x0 x1) x1) (op (op x1 x1) (op x1 x0))) = (d1 x1 x0))
  have e10 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e8 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op (op x0 x1) x1) (op (op x1 x1) (op x1 x0))))).trans ((e4 x0 x1 x1) : (op x0 (op (op (op x0 x1) x1) (op (op x1 x1) (op x1 x0)))) = x1))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e8 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 (op x0 x1)) (op x0 x1)) (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x0)))).trans ((e7 x0 (op x0 x1) x1) : (op (op (op x0 (op x0 x1)) (op x0 x1)) (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) x0))) = x1))
  have e19 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op (op x2 x1) (op x1 x0))) = (d1 x1 x0) := fun x0 x1 x2 => (((e11 x0 (op (op (op x0 x1) x1) (op (op x2 x1) (op x1 x0)))).symm : (op (op (op x0 x1) x1) (op (op x2 x1) (op x1 x0))) = (d1 (op x0 (op (op (op x0 x1) x1) (op (op x2 x1) (op x1 x0)))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e4 x0 x1 x2)) : (d1 (op x0 (op (op (op x0 x1) x1) (op (op x2 x1) (op x1 x0)))) x0) = (d1 x1 x0)))
  have e24 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op (op x1 x0) x0)) = (op (op x0 x0) (op x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op (op x1 x0) x0))) (e9 x1 x0).symm) : (d1 (d1 x0 x1) (op (op x1 x0) x0)) = (d1 (op (op (op x1 x0) x0) (op (op x0 x0) (op x0 x1))) (op (op x1 x0) x0))).trans ((e11 (op (op x1 x0) x0) (op (op x0 x0) (op x0 x1))) : (d1 (op (op (op x1 x0) x0) (op (op x0 x0) (op x0 x1))) (op (op x1 x0) x0)) = (op (op x0 x0) (op x0 x1))))
  have e28 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x1 x2)) = (d1 (d1 x1 x2) (op (op x2 x1) x1)) := fun x0 x1 x2 => (((e11 (op (op x2 x1) x1) (op (op x0 x1) (op x1 x2))).symm : (op (op x0 x1) (op x1 x2)) = (d1 (op (op (op x2 x1) x1) (op (op x0 x1) (op x1 x2))) (op (op x2 x1) x1))).trans ((congrArg (fun (h : M) => (d1 h (op (op x2 x1) x1))) (e19 x2 x1 x0)) : (d1 (op (op (op x2 x1) x1) (op (op x0 x1) (op x1 x2))) (op (op x2 x1) x1)) = (d1 (d1 x1 x2) (op (op x2 x1) x1))))
  have e33 : ∀ (x0 x1 x2 : M), (op (op x0 x0) (op x0 x1)) = (op (op x2 x0) (op x0 x1)) := fun x0 x1 x2 => (((e24 x0 x1).symm : (op (op x0 x0) (op x0 x1)) = (d1 (d1 x0 x1) (op (op x1 x0) x0))).trans ((e28 x2 x0 x1).symm : (d1 (d1 x0 x1) (op (op x1 x0) x0)) = (op (op x2 x0) (op x0 x1))))
  have e34 : ∀ (x0 x1 x2 : M), (op (op x0 x0) x1) = (op (op x2 x0) x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 x0) h)) (e10 x0 x1).symm) : (op (op x0 x0) x1) = (op (op x0 x0) (op x0 (d1 x1 x0)))).trans ((e33 x0 (d1 x1 x0) x2) : (op (op x0 x0) (op x0 (d1 x1 x0))) = (op (op x2 x0) (op x0 (d1 x1 x0))))).trans ((congrArg (fun (h : M) => (op (op x2 x0) h)) (e10 x0 x1)) : (op (op x2 x0) (op x0 (d1 x1 x0))) = (op (op x2 x0) x1)))
  have e52 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 (op x1 x1))) = x2 := fun x0 x1 x2 => (((e34 x1 (d1 x2 (op x1 x1)) x0).symm : (op (op x0 x1) (d1 x2 (op x1 x1))) = (op (op x1 x1) (d1 x2 (op x1 x1)))).trans ((e10 (op x1 x1) x2) : (op (op x1 x1) (d1 x2 (op x1 x1))) = x2))
  have e54 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x2) (op x1 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e34 x1 x2 x0).symm) : (d1 (op (op x0 x1) x2) (op x1 x1)) = (d1 (op (op x1 x1) x2) (op x1 x1))).trans ((e11 (op x1 x1) x2) : (d1 (op (op x1 x1) x2) (op x1 x1)) = x2))
  have e86 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x1)) = (d1 x0 (op x2 x1)) := fun x0 x1 x2 => (((e11 (op x2 x1) (d1 x0 (op x1 x1))).symm : (d1 x0 (op x1 x1)) = (d1 (op (op x2 x1) (d1 x0 (op x1 x1))) (op x2 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x2 x1))) (e52 x2 x1 x0)) : (d1 (op (op x2 x1) (d1 x0 (op x1 x1))) (op x2 x1)) = (d1 x0 (op x2 x1))))
  have e115 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x1 x2)) = (d1 (d1 x1 x2) (op x1 x1)) := fun x0 x1 x2 => (((e54 (op x2 x1) x1 (op (op x0 x1) (op x1 x2))).symm : (op (op x0 x1) (op x1 x2)) = (d1 (op (op (op x2 x1) x1) (op (op x0 x1) (op x1 x2))) (op x1 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x1))) (e19 x2 x1 x0)) : (d1 (op (op (op x2 x1) x1) (op (op x0 x1) (op x1 x2))) (op x1 x1)) = (d1 (d1 x1 x2) (op x1 x1))))
  have e732 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 x0 x1) (op x0 x0)) (op x2 x0)) = (op x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x2 x0))) (e115 x2 x0 x1).symm) : (d1 (d1 (d1 x0 x1) (op x0 x0)) (op x2 x0)) = (d1 (op (op x2 x0) (op x0 x1)) (op x2 x0))).trans ((e11 (op x2 x0) (op x0 x1)) : (d1 (op (op x2 x0) (op x0 x1)) (op x2 x0)) = (op x0 x1)))
  have e7127 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x1)) = (op x0 (op x2 x1)) := fun x0 x1 x2 => ((((e732 x0 (op x1 x1) x0).symm : (op x0 (op x1 x1)) = (d1 (d1 (d1 x0 (op x1 x1)) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 (d1 h (op x0 x0)) (op x0 x0))) (e86 x0 x1 x2)) : (d1 (d1 (d1 x0 (op x1 x1)) (op x0 x0)) (op x0 x0)) = (d1 (d1 (d1 x0 (op x2 x1)) (op x0 x0)) (op x0 x0)))).trans ((e732 x0 (op x2 x1) x0) : (d1 (d1 (d1 x0 (op x2 x1)) (op x0 x0)) (op x0 x0)) = (op x0 (op x2 x1))))
  have e7260 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => ((((e11 x0 (op x0 x0)).symm : (op x0 x0) = (d1 (op x0 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e7127 x0 x0 x1)) : (d1 (op x0 (op x0 x0)) x0) = (d1 (op x0 (op x1 x0)) x0))).trans ((e11 x0 (op x1 x0)) : (d1 (op x0 (op x1 x0)) x0) = (op x1 x0)))
  have e7629 : ∀ (x0 x1 : M), (d1 (op x0 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e7260 x0 x1)) : (d1 (op x0 x0) x1) = (d1 (op x1 x0) x1)).trans ((e11 x1 x0) : (d1 (op x1 x0) x1) = x0))
  have e7792 : ∀ (x1 x2 : M), (op (d1 x2 x1) (d1 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(op h h), (e7629 h x1)⟩) (op (d1 x2 x1) (d1 x2 x1)) x2 (e7629 (d1 x2 x1) x1)
  have e7793 : ∀ (x0 x1 : M), (op (d1 x0 x1) (d1 x0 x1)) = x0 := fun x0 x1 => ((e7792 x1 x0) : (op (d1 x0 x1) (d1 x0 x1)) = x0)
  have e7864 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e7260 x1 x0).symm) : (d1 (op x0 x1) x2) = (d1 (op x1 x1) x2)).trans ((e7629 x1 x2) : (d1 (op x1 x1) x2) = x1))
  have e7934 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e7793 x0 x2).symm) : (d1 x0 x1) = (d1 (op (d1 x0 x2) (d1 x0 x2)) x1)).trans ((e7629 (d1 x0 x2) x1) : (d1 (op (d1 x0 x2) (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e7986 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((e732 x0 x1 x0).symm : (op x0 x1) = (d1 (d1 (d1 x0 x1) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 (d1 h (op x0 x0)) (op x0 x0))) (e7934 x0 x2 x1).symm) : (d1 (d1 (d1 x0 x1) (op x0 x0)) (op x0 x0)) = (d1 (d1 (d1 x0 x2) (op x0 x0)) (op x0 x0)))).trans ((e732 x0 x2 x0) : (d1 (d1 (d1 x0 x2) (op x0 x0)) (op x0 x0)) = (op x0 x2)))
  have e8174 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e7864 x0 x0 x0).symm : x0 = (d1 (op x0 x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e7986 x0 x1 x0).symm) : (d1 (op x0 x0) x0) = (d1 (op x0 x1) x0))).trans ((e7864 x0 x1 x0) : (d1 (op x0 x1) x0) = x1))
  intro ua ub
  exact (e8174 ua ua).symm.trans (e8174 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op (op x1 x0) x0) (op (op x2 x0) (op x0 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
