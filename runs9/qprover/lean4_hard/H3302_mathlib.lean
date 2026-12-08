import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 (op (op x0 x1) (op x3 x0))) x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 (op (op x0 x1) (op x3 x0))) x1)))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op x1 (op (op x2 (op (op x1 x0) (op x3 x1))) x0)))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x0 (op x1 (op (op x2 (op (op x1 x0) (op x3 x1))) x0)))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op x0 (op (op x0 x4) (op (op x2 (op (op (op x0 x4) x0) (op x3 (op x0 x4)))) x0))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h (op (op x2 (op (op h x0) (op x3 h))) x0))), (e2 x0 h x2 x3)⟩) (op x0 (op (op x0 x4) (op (op x2 (op (op (op x0 x4) x0) (op x3 (op x0 x4)))) x0))) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op x0 (op (op x0 (op (op x0 x1) (op x0 x0))) x1))) := ⟨fun x0 x1 => (op x1 (op x0 (op (op x0 (op (op x0 x1) (op x0 x0))) x1))), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op x1 (op (op x1 (op (op x1 x0) (op x1 x1))) x0))))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x0 (op x1 (op (op x1 (op (op x1 x0) (op x1 x1))) x0)))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op x0 x1) (op (op (op x0 x1) (op (op (op x0 x1) x0) (op (op x0 x1) (op x0 x1)))) x0)))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op x0 x1) (op (op (op x0 x1) (op (op (op x0 x1) x0) (op (op x0 x1) (op x0 x1)))) x0))) = x1))
  have e9 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x0 x4)) (op (op x2 (op (op (op x0 (op x0 x4)) x0) (op x3 (op x0 (op x0 x4))))) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op h (op (op x2 (op (op h x0) (op x3 h))) x0)), (e2 x0 h x2 x3)⟩) (op (op x0 (op x0 x4)) (op (op x2 (op (op (op x0 (op x0 x4)) x0) (op x3 (op x0 (op x0 x4))))) x0)) x4 (e2 x0 (op x0 (op x0 x4)) x2 x3)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 (op (op x0 x1) (op x0 x0))) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 (op (op x0 x1) (op x0 x0))) x1)), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (op (op x0 (op (op x0 x1) (op x0 x0))) x1)) = (d2 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op x0 (op (op x0 (op (op x0 x1) (op x0 x0))) x1)) = (d2 x0 x1))
  have e12 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op x1 (op (op x1 (op (op x1 x0) (op x1 x1))) x0))))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x0 (op x1 (op (op x1 (op (op x1 x0) (op x1 x1))) x0)))) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op x0 (op x0 x1)) x0) = x1 := fun x0 x1 => (((e10 (op x0 (op x0 x1)) x0) : (d2 (op x0 (op x0 x1)) x0) = (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) x0) (op (op x0 (op x0 x1)) (op x0 (op x0 x1))))) x0))).trans ((e9 x0 (op x0 (op x0 x1)) (op x0 (op x0 x1)) x1) : (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) (op (op (op x0 (op x0 x1)) x0) (op (op x0 (op x0 x1)) (op x0 (op x0 x1))))) x0)) = x1))
  have e25 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e7 x0 (op x0 (d2 x1 x0))).symm : (op x0 (d2 x1 x0)) = (d1 (op x0 (op x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e12 x0 x1)) : (d1 (op x0 (op x0 (d2 x1 x0))) x0) = (d1 x1 x0)))
  have e29 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op x0 h) x0)) (e6 x0 x1).symm) : (d2 (op x0 x1) x0) = (d2 (op x0 (op x0 (d1 x1 x0))) x0)).trans ((e13 x0 (d1 x1 x0)) : (d2 (op x0 (op x0 (d1 x1 x0))) x0) = (d1 x1 x0)))
  have e37 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = (d2 (d1 x0 x1) x1) := fun x0 x1 => (((e29 x1 (d2 x0 x1)).symm : (d1 (d2 x0 x1) x1) = (d2 (op x1 (d2 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e25 x1 x0)) : (d2 (op x1 (d2 x0 x1)) x1) = (d2 (d1 x0 x1) x1)))
  have e40 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op x1 (op (op x2 (d1 x0 x1)) x0)))) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op x0 (op x1 (op (op x2 h) x0))))) (e29 x1 x0).symm) : (op x0 (op x0 (op x1 (op (op x2 (d1 x0 x1)) x0)))) = (op x0 (op x0 (op x1 (op (op x2 (d2 (op x1 x0) x1)) x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x0 (op x1 (op (op x2 h) x0))))) (e11 (op x1 x0) x1).symm) : (op x0 (op x0 (op x1 (op (op x2 (d2 (op x1 x0) x1)) x0)))) = (op x0 (op x0 (op x1 (op (op x2 (op (op x1 x0) (op (op (op x1 x0) (op (op (op x1 x0) x1) (op (op x1 x0) (op x1 x0)))) x1))) x0)))))).trans ((e2 x0 x1 x2 (op (op x1 x0) (op (op (op x1 x0) x1) (op (op x1 x0) (op x1 x0))))) : (op x0 (op x0 (op x1 (op (op x2 (op (op x1 x0) (op (op (op x1 x0) (op (op (op x1 x0) x1) (op (op x1 x0) (op x1 x0)))) x1))) x0)))) = x1))
  have e51 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 (op x0 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x1 (op h x0))))) (e6 x1 x0).symm) : (op x0 (op x0 (op x1 (op x0 x0)))) = (op x0 (op x0 (op x1 (op (op x1 (d1 x0 x1)) x0))))).trans ((e40 x0 x1 x1) : (op x0 (op x0 (op x1 (op (op x1 (d1 x0 x1)) x0)))) = x1))
  have e58 : ∀ (x0 x2 : M), (op x0 (op (op x0 x2) (op x0 x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op h (op x0 x0))), (e51 x0 h)⟩) (op x0 (op (op x0 x2) (op x0 x0))) x2 (e51 x0 (op x0 x2))
  have e59 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) (op x0 x0))) = x1 := fun x0 x1 => ((e58 x0 x1) : (op x0 (op (op x0 x1) (op x0 x0))) = x1)
  have e60 : ∀ (x0 x2 : M), (op (op x0 (op x0 x2)) (op x0 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op h (op x0 x0)), (e51 x0 h)⟩) (op (op x0 (op x0 x2)) (op x0 x0)) x2 (e51 x0 (op x0 (op x0 x2)))
  have e61 : ∀ (x0 x1 : M), (op (op x0 (op x0 x1)) (op x0 x0)) = x1 := fun x0 x1 => ((e60 x0 x1) : (op (op x0 (op x0 x1)) (op x0 x0)) = x1)
  have e65 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 x1) := fun x0 x1 => ((((e7 x1 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d1 (op x1 (op x0 (op x1 x1))) x1)).trans ((e29 x1 (op x1 (op x0 (op x1 x1)))).symm : (d1 (op x1 (op x0 (op x1 x1))) x1) = (d2 (op x1 (op x1 (op x0 (op x1 x1)))) x1))).trans ((congrArg (fun (h : M) => (d2 h x1)) (e51 x1 x0)) : (d2 (op x1 (op x1 (op x0 (op x1 x1)))) x1) = (d2 x0 x1)))
  have e77 : ∀ (x0 : M), (op (op x0 x0) (op (op x0 x0) x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) h))) (e7 x0 x0).symm) : (op (op x0 x0) (op (op x0 x0) x0)) = (op (op x0 x0) (op (op x0 x0) (d1 (op x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) (op (op x0 x0) h))) (e59 x0 (d1 (op x0 x0) x0)).symm) : (op (op x0 x0) (op (op x0 x0) (d1 (op x0 x0) x0))) = (op (op x0 x0) (op (op x0 x0) (op x0 (op (op x0 (d1 (op x0 x0) x0)) (op x0 x0))))))).trans ((e40 (op x0 x0) x0 x0) : (op (op x0 x0) (op (op x0 x0) (op x0 (op (op x0 (d1 (op x0 x0) x0)) (op x0 x0))))) = x0))
  have e81 : ∀ (x0 x1 : M), (op x0 (op x0 (op x0 (op x1 x0)))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op x0 (op h x0))))) (e61 (op x0 x0) x1).symm) : (op x0 (op x0 (op x0 (op x1 x0)))) = (op x0 (op x0 (op x0 (op (op (op (op x0 x0) (op (op x0 x0) x1)) (op (op x0 x0) (op x0 x0))) x0))))).trans ((e2 x0 x0 (op (op x0 x0) (op (op x0 x0) x1)) x0) : (op x0 (op x0 (op x0 (op (op (op (op x0 x0) (op (op x0 x0) x1)) (op (op x0 x0) (op x0 x0))) x0)))) = x0))
  have e93 : ∀ (x0 x1 : M), (op x0 x0) = (d1 (d2 x1 x0) x1) := fun x0 x1 => (((e7 x1 (op x0 x0)).symm : (op x0 x0) = (d1 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e65 x1 x0)) : (d1 (op x1 (op x0 x0)) x1) = (d1 (d2 x1 x0) x1)))
  have e104 : ∀ (x0 : M), (d2 (d1 x0 x0) x0) = (op x0 x0) := fun x0 => (((e37 x0 x0).symm : (d2 (d1 x0 x0) x0) = (d1 (d2 x0 x0) x0)).trans ((e93 x0 x0).symm : (d1 (d2 x0 x0) x0) = (op x0 x0)))
  have e142 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d2 x0 x0) := fun x0 x1 => ((((e7 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (op x0 (op x0 (op x1 x0))) x0)).trans ((e29 x0 (op x0 (op x0 (op x1 x0)))).symm : (d1 (op x0 (op x0 (op x1 x0))) x0) = (d2 (op x0 (op x0 (op x0 (op x1 x0)))) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e81 x0 x1)) : (d2 (op x0 (op x0 (op x0 (op x1 x0)))) x0) = (d2 x0 x0)))
  have e151 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x0) := fun x0 x1 => (((((e104 x0).symm : (op x0 x0) = (d2 (d1 x0 x0) x0)).trans ((e37 x0 x0).symm : (d2 (d1 x0 x0) x0) = (d1 (d2 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d1 h x0)) (e142 x0 x1).symm) : (d1 (d2 x0 x0) x0) = (d1 (op x0 (op x1 x0)) x0))).trans ((e7 x0 (op x1 x0)) : (d1 (op x0 (op x1 x0)) x0) = (op x1 x0)))
  have e163 : ∀ (x0 x1 : M), (d1 x0 x0) = (d2 x1 x0) := fun x0 x1 => (((((e29 x0 x0).symm : (d1 x0 x0) = (d2 (op x0 x0) x0)).trans ((e65 (op x0 x0) x0).symm : (d2 (op x0 x0) x0) = (op (op x0 x0) (op x0 x0)))).trans ((e151 (op x0 x0) x1) : (op (op x0 x0) (op x0 x0)) = (op x1 (op x0 x0)))).trans ((e65 x1 x0) : (op x1 (op x0 x0)) = (d2 x1 x0)))
  have e167 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => ((((((e29 x0 x0).symm : (d1 x0 x0) = (d2 (op x0 x0) x0)).trans ((e65 (op x0 x0) x0).symm : (d2 (op x0 x0) x0) = (op (op x0 x0) (op x0 x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) h)) (e151 x0 (op x0 x0))) : (op (op x0 x0) (op x0 x0)) = (op (op x0 x0) (op (op x0 x0) x0)))).trans ((congrArg (fun (h : M) => (op (op x0 x0) (op h x0))) (e151 x0 x0).symm) : (op (op x0 x0) (op (op x0 x0) x0)) = (op (op x0 x0) (op (op x0 x0) x0)))).trans ((e77 x0) : (op (op x0 x0) (op (op x0 x0) x0)) = x0))
  have e169 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e167 x0).symm) : (op x0 x0) = (op x0 (d1 x0 x0))).trans ((e6 x0 x0) : (op x0 (d1 x0 x0)) = x0))
  have e174 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((e151 x1 x0).symm : (op x0 x1) = (op x1 x1)).trans ((e169 x1) : (op x1 x1) = x1))
  have e175 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((e174 x1 (d1 x0 x1)).symm : (d1 x0 x1) = (op x1 (d1 x0 x1))).trans ((e6 x1 x0) : (op x1 (d1 x0 x1)) = x0))
  have e176 : ∀ (x0 x1 : M), (d2 x0 x1) = x1 := fun x0 x1 => (((e163 x1 x0).symm : (d2 x0 x1) = (d1 x1 x1)).trans ((e175 x1 x1) : (d1 x1 x1) = x1))
  have e177 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e174 x0 x0).symm : x0 = (op x0 x0)).trans ((congrArg (fun (h : M) => (op x0 h)) (e176 x1 x0).symm) : (op x0 x0) = (op x0 (d2 x1 x0)))).trans ((e25 x0 x1) : (op x0 (d2 x1 x0)) = (d1 x1 x0))).trans ((e175 x1 x0) : (d1 x1 x0) = x1))
  intro ua ub
  exact (e177 ua ua).symm.trans (e177 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op x0 (op (op x2 (op (op x0 x1) (op x3 x0))) x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
