import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x3)) x1) x0) (op x1 (op x1 x3))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x3)) x1) x0) (op x1 (op x1 x3))) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 (op x1 x2)) x0) x3) (op x0 (op x0 x2))) x0) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op (op x0 (op x1 x2)) x0) x3) (op x0 (op x0 x2))) x0) = x3)
  have e3 : ∀ (x0 x1 x2 x4 : M), (op (op (op (op x0 (op x1 x2)) x0) (op x4 x0)) (op x0 (op x0 x2))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 (op x1 x2)) x0) h) (op x0 (op x0 x2))), (e2 x0 x1 x2 h)⟩) (op (op (op (op x0 (op x1 x2)) x0) (op x4 x0)) (op x0 (op x0 x2))) x4 (e2 x0 x1 x2 (op x4 x0))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 x2)) x0) (op x3 x0)) (op x0 (op x0 x2))) = x3 := fun x0 x1 x2 x3 => ((e3 x0 x1 x2 x3) : (op (op (op (op x0 (op x1 x2)) x0) (op x3 x0)) (op x0 (op x0 x2))) = x3)
  have e9 : ∀ (x0 x1 x2 x4 : M), (op (op (op x0 (op x1 x2)) x0) (op (op x4 (op x0 (op x0 x2))) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op h (op x0 (op x0 x2))) x0)) (fun (h : M) => ⟨(op (op (op x0 (op x1 x2)) x0) h), (e2 x0 x1 x2 h)⟩) (op (op (op x0 (op x1 x2)) x0) (op (op x4 (op x0 (op x0 x2))) x0)) x4 (e2 x0 x1 x2 (op (op x4 (op x0 (op x0 x2))) x0))
  have e10 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 (op x1 x2)) x0) (op (op x3 (op x0 (op x0 x2))) x0)) = x3 := fun x0 x1 x2 x3 => ((e9 x0 x1 x2 x3) : (op (op (op x0 (op x1 x2)) x0) (op (op x3 (op x0 (op x0 x2))) x0)) = x3)
  have e11 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 (op x0 x3))) x0) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op (op x0 h) x0) x2) (op x0 (op x0 x3))) x0)) (e2 x3 x0 x0 x1).symm) : (op (op (op (op (op x0 x1) x0) x2) (op x0 (op x0 x3))) x0) = (op (op (op (op (op x0 (op (op (op (op (op x3 (op x0 x0)) x3) x1) (op x3 (op x3 x0))) x3)) x0) x2) (op x0 (op x0 x3))) x0)).trans ((e2 x0 (op (op (op (op x3 (op x0 x0)) x3) x1) (op x3 (op x3 x0))) x3 x2) : (op (op (op (op (op x0 (op (op (op (op (op x3 (op x0 x0)) x3) x1) (op x3 (op x3 x0))) x3)) x0) x2) (op x0 (op x0 x3))) x0) = x2))
  have e22 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x0) (op x2 x0)) (op x0 (op x0 x3))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 h) x0) (op x2 x0)) (op x0 (op x0 x3)))) (e2 x3 x0 x0 x1).symm) : (op (op (op (op x0 x1) x0) (op x2 x0)) (op x0 (op x0 x3))) = (op (op (op (op x0 (op (op (op (op (op x3 (op x0 x0)) x3) x1) (op x3 (op x3 x0))) x3)) x0) (op x2 x0)) (op x0 (op x0 x3)))).trans ((e8 x0 (op (op (op (op x3 (op x0 x0)) x3) x1) (op x3 (op x3 x0))) x3 x2) : (op (op (op (op x0 (op (op (op (op (op x3 (op x0 x0)) x3) x1) (op x3 (op x3 x0))) x3)) x0) (op x2 x0)) (op x0 (op x0 x3))) = x2))
  have e65 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op x1 x2))) = (op x0 (op x1 (op x1 x3))) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h (op x1 (op x1 x2)))) (e10 x1 x0 x3 x0).symm) : (op x0 (op x1 (op x1 x2))) = (op (op (op (op x1 (op x0 x3)) x1) (op (op x0 (op x1 (op x1 x3))) x1)) (op x1 (op x1 x2)))).trans ((e22 x1 (op x0 x3) (op x0 (op x1 (op x1 x3))) x2) : (op (op (op (op x1 (op x0 x3)) x1) (op (op x0 (op x1 (op x1 x3))) x1)) (op x1 (op x1 x2))) = (op x0 (op x1 (op x1 x3)))))
  have e71 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) (op (op x0 x0) x1))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op x0 x0) (op (op x0 x0) x1)))) (e22 x0 x0 x0 x0).symm) : (op x0 (op (op x0 x0) (op (op x0 x0) x1))) = (op (op (op (op (op x0 x0) x0) (op x0 x0)) (op x0 (op x0 x0))) (op (op x0 x0) (op (op x0 x0) x1)))).trans ((e22 (op x0 x0) x0 x0 x1) : (op (op (op (op (op x0 x0) x0) (op x0 x0)) (op x0 (op x0 x0))) (op (op x0 x0) (op (op x0 x0) x1))) = x0))
  have e79 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x0) x1) (op x0 (op x0 x2))) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op h x0) x1) (op x0 (op x0 x2))) x0)) (e71 x0 x0).symm) : (op (op (op (op x0 x0) x1) (op x0 (op x0 x2))) x0) = (op (op (op (op (op x0 (op (op x0 x0) (op (op x0 x0) x0))) x0) x1) (op x0 (op x0 x2))) x0)).trans ((e11 x0 (op (op x0 x0) (op (op x0 x0) x0)) x1 x2) : (op (op (op (op (op x0 (op (op x0 x0) (op (op x0 x0) x0))) x0) x1) (op x0 (op x0 x2))) x0) = x1))
  have e112 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e11 x0 x0 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (op (op (op (op (op x0 x0) x0) (op x0 (op x0 x1))) (op x0 (op x0 x0))) x0)).trans ((congrArg (fun (h : M) => (op (op h (op x0 (op x0 x0))) x0)) (e65 (op (op x0 x0) x0) x0 x2 x1).symm) : (op (op (op (op (op x0 x0) x0) (op x0 (op x0 x1))) (op x0 (op x0 x0))) x0) = (op (op (op (op (op x0 x0) x0) (op x0 (op x0 x2))) (op x0 (op x0 x0))) x0))).trans ((e11 x0 x0 (op x0 (op x0 x2)) x0) : (op (op (op (op (op x0 x0) x0) (op x0 (op x0 x2))) (op x0 (op x0 x0))) x0) = (op x0 (op x0 x2))))
  have e139 : ∀ (x0 x1 : M), (op x0 (op x0 x1)) = (op x0 x0) := fun x0 x1 => (((e112 x0 (op (op x0 x0) (op (op x0 x0) x0)) x1).symm : (op x0 (op x0 x1)) = (op x0 (op x0 (op (op x0 x0) (op (op x0 x0) x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e71 x0 x0)) : (op x0 (op x0 (op (op x0 x0) (op (op x0 x0) x0)))) = (op x0 x0)))
  have e151 : ∀ (x0 x1 : M), (op (op (op (op x0 x0) x1) (op x0 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op (op x0 x0) x1) h) x0)) (e139 x0 x0).symm) : (op (op (op (op x0 x0) x1) (op x0 x0)) x0) = (op (op (op (op x0 x0) x1) (op x0 (op x0 x0))) x0)).trans ((e79 x0 x1 x0) : (op (op (op (op x0 x0) x1) (op x0 (op x0 x0))) x0) = x1))
  have e152 : ∀ (x0 x2 : M), (op (op (op x0 x0) (op x2 x0)) (op x0 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 x0) h) (op x0 x0)), (e151 x0 h)⟩) (op (op (op x0 x0) (op x2 x0)) (op x0 x0)) x2 (e151 x0 (op x2 x0))
  have e153 : ∀ (x0 x1 : M), (op (op (op x0 x0) (op x1 x0)) (op x0 x0)) = x1 := fun x0 x1 => ((e152 x0 x1) : (op (op (op x0 x0) (op x1 x0)) (op x0 x0)) = x1)
  have e154 : ∀ (x0 x2 : M), (op (op x0 x0) (op (op x2 (op x0 x0)) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h (op x0 x0)) x0)) (fun (h : M) => ⟨(op (op x0 x0) h), (e151 x0 h)⟩) (op (op x0 x0) (op (op x2 (op x0 x0)) x0)) x2 (e151 x0 (op (op x2 (op x0 x0)) x0))
  have e155 : ∀ (x0 x1 : M), (op (op x0 x0) (op (op x1 (op x0 x0)) x0)) = x1 := fun x0 x1 => ((e154 x0 x1) : (op (op x0 x0) (op (op x1 (op x0 x0)) x0)) = x1)
  have e165 : ∀ (x0 : M), (op x0 x0) = x0 := fun x0 => ((((e153 x0 (op x0 x0)).symm : (op x0 x0) = (op (op (op x0 x0) (op (op x0 x0) x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e139 (op x0 x0) x0)) : (op (op (op x0 x0) (op (op x0 x0) x0)) (op x0 x0)) = (op (op (op x0 x0) (op x0 x0)) (op x0 x0)))).trans ((e153 x0 x0) : (op (op (op x0 x0) (op x0 x0)) (op x0 x0)) = x0))
  have e175 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 (op (op x1 h) x0))) (e165 x0).symm) : (op x0 (op (op x1 x0) x0)) = (op x0 (op (op x1 (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (op h (op (op x1 (op x0 x0)) x0))) (e165 x0).symm) : (op x0 (op (op x1 (op x0 x0)) x0)) = (op (op x0 x0) (op (op x1 (op x0 x0)) x0)))).trans ((e155 x0 x1) : (op (op x0 x0) (op (op x1 (op x0 x0)) x0)) = x1))
  have e183 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (op x0 h)) (e175 x0 x1).symm) : (op x0 x1) = (op x0 (op x0 (op (op x1 x0) x0)))).trans ((e139 x0 (op (op x1 x0) x0)) : (op x0 (op x0 (op (op x1 x0) x0))) = (op x0 x0))).trans ((e165 x0) : (op x0 x0) = x0))
  have e198 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((((e183 x0 x1).symm : x0 = (op x0 x1)).trans ((congrArg (fun (h : M) => (op x0 h)) (e183 x1 x0).symm) : (op x0 x1) = (op x0 (op x1 x0)))).trans ((congrArg (fun (h : M) => (op x0 (op h x0))) (e183 x1 x0).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x1 x0) x0)))).trans ((e175 x0 x1) : (op x0 (op (op x1 x0) x0)) = x1))
  intro ua ub
  exact (e198 ua ua).symm.trans (e198 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op (op x1 (op x2 x3)) x1) x0) (op x1 (op x1 x3))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
