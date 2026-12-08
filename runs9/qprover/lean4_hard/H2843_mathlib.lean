import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op (op (op x2 x1) (op (op x1 x3) (op x0 x1))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op (op (op x2 x1) (op (op x1 x3) (op x0 x1))) x1))) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op (op (op x2 x0) (op (op x0 x3) (op x1 x0))) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op x1 (op (op (op x2 x0) (op (op x0 x3) (op x1 x0))) x0))) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op x0 x4) (op (op (op x2 x0) (op (op x0 x3) (op (op x0 x4) x0))) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op (op (op x2 x0) (op (op x0 x3) (op h x0))) x0)), (e2 x0 h x2 x3)⟩) (op (op x0 x4) (op (op (op x2 x0) (op (op x0 x3) (op (op x0 x4) x0))) x0)) x4 (e2 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op (op x0 x1) (op (op x1 x0) (op x0 x1))) x1)) := ⟨fun x0 x1 => (op x0 (op (op (op x0 x1) (op (op x1 x0) (op x0 x1))) x1)), fun x0 x1 => rfl⟩
  have e5 : ∀ (x0 x1 : M), (op x0 (op (op (op x0 x1) (op (op x1 x0) (op x0 x1))) x1)) = (d1 x0 x1) := fun x0 x1 => ((e4 x0 x1).symm : (op x0 (op (op (op x0 x1) (op (op x1 x0) (op x0 x1))) x1)) = (d1 x0 x1))
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x1 (op (op (op x1 x0) (op (op x0 x1) (op x1 x0))) x0)))).trans ((e2 x0 x1 x1 x1) : (op x0 (op x1 (op (op (op x1 x0) (op (op x0 x1) (op x1 x0))) x0))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 x1) (op (op (op (op x0 x1) x0) (op (op x0 (op x0 x1)) (op (op x0 x1) x0))) x0))).trans ((e3 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 x1) (op (op (op (op x0 x1) x0) (op (op x0 (op x0 x1)) (op (op x0 x1) x0))) x0)) = x1))
  have e8 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (op (op (op x2 x0) (op (op x0 x3) (op (op x0 x1) x0))) x0)) = x1 := fun x0 x1 x2 x3 => ((e3 x0 x2 x3 x1) : (op (op x0 x1) (op (op (op x2 x0) (op (op x0 x3) (op (op x0 x1) x0))) x0)) = x1)
  have e9 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x1 (op (op (op x2 x0) (op x3 (op x1 x0))) x0))) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x1 (op (op (op x2 x0) (op h (op x1 x0))) x0)))) (e2 x0 x3 x0 x0).symm) : (op x0 (op x1 (op (op (op x2 x0) (op x3 (op x1 x0))) x0))) = (op x0 (op x1 (op (op (op x2 x0) (op (op x0 (op x3 (op (op (op x0 x0) (op (op x0 x0) (op x3 x0))) x0))) (op x1 x0))) x0)))).trans ((e2 x0 x1 x2 (op x3 (op (op (op x0 x0) (op (op x0 x0) (op x3 x0))) x0))) : (op x0 (op x1 (op (op (op x2 x0) (op (op x0 (op x3 (op (op (op x0 x0) (op (op x0 x0) (op x3 x0))) x0))) (op x1 x0))) x0))) = x1))
  have e35 : ∀ (x0 x1 : M), (op x0 (op x1 (op x0 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x1 (op h x0)))) (e8 (op x1 x0) x0 x0 x0).symm) : (op x0 (op x1 (op x0 x0))) = (op x0 (op x1 (op (op (op (op x1 x0) x0) (op (op (op x0 (op x1 x0)) (op (op (op x1 x0) x0) (op (op (op x1 x0) x0) (op x1 x0)))) (op x1 x0))) x0)))).trans ((e9 x0 x1 (op x1 x0) (op (op x0 (op x1 x0)) (op (op (op x1 x0) x0) (op (op (op x1 x0) x0) (op x1 x0))))) : (op x0 (op x1 (op (op (op (op x1 x0) x0) (op (op (op x0 (op x1 x0)) (op (op (op x1 x0) x0) (op (op (op x1 x0) x0) (op x1 x0)))) (op x1 x0))) x0))) = x1))
  have e38 : ∀ (x0 x2 : M), (op (op x0 x2) (op x0 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op h (op x0 x0)), (e35 x0 h)⟩) (op (op x0 x2) (op x0 x0)) x2 (e35 x0 (op x0 x2))
  have e39 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = x1 := fun x0 x1 => ((e38 x0 x1) : (op (op x0 x1) (op x0 x0)) = x1)
  have e40 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((e7 x1 (op x0 (op x1 x1))).symm : (op x0 (op x1 x1)) = (d1 (op x1 (op x0 (op x1 x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e35 x1 x0)) : (d1 (op x1 (op x0 (op x1 x1))) x1) = (d1 x0 x1)))
  have e52 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x1 (op x0 x1)) := fun x0 x1 => (((e7 (op x0 x1) (op x0 x0)).symm : (op x0 x0) = (d1 (op (op x0 x1) (op x0 x0)) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e39 x0 x1)) : (d1 (op (op x0 x1) (op x0 x0)) (op x0 x1)) = (d1 x1 (op x0 x1))))
  have e66 : ∀ (x0 x1 : M), (op (op (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x0) x1) h)) (e39 x0 x0).symm) : (op (op (op x0 x0) x1) x0) = (op (op (op x0 x0) x1) (op (op x0 x0) (op x0 x0)))).trans ((e39 (op x0 x0) x1) : (op (op (op x0 x0) x1) (op (op x0 x0) (op x0 x0))) = x1))
  have e117 : ∀ (x0 : M), (op x0 x0) = (d1 x0 x0) := fun x0 => (((((congrArg (fun (h : M) => (op x0 h)) (e7 x0 x0).symm) : (op x0 x0) = (op x0 (d1 (op x0 x0) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e40 (op x0 x0) x0).symm) : (op x0 (d1 (op x0 x0) x0)) = (op x0 (op (op x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op x0 h)) (e66 x0 (op (op x0 x0) (op x0 x0))).symm) : (op x0 (op (op x0 x0) (op x0 x0))) = (op x0 (op (op (op x0 x0) (op (op x0 x0) (op x0 x0))) x0)))).trans ((e5 x0 x0) : (op x0 (op (op (op x0 x0) (op (op x0 x0) (op x0 x0))) x0)) = (d1 x0 x0)))
  have e141 : ∀ (x0 x1 : M), (op x0 (d1 x1 x1)) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e117 x1).symm) : (op x0 (d1 x1 x1)) = (op x0 (op x1 x1))).trans ((e40 x0 x1) : (op x0 (op x1 x1)) = (d1 x0 x1)))
  have e142 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((e141 x0 x0).symm : (d1 x0 x0) = (op x0 (d1 x0 x0))).trans ((e6 x0 x0) : (op x0 (d1 x0 x0)) = x0))
  have e150 : ∀ (x0 x1 : M), (d1 x0 (op x1 x0)) = x1 := fun x0 x1 => ((((e52 x1 x0).symm : (d1 x0 (op x1 x0)) = (op x1 x1)).trans ((e117 x1) : (op x1 x1) = (d1 x1 x1))).trans ((e142 x1) : (d1 x1 x1) = x1))
  have e151 : ∀ (x0 x2 : M), (op (d1 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(op h x0), (e150 x0 h)⟩) (op (d1 x0 x2) x0) x2 (e150 x0 (d1 x0 x2))
  have e152 : ∀ (x0 x1 : M), (op (d1 x0 x1) x0) = x1 := fun x0 x1 => ((e151 x0 x1) : (op (d1 x0 x1) x0) = x1)
  have e153 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (d1 x0 x1) h)) (e6 x1 x0).symm) : (d1 (d1 x0 x1) x0) = (d1 (d1 x0 x1) (op x1 (d1 x0 x1)))).trans ((e150 (d1 x0 x1) x1) : (d1 (d1 x0 x1) (op x1 (d1 x0 x1))) = x1))
  have e159 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x0))) (e7 x1 x0).symm) : (op x0 (op x1 x0)) = (op (d1 (op x1 x0) x1) (op x1 x0))).trans ((e152 (op x1 x0) x1) : (op (d1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e160 : ∀ (x0 x1 : M), (d1 x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d1 x1 x0))) (e152 x1 x0).symm) : (d1 x0 (d1 x1 x0)) = (d1 (op (d1 x1 x0) x1) (d1 x1 x0))).trans ((e7 (d1 x1 x0) x1) : (d1 (op (d1 x1 x0) x1) (d1 x1 x0)) = x1))
  have e167 : ∀ (x0 x1 : M), (op x0 x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e153 x0 x1).symm) : (op x0 x1) = (op x0 (d1 (d1 x0 x1) x0))).trans ((e6 x0 (d1 x0 x1)) : (op x0 (d1 (d1 x0 x1) x0)) = (d1 x0 x1)))
  have e176 : ∀ (x0 x1 x2 : M), (op x0 (op x1 (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x1 (op h x0)))) (e159 (op x1 x0) x2).symm) : (op x0 (op x1 (op x2 x0))) = (op x0 (op x1 (op (op (op x1 x0) (op x2 (op x1 x0))) x0)))).trans ((e9 x0 x1 x1 x2) : (op x0 (op x1 (op (op (op x1 x0) (op x2 (op x1 x0))) x0))) = x1))
  have e179 : ∀ (x0 x1 x2 : M), (d1 x0 (d1 x1 (d1 x2 x0))) = x1 := fun x0 x1 x2 => (((((e167 x0 (d1 x1 (d1 x2 x0))).symm : (d1 x0 (d1 x1 (d1 x2 x0))) = (op x0 (d1 x1 (d1 x2 x0)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e167 x1 (d1 x2 x0)).symm) : (op x0 (d1 x1 (d1 x2 x0))) = (op x0 (op x1 (d1 x2 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x1 h))) (e167 x2 x0).symm) : (op x0 (op x1 (d1 x2 x0))) = (op x0 (op x1 (op x2 x0))))).trans ((e176 x0 x1 x2) : (op x0 (op x1 (op x2 x0))) = x1))
  have e180 : ∀ (x0 x2 x3 : M), (d1 (d1 x0 x3) (d1 x2 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d1 h (d1 x2 x0)), (e179 x0 h x2)⟩) (d1 (d1 x0 x3) (d1 x2 x0)) x3 (e179 x0 (d1 x0 x3) x2)
  have e181 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) (d1 x2 x0)) = x1 := fun x0 x1 x2 => ((e180 x0 x2 x1) : (d1 (d1 x0 x1) (d1 x2 x0)) = x1)
  have e191 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e160 x1 x0).symm : x0 = (d1 x1 (d1 x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (d1 x0 x1))) (e142 x1).symm) : (d1 x1 (d1 x0 x1)) = (d1 (d1 x1 x1) (d1 x0 x1)))).trans ((e181 x1 x1 x0) : (d1 (d1 x1 x1) (d1 x0 x1)) = x1))
  intro ua ub
  exact (e191 ua ua).symm.trans (e191 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x0 (op (op (op x2 x1) (op (op x1 x3) (op x0 x1))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
