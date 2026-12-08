import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 (op x0 x0))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 (op x0 x0))) x1))) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op x2 (op x1 x1))) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op x2 (op x1 x1))) x0))) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op x0 x3) (op x2 (op (op x0 x3) (op x0 x3)))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op h (op x2 (op h h))) x0)), (e2 x0 h x2)⟩) (op x0 (op (op (op x0 x3) (op x2 (op (op x0 x3) (op x0 x3)))) x0)) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op x0 (op x0 (op x0 x0))) x1)) := ⟨fun x0 x1 => (op x1 (op (op x0 (op x0 (op x0 x0))) x1)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op x1 (op x1 (op x1 x1))) x0)))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op (op x1 (op x1 (op x1 x1))) x0))) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0))).trans ((e3 x0 (op x0 x1) x1) : (op x0 (op (op (op x0 x1) (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) x0)) = x1))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op x0 (op x0 x0))) x1) := ⟨fun x0 x1 => (op (op x0 (op x0 (op x0 x0))) x1), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op x0 (op x0 (d2 x1 x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 h))) (e10 x1 x0)) : (op x0 (op x0 (d2 x1 x0))) = (op x0 (op x0 (op (op x1 (op x1 (op x1 x1))) x0)))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op (op x1 (op x1 (op x1 x1))) x0))) = x1))
  have e15 : ∀ (x0 x2 x3 : M), (op (op x0 (op x0 (op x3 x0))) (op x2 (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0)))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op h (op x2 (op h h))), (e2 x0 h x2)⟩) (op (op x0 (op x0 (op x3 x0))) (op x2 (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0)))))) x3 (e2 x0 (op x0 (op x0 (op x3 x0))) x2)
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (op x0 (op x0 (op x0 x0))) := ⟨fun x0 => (op x0 (op x0 (op x0 x0))), fun x0 => rfl⟩
  have e17 : ∀ (x0 : M), (op x0 (op x0 (op x0 x0))) = (d3 x0) := fun x0 => ((e16 x0).symm : (op x0 (op x0 (op x0 x0))) = (d3 x0))
  have e18 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e16 x1)) : (op x0 (op x0 (op (d3 x1) x0))) = (op x0 (op x0 (op (op x1 (op x1 (op x1 x1))) x0)))).trans ((e2 x0 x1 x1) : (op x0 (op x0 (op (op x1 (op x1 (op x1 x1))) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0)))) = x1 := fun x0 x1 => (((e16 (op x0 (op x0 (op x1 x0)))) : (d3 (op x0 (op x0 (op x1 x0)))) = (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))))).trans ((e15 x0 (op x0 (op x0 (op x1 x0))) x1) : (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))) = x1))
  have e36 : ∀ (x0 x2 : M), (op x0 (op (d3 (op x0 x2)) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d3 h) x0)), (e18 x0 h)⟩) (op x0 (op (d3 (op x0 x2)) x0)) x2 (e18 x0 (op x0 x2))
  have e37 : ∀ (x0 x1 : M), (op x0 (op (d3 (op x0 x1)) x0)) = x1 := fun x0 x1 => ((e36 x0 x1) : (op x0 (op (d3 (op x0 x1)) x0)) = x1)
  obtain ⟨d4, e51⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op x0 (op x0 (op x0 x0))) := ⟨fun x0 => (op x0 (op x0 (op x0 x0))), fun x0 => rfl⟩
  have e52 : ∀ (x0 : M), (op x0 (op x0 (op x0 x0))) = (d4 x0) := fun x0 => ((e51 x0).symm : (op x0 (op x0 (op x0 x0))) = (d4 x0))
  have e53 : ∀ (x0 : M), (d3 (d4 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d3 h)) (e51 x0)) : (d3 (d4 x0)) = (d3 (op x0 (op x0 (op x0 x0))))).trans ((e19 x0 x0) : (d3 (op x0 (op x0 (op x0 x0)))) = x0))
  have e62 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d4 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e53 x1).symm) : (op x0 (op x0 (op x1 x0))) = (op x0 (op x0 (op (d3 (d4 x1)) x0)))).trans ((e18 x0 (d4 x1)) : (op x0 (op x0 (op (d3 (d4 x1)) x0))) = (d4 x1)))
  have e64 : ∀ (x0 x1 : M), (d3 (op x0 (op x1 (op x0 x0)))) = x0 := fun x0 x1 => (((e17 (op x0 (op x1 (op x0 x0)))).symm : (d3 (op x0 (op x1 (op x0 x0)))) = (op (op x0 (op x1 (op x0 x0))) (op (op x0 (op x1 (op x0 x0))) (op (op x0 (op x1 (op x0 x0))) (op x0 (op x1 (op x0 x0))))))).trans ((e2 (op x0 (op x1 (op x0 x0))) x0 x1) : (op (op x0 (op x1 (op x0 x0))) (op (op x0 (op x1 (op x0 x0))) (op (op x0 (op x1 (op x0 x0))) (op x0 (op x1 (op x0 x0)))))) = x0))
  have e71 : ∀ (x0 : M), (d3 x0) = (d4 x0) := fun x0 => (((e17 x0).symm : (d3 x0) = (op x0 (op x0 (op x0 x0)))).trans ((e52 x0) : (op x0 (op x0 (op x0 x0))) = (d4 x0)))
  have e75 : ∀ (x0 : M), (d4 (d4 x0)) = x0 := fun x0 => (((e71 (d4 x0)).symm : (d4 (d4 x0)) = (d3 (d4 x0))).trans ((e53 x0) : (d3 (d4 x0)) = x0))
  have e77 : ∀ (x0 x1 : M), (op x0 (op (d4 (op x0 x1)) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e71 (op x0 x1)).symm) : (op x0 (op (d4 (op x0 x1)) x0)) = (op x0 (op (d3 (op x0 x1)) x0))).trans ((e37 x0 x1) : (op x0 (op (d3 (op x0 x1)) x0)) = x1))
  have e78 : ∀ (x0 x2 : M), (op (d4 (op x0 (op x0 x2))) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d4 (op x0 h)) x0), (e77 x0 h)⟩) (op (d4 (op x0 (op x0 x2))) x0) x2 (e77 x0 (op x0 x2))
  have e79 : ∀ (x0 x1 : M), (op (d4 (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 => ((e78 x0 x1) : (op (d4 (op x0 (op x0 x1))) x0) = x1)
  have e97 : ∀ (x0 x1 : M), (d1 x0 (d4 (op x1 (op x1 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d4 (op x1 (op x1 x0))))) (e79 x1 x0).symm) : (d1 x0 (d4 (op x1 (op x1 x0)))) = (d1 (op (d4 (op x1 (op x1 x0))) x1) (d4 (op x1 (op x1 x0))))).trans ((e7 (d4 (op x1 (op x1 x0))) x1) : (d1 (op (d4 (op x1 (op x1 x0))) x1) (d4 (op x1 (op x1 x0)))) = x1))
  have e98 : ∀ (x0 x1 : M), (op (d4 x0) x1) = (d2 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d4 h) x1)) (e12 x1 x0).symm) : (op (d4 x0) x1) = (op (d4 (op x1 (op x1 (d2 x0 x1)))) x1)).trans ((e79 x1 (d2 x0 x1)) : (op (d4 (op x1 (op x1 (d2 x0 x1)))) x1) = (d2 x0 x1)))
  have e132 : ∀ (x0 x1 : M), (d2 (d4 x0) x1) = (op x0 x1) := fun x0 x1 => (((e98 (d4 x0) x1).symm : (d2 (d4 x0) x1) = (op (d4 (d4 x0)) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e75 x0)) : (op (d4 (d4 x0)) x1) = (op x0 x1)))
  have e155 : ∀ (x0 x1 : M), (d4 (op x0 (op x1 (op x0 x0)))) = x0 := fun x0 x1 => (((e71 (op x0 (op x1 (op x0 x0)))).symm : (d4 (op x0 (op x1 (op x0 x0)))) = (d3 (op x0 (op x1 (op x0 x0))))).trans ((e64 x0 x1) : (d3 (op x0 (op x1 (op x0 x0)))) = x0))
  have e156 : ∀ (x1 x2 : M), (op (d4 x2) (op x1 (op (d4 x2) (d4 x2)))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d4 h)) (fun (h : M) => ⟨(op h (op x1 (op h h))), (e155 h x1)⟩) (op (d4 x2) (op x1 (op (d4 x2) (d4 x2)))) x2 (e155 (d4 x2) x1)
  obtain ⟨d5, e157⟩ : ∃ d5 : M → M, ∀ (x0 : M), (d5 x0) = (op x0 (op x0 (op x0 x0))) := ⟨fun x0 => (op x0 (op x0 (op x0 x0))), fun x0 => rfl⟩
  have e158 : ∀ (x0 : M), (d4 x0) = (d5 x0) := fun x0 => (((e62 x0 x0).symm : (d4 x0) = (op x0 (op x0 (op x0 x0)))).trans ((e157 x0).symm : (op x0 (op x0 (op x0 x0))) = (d5 x0)))
  have e159 : ∀ (x0 : M), (d4 (d5 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h)) (e157 x0)) : (d4 (d5 x0)) = (d4 (op x0 (op x0 (op x0 x0))))).trans ((e155 x0 x0) : (d4 (op x0 (op x0 (op x0 x0)))) = x0))
  have e161 : ∀ (x0 x1 : M), (d2 x0 (op x1 (d2 x0 (d4 x0)))) = x0 := fun x0 x1 => ((((e98 x0 (op x1 (d2 x0 (d4 x0)))).symm : (d2 x0 (op x1 (d2 x0 (d4 x0)))) = (op (d4 x0) (op x1 (d2 x0 (d4 x0))))).trans ((congrArg (fun (h : M) => (op (d4 x0) (op x1 h))) (e98 x0 (d4 x0)).symm) : (op (d4 x0) (op x1 (d2 x0 (d4 x0)))) = (op (d4 x0) (op x1 (op (d4 x0) (d4 x0)))))).trans ((e156 x1 x0) : (op (d4 x0) (op x1 (op (d4 x0) (d4 x0)))) = x0))
  have e171 : ∀ (x0 x1 : M), (op (d5 x0) x1) = (d2 x0 x1) := fun x0 x1 => (((e132 (d5 x0) x1).symm : (op (d5 x0) x1) = (d2 (d4 (d5 x0)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e159 x0)) : (d2 (d4 (d5 x0)) x1) = (d2 x0 x1)))
  have e176 : ∀ (x0 x1 : M), (d2 x0 (op x1 (d2 x0 (d5 x0)))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 (op x1 (d2 x0 h)))) (e158 x0).symm) : (d2 x0 (op x1 (d2 x0 (d5 x0)))) = (d2 x0 (op x1 (d2 x0 (d4 x0))))).trans ((e161 x0 x1) : (d2 x0 (op x1 (d2 x0 (d4 x0)))) = x0))
  have e202 : ∀ (x0 x1 : M), (d1 x0 (d5 (op x1 (op x1 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e158 (op x1 (op x1 x0))).symm) : (d1 x0 (d5 (op x1 (op x1 x0)))) = (d1 x0 (d4 (op x1 (op x1 x0))))).trans ((e97 x0 x1) : (d1 x0 (d4 (op x1 (op x1 x0)))) = x1))
  have e203 : ∀ (x0 x2 : M), (d5 (op (d1 x0 x2) (op (d1 x0 x2) x0))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d5 (op h (op h x0))), (e202 x0 h)⟩) (d5 (op (d1 x0 x2) (op (d1 x0 x2) x0))) x2 (e202 x0 (d1 x0 x2))
  obtain ⟨d6, e204⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d5 (op x0 (op x0 x1))) := ⟨fun x0 x1 => (d5 (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e206 : ∀ (x0 x1 : M), (d1 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e204 x1 x0)) : (d1 x0 (d6 x1 x0)) = (d1 x0 (d5 (op x1 (op x1 x0))))).trans ((e202 x0 x1) : (d1 x0 (d5 (op x1 (op x1 x0)))) = x1))
  have e207 : ∀ (x0 x1 : M), (d6 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e204 (d1 x0 x1) x0) : (d6 (d1 x0 x1) x0) = (d5 (op (d1 x0 x1) (op (d1 x0 x1) x0)))).trans ((e203 x0 x1) : (d5 (op (d1 x0 x1) (op (d1 x0 x1) x0))) = x1))
  have e215 : ∀ (x0 x1 : M), (op (d6 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d6 x0 x1) h)) (e206 x1 x0).symm) : (op (d6 x0 x1) x0) = (op (d6 x0 x1) (d1 x1 (d6 x0 x1)))).trans ((e6 (d6 x0 x1) x1) : (op (d6 x0 x1) (d1 x1 (d6 x0 x1))) = x1))
  have e218 : ∀ (x0 x1 : M), (d6 x0 (op x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d6 h (op x1 x0))) (e7 x1 x0).symm) : (d6 x0 (op x1 x0)) = (d6 (d1 (op x1 x0) x1) (op x1 x0))).trans ((e207 (op x1 x0) x1) : (d6 (d1 (op x1 x0) x1) (op x1 x0)) = x1))
  have e236 : ∀ (x0 x1 : M), (d2 x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e215 (d2 x0 (d5 x0)) x1).symm) : (d2 x0 x1) = (d2 x0 (op (d6 (d2 x0 (d5 x0)) x1) (d2 x0 (d5 x0))))).trans ((e176 x0 (d6 (d2 x0 (d5 x0)) x1)) : (d2 x0 (op (d6 (d2 x0 (d5 x0)) x1) (d2 x0 (d5 x0)))) = x0))
  have e240 : ∀ (x0 x1 : M), (d6 x0 x1) = (d5 x1) := fun x0 x1 => ((((congrArg (fun (h : M) => (d6 x0 h)) (e236 x1 x0).symm) : (d6 x0 x1) = (d6 x0 (d2 x1 x0))).trans ((congrArg (fun (h : M) => (d6 x0 h)) (e171 x1 x0).symm) : (d6 x0 (d2 x1 x0)) = (d6 x0 (op (d5 x1) x0)))).trans ((e218 x0 (d5 x1)) : (d6 x0 (op (d5 x1) x0)) = (d5 x1)))
  have e242 : ∀ (x0 x1 : M), (d1 x0 (d5 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e240 x1 x0).symm) : (d1 x0 (d5 x0)) = (d1 x0 (d6 x1 x0))).trans ((e206 x0 x1) : (d1 x0 (d6 x1 x0)) = x1))
  intro ua ub
  exact (e242 ua ua).symm.trans (e242 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op x2 (op x0 x0))) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
