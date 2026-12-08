import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x0 (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x0 (op x2 x0)) x1))) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x0 x1)) (op (op x1 (op x2 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op x0 x1)) (op (op x1 (op x2 x1)) x0))) = x1)
  have e13 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op x0 (op x0 x3))) (op (op (op x0 x3) (op x2 (op x0 x3))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op x0 h)) (op (op h (op x2 h)) x0)), (e6 x0 h x2)⟩) (op (op (op x0 x3) (op x0 (op x0 x3))) (op (op (op x0 x3) (op x2 (op x0 x3))) x0)) x3 (e6 x0 (op x0 x3) x2)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op x1 x0)) (op (op x0 (op x0 x0)) x1)) := ⟨fun x0 x1 => (op (op x0 (op x1 x0)) (op (op x0 (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (op (op x0 (op x0 x0)) x1)) = (d1 x0 x1) := fun x0 x1 => ((e14 x0 x1).symm : (op (op x0 (op x1 x0)) (op (op x0 (op x0 x0)) x1)) = (d1 x0 x1))
  have e16 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e14 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op x0 x1)) (op (op x1 (op x1 x1)) x0)))).trans ((e6 x0 x1 x1) : (op x0 (op (op x1 (op x0 x1)) (op (op x1 (op x1 x1)) x0))) = x1))
  have e17 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e14 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0))).trans ((e13 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e31 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (op (op x0 (op x2 x0)) x1)) = (d1 x0 x1) := fun x0 x1 x2 => (((e17 x1 (op (op x0 (op x1 x0)) (op (op x0 (op x2 x0)) x1))).symm : (op (op x0 (op x1 x0)) (op (op x0 (op x2 x0)) x1)) = (d1 (op x1 (op (op x0 (op x1 x0)) (op (op x0 (op x2 x0)) x1))) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e6 x1 x0 x2)) : (d1 (op x1 (op (op x0 (op x1 x0)) (op (op x0 (op x2 x0)) x1))) x1) = (d1 x0 x1)))
  have e39 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x0 (op x1 x0))) = (op (op x0 (op x0 x0)) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (op x0 (op x1 x0)))) (e15 x0 x1).symm) : (d1 (d1 x0 x1) (op x0 (op x1 x0))) = (d1 (op (op x0 (op x1 x0)) (op (op x0 (op x0 x0)) x1)) (op x0 (op x1 x0)))).trans ((e17 (op x0 (op x1 x0)) (op (op x0 (op x0 x0)) x1)) : (d1 (op (op x0 (op x1 x0)) (op (op x0 (op x0 x0)) x1)) (op x0 (op x1 x0))) = (op (op x0 (op x0 x0)) x1)))
  have e53 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) x2) = (d1 (d1 x0 x2) (op x0 (op x2 x0))) := fun x0 x1 x2 => (((e17 (op x0 (op x2 x0)) (op (op x0 (op x1 x0)) x2)).symm : (op (op x0 (op x1 x0)) x2) = (d1 (op (op x0 (op x2 x0)) (op (op x0 (op x1 x0)) x2)) (op x0 (op x2 x0)))).trans ((congrArg (fun (h : M) => (d1 h (op x0 (op x2 x0)))) (e31 x0 x2 x1)) : (d1 (op (op x0 (op x2 x0)) (op (op x0 (op x1 x0)) x2)) (op x0 (op x2 x0))) = (d1 (d1 x0 x2) (op x0 (op x2 x0)))))
  have e64 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x0)) x1) = (op (op x0 (op x2 x0)) x1) := fun x0 x1 x2 => (((e39 x0 x1).symm : (op (op x0 (op x0 x0)) x1) = (d1 (d1 x0 x1) (op x0 (op x1 x0)))).trans ((e53 x0 x2 x1).symm : (d1 (d1 x0 x1) (op x0 (op x1 x0))) = (op (op x0 (op x2 x0)) x1)))
  have e71 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (d1 x2 (op x0 (op x0 x0)))) = x2 := fun x0 x1 x2 => (((e64 x0 (d1 x2 (op x0 (op x0 x0))) x1).symm : (op (op x0 (op x1 x0)) (d1 x2 (op x0 (op x0 x0)))) = (op (op x0 (op x0 x0)) (d1 x2 (op x0 (op x0 x0))))).trans ((e16 (op x0 (op x0 x0)) x2) : (op (op x0 (op x0 x0)) (d1 x2 (op x0 (op x0 x0)))) = x2))
  have e99 : ∀ (x0 x1 x3 : M), (d1 (op (op x0 (op x1 x0)) x3) (op x0 (op x0 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op x0 (op x1 x0)) h)) (fun (h : M) => ⟨(d1 h (op x0 (op x0 x0))), (e71 x0 x1 h)⟩) (d1 (op (op x0 (op x1 x0)) x3) (op x0 (op x0 x0))) x3 (e71 x0 x1 (op (op x0 (op x1 x0)) x3))
  obtain ⟨d2, e100⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 x0 (op x1 (op x1 x1))) := ⟨fun x0 x1 => (d1 x0 (op x1 (op x1 x1))), fun x0 x1 => rfl⟩
  have e102 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) (d2 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) h)) (e100 x2 x0)) : (op (op x0 (op x1 x0)) (d2 x2 x0)) = (op (op x0 (op x1 x0)) (d1 x2 (op x0 (op x0 x0))))).trans ((e71 x0 x1 x2) : (op (op x0 (op x1 x0)) (d1 x2 (op x0 (op x0 x0)))) = x2))
  have e103 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 (op x1 x0)) x2) x0) = x2 := fun x0 x1 x2 => (((e100 (op (op x0 (op x1 x0)) x2) x0) : (d2 (op (op x0 (op x1 x0)) x2) x0) = (d1 (op (op x0 (op x1 x0)) x2) (op x0 (op x0 x0)))).trans ((e99 x0 x1 x2) : (d1 (op (op x0 (op x1 x0)) x2) (op x0 (op x0 x0))) = x2))
  have e126 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 (op x2 x1))) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 (op x2 x1)))) (e102 x1 x2 x0).symm) : (d1 x0 (op x1 (op x2 x1))) = (d1 (op (op x1 (op x2 x1)) (d2 x0 x1)) (op x1 (op x2 x1)))).trans ((e17 (op x1 (op x2 x1)) (d2 x0 x1)) : (d1 (op (op x1 (op x2 x1)) (d2 x0 x1)) (op x1 (op x2 x1))) = (d2 x0 x1)))
  have e129 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) x1) = (d1 x0 (d2 x1 x0)) := fun x0 x1 => ((((e64 x0 x1 (d2 x1 x0)) : (op (op x0 (op x0 x0)) x1) = (op (op x0 (op (d2 x1 x0) x0)) x1)).trans ((congrArg (fun (h : M) => (op (op x0 (op (d2 x1 x0) x0)) h)) (e102 x0 x0 x1).symm) : (op (op x0 (op (d2 x1 x0) x0)) x1) = (op (op x0 (op (d2 x1 x0) x0)) (op (op x0 (op x0 x0)) (d2 x1 x0))))).trans ((e31 x0 (d2 x1 x0) x0) : (op (op x0 (op (d2 x1 x0) x0)) (op (op x0 (op x0 x0)) (d2 x1 x0))) = (d1 x0 (d2 x1 x0))))
  have e138 : ∀ (x0 x1 x3 : M), (op (op x0 (op x1 x0)) (d2 x3 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d2 h x0)) (fun (h : M) => ⟨(op (op x0 (op x1 x0)) h), (e103 x0 x1 h)⟩) (op (op x0 (op x1 x0)) (d2 x3 x0)) x3 (e103 x0 x1 (d2 x3 x0))
  obtain ⟨d3, e139⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x1 (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e141 : ∀ (x0 x1 : M), (d2 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e139 x0 x1)) : (d2 (d3 x0 x1) x1) = (d2 (op (op x1 (op x0 x1)) x0) x1)).trans ((e103 x1 x0 x0) : (d2 (op (op x1 (op x0 x1)) x0) x1) = x0))
  have e142 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e139 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (op (op x1 (op (d2 x0 x1) x1)) (d2 x0 x1))).trans ((e138 x1 (d2 x0 x1) x0) : (op (op x1 (op (d2 x0 x1) x1)) (d2 x0 x1)) = x0))
  have e155 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x0)) x2) = (d3 x2 x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x0)) h)) (e141 x2 x0).symm) : (op (op x0 (op x1 x0)) x2) = (op (op x0 (op x1 x0)) (d2 (d3 x2 x0) x0))).trans ((e102 x0 x1 (d3 x2 x0)) : (op (op x0 (op x1 x0)) (d2 (d3 x2 x0) x0)) = (d3 x2 x0)))
  have e257 : ∀ (x0 x1 : M), (d1 x0 (d2 x1 x0)) = (d3 x1 x0) := fun x0 x1 => (((e129 x0 x1).symm : (d1 x0 (d2 x1 x0)) = (op (op x0 (op x0 x0)) x1)).trans ((e155 x0 x0 x1) : (op (op x0 (op x0 x0)) x1) = (d3 x1 x0)))
  have e258 : ∀ (x0 x1 : M), (op (d2 x0 x1) (d3 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) h)) (e257 x1 x0).symm) : (op (d2 x0 x1) (d3 x0 x1)) = (op (d2 x0 x1) (d1 x1 (d2 x0 x1)))).trans ((e16 (d2 x0 x1) x1) : (op (d2 x0 x1) (d1 x1 (d2 x0 x1))) = x1))
  have e264 : ∀ (x0 x1 : M), (op (d2 (d2 x0 x1) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 (d2 x0 x1) x1) h)) (e142 x0 x1).symm) : (op (d2 (d2 x0 x1) x1) x0) = (op (d2 (d2 x0 x1) x1) (d3 (d2 x0 x1) x1))).trans ((e258 (d2 x0 x1) x1) : (op (d2 (d2 x0 x1) x1) (d3 (d2 x0 x1) x1)) = x1))
  have e277 : ∀ (x0 x1 x2 : M), (d1 x0 (op x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 (op x1 h))) (e264 x1 x2).symm) : (d1 x0 (op x1 x2)) = (d1 x0 (op x1 (op (d2 (d2 x1 x2) x2) x1)))).trans ((e126 x0 x1 (d2 (d2 x1 x2) x2)) : (d1 x0 (op x1 (op (d2 (d2 x1 x2) x2) x1))) = (d2 x0 x1)))
  have e295 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 x0 h)) (e16 x2 x1).symm) : (d1 x0 x1) = (d1 x0 (op x2 (d1 x1 x2)))).trans ((e277 x0 x2 (d1 x1 x2)) : (d1 x0 (op x2 (d1 x1 x2))) = (d2 x0 x2)))
  have e307 : ∀ (x0 x1 x2 : M), (op x0 (d2 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e295 x1 x0 x2).symm) : (op x0 (d2 x1 x2)) = (op x0 (d1 x1 x0))).trans ((e16 x0 x1) : (op x0 (d1 x1 x0)) = x1))
  have e335 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e264 (d2 x1 x0) x0).symm : x0 = (op (d2 (d2 (d2 x1 x0) x0) x0) (d2 x1 x0))).trans ((e307 (d2 (d2 (d2 x1 x0) x0) x0) x1 x0) : (op (d2 (d2 (d2 x1 x0) x0) x0) (d2 x1 x0)) = x1))
  intro ua ub
  exact (e335 ua ua).symm.trans (e335 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op x1 x0)) (op (op x0 (op x2 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
