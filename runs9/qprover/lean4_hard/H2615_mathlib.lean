import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x1 x0) x0) (op x1 (op x0 x2))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x1 x0) x0) (op x1 (op x0 x2))) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x0 x1) x1) (op x0 (op x1 x2))) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op x0 (op (op (op (op x0 x1) x1) (op x0 (op x1 x2))) x1)) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op x0 (op x3 x0)) (op x3 x0)) (op x0 (op (op x3 x0) x2))) (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op (op (op x0 h) h) (op x0 (op h x2))) h)), (e2 x0 h x2)⟩) (op x0 (op (op (op (op x0 (op x3 x0)) (op x3 x0)) (op x0 (op (op x3 x0) x2))) (op x3 x0))) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op (op x1 x0) x0) (op x1 (op x0 x0))) x0)) := ⟨fun x0 x1 => (op x1 (op (op (op (op x1 x0) x0) (op x1 (op x0 x0))) x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op x1 (op (op (op (op x1 x0) x0) (op x1 (op x0 x0))) x0)) x1)).trans ((e2 x1 x0 x0) : (op (op x1 (op (op (op (op x1 x0) x0) (op x1 (op x0 x0))) x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op x1 (op (op (op (op x1 (op x0 x1)) (op x0 x1)) (op x1 (op (op x0 x1) (op x0 x1)))) (op x0 x1)))).trans ((e3 x1 (op x0 x1) x0) : (op x1 (op (op (op (op x1 (op x0 x1)) (op x0 x1)) (op x1 (op (op x0 x1) (op x0 x1)))) (op x0 x1))) = x0))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op (op x0 x3) x0)) (op (op x0 x3) x0)) (op x0 (op (op (op x0 x3) x0) x2))) (op (op x0 x3) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) h) (op x0 (op h x2))) h), (e2 x0 h x2)⟩) (op (op (op (op x0 (op (op x0 x3) x0)) (op (op x0 x3) x0)) (op x0 (op (op (op x0 x3) x0) x2))) (op (op x0 x3) x0)) x3 (e2 x0 (op (op x0 x3) x0) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) x0) (op x1 (op x0 x0))) x0) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x0) (op x1 (op x0 x0))) x0), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e10 x1 x0)) : (op (op x0 (d2 x1 x0)) x0) = (op (op x0 (op (op (op (op x0 x1) x1) (op x0 (op x1 x1))) x1)) x0)).trans ((e2 x0 x1 x1) : (op (op x0 (op (op (op (op x0 x1) x1) (op x0 (op x1 x1))) x1)) x0) = x1))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => (((e10 (op (op x0 x1) x0) x0) : (d2 (op (op x0 x1) x0) x0) = (op (op (op (op x0 (op (op x0 x1) x0)) (op (op x0 x1) x0)) (op x0 (op (op (op x0 x1) x0) (op (op x0 x1) x0)))) (op (op x0 x1) x0))).trans ((e9 x0 (op (op x0 x1) x0) x1) : (op (op (op (op x0 (op (op x0 x1) x0)) (op (op x0 x1) x0)) (op x0 (op (op (op x0 x1) x0) (op (op x0 x1) x0)))) (op (op x0 x1) x0)) = x1))
  have e21 : ∀ (x0 x2 : M), (op x0 (d2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d2 h x0)), (e12 x0 h)⟩) (op x0 (d2 (op x2 x0) x0)) x2 (e12 x0 (op x2 x0))
  have e22 : ∀ (x0 x1 : M), (op x0 (d2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e21 x0 x1) : (op x0 (d2 (op x1 x0) x0)) = x1)
  have e27 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = (d1 x1 x0) := fun x0 x1 => (((e7 (op x0 (d2 x1 x0)) x0).symm : (op x0 (d2 x1 x0)) = (d1 (op (op x0 (d2 x1 x0)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e12 x0 x1)) : (d1 (op (op x0 (d2 x1 x0)) x0) x0) = (d1 x1 x0)))
  have e35 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op (op (op (op x0 x1) x1) (op x0 h)) x1)) x0)) (e22 x1 x2).symm) : (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0) = (op (op x0 (op (op (op (op x0 x1) x1) (op x0 (op x1 (d2 (op x2 x1) x1)))) x1)) x0)).trans ((e2 x0 x1 (d2 (op x2 x1) x1)) : (op (op x0 (op (op (op (op x0 x1) x1) (op x0 (op x1 (d2 (op x2 x1) x1)))) x1)) x0) = x1))
  have e36 : ∀ (x0 x1 : M), (d1 x0 (d2 (op x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x1))) (e22 x1 x0).symm) : (d1 x0 (d2 (op x0 x1) x1)) = (d1 (op x1 (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1))).trans ((e7 x1 (d2 (op x0 x1) x1)) : (d1 (op x1 (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) = x1))
  have e76 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x1) (op x0 x2)) x1) = (d2 x1 x0) := fun x0 x1 x2 => (((e13 x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)).symm : (op (op (op (op x0 x1) x1) (op x0 x2)) x1) = (d2 (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e35 x0 x1 x2)) : (d2 (op (op x0 (op (op (op (op x0 x1) x1) (op x0 x2)) x1)) x0) x0) = (d2 x1 x0)))
  have e85 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x1) (op x0 x2)) = (d1 (d2 x1 x0) x1) := fun x0 x1 x2 => (((e7 (op (op (op x0 x1) x1) (op x0 x2)) x1).symm : (op (op (op x0 x1) x1) (op x0 x2)) = (d1 (op (op (op (op x0 x1) x1) (op x0 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e76 x0 x1 x2)) : (d1 (op (op (op (op x0 x1) x1) (op x0 x2)) x1) x1) = (d1 (d2 x1 x0) x1)))
  have e97 : ∀ (x0 x1 : M), (d2 (d1 (d2 x0 x1) x0) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e85 x1 x0 x0).symm) : (d2 (d1 (d2 x0 x1) x0) (op x1 x0)) = (d2 (op (op (op x1 x0) x0) (op x1 x0)) (op x1 x0))).trans ((e13 (op x1 x0) x0) : (d2 (op (op (op x1 x0) x0) (op x1 x0)) (op x1 x0)) = x0))
  have e106 : ∀ (x0 x1 : M), (d2 (d1 (d2 x0 (d1 x1 x0)) x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (d1 (d2 x0 (d1 x1 x0)) x0) h)) (e6 x1 x0).symm) : (d2 (d1 (d2 x0 (d1 x1 x0)) x0) x1) = (d2 (d1 (d2 x0 (d1 x1 x0)) x0) (op (d1 x1 x0) x0))).trans ((e97 x0 (d1 x1 x0)) : (d2 (d1 (d2 x0 (d1 x1 x0)) x0) (op (d1 x1 x0) x0)) = x0))
  have e115 : ∀ (x1 x2 : M), (d1 (d2 (d2 x2 x1) (d1 x1 (d2 x2 x1))) (d2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d1 (d2 h (d1 x1 h)) h), (e106 h x1)⟩) (d1 (d2 (d2 x2 x1) (d1 x1 (d2 x2 x1))) (d2 x2 x1)) x2 (e106 (d2 x2 x1) x1)
  obtain ⟨d3, e116⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (d2 x0 (d1 x1 x0)) x0) := ⟨fun x0 x1 => (d1 (d2 x0 (d1 x1 x0)) x0), fun x0 x1 => rfl⟩
  have e119 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((e116 (d2 x0 x1) x1) : (d3 (d2 x0 x1) x1) = (d1 (d2 (d2 x0 x1) (d1 x1 (d2 x0 x1))) (d2 x0 x1))).trans ((e115 x1 x0) : (d1 (d2 (d2 x0 x1) (d1 x1 (d2 x0 x1))) (d2 x0 x1)) = x0))
  have e134 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d3 x1 x0) := fun x0 x1 => (((e119 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d3 (d2 (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e13 x0 x1)) : (d3 (d2 (op (op x0 x1) x0) x0) x0) = (d3 x1 x0)))
  have e136 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x0) = (d3 x0 (op x1 x0)) := fun x0 x1 => (((e119 (d1 (d2 x0 x1) x0) (op x1 x0)).symm : (d1 (d2 x0 x1) x0) = (d3 (d2 (d1 (d2 x0 x1) x0) (op x1 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d3 h (op x1 x0))) (e97 x0 x1)) : (d3 (d2 (d1 (d2 x0 x1) x0) (op x1 x0)) (op x1 x0)) = (d3 x0 (op x1 x0))))
  have e149 : ∀ (x0 x1 : M), (op (d3 x0 x0) (op x0 x1)) = (d1 (d2 x0 x0) x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x0 x1))) (e134 x0 x0).symm) : (op (d3 x0 x0) (op x0 x1)) = (op (op (op x0 x0) x0) (op x0 x1))).trans ((e85 x0 x0 x1) : (op (op (op x0 x0) x0) (op x0 x1)) = (d1 (d2 x0 x0) x0)))
  have e187 : ∀ (x0 x1 : M), (op (d3 x0 x0) (op x0 x1)) = (d3 x0 (op x0 x0)) := fun x0 x1 => (((e149 x0 x1) : (op (d3 x0 x0) (op x0 x1)) = (d1 (d2 x0 x0) x0)).trans ((e136 x0 x0) : (d1 (d2 x0 x0) x0) = (d3 x0 (op x0 x0))))
  have e190 : ∀ (x0 x1 : M), (op (d3 x0 x0) (d1 x1 x0)) = (d3 x0 (op x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x0) h)) (e27 x0 x1).symm) : (op (d3 x0 x0) (d1 x1 x0)) = (op (d3 x0 x0) (op x0 (d2 x1 x0)))).trans ((e187 x0 (d2 x1 x0)) : (op (d3 x0 x0) (op x0 (d2 x1 x0))) = (d3 x0 (op x0 x0))))
  have e238 : ∀ (x0 x1 : M), (op (d3 x0 x0) x1) = (d3 x0 (op x0 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x0) h)) (e7 x1 x0).symm) : (op (d3 x0 x0) x1) = (op (d3 x0 x0) (d1 (op x1 x0) x0))).trans ((e190 x0 (op x1 x0)) : (op (d3 x0 x0) (d1 (op x1 x0) x0)) = (d3 x0 (op x0 x0))))
  have e252 : ∀ (x0 x1 : M), (d1 (d3 x0 (op x0 x0)) x1) = (d3 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e238 x0 x1).symm) : (d1 (d3 x0 (op x0 x0)) x1) = (d1 (op (d3 x0 x0) x1) x1)).trans ((e7 (d3 x0 x0) x1) : (d1 (op (d3 x0 x0) x1) x1) = (d3 x0 x0)))
  have e272 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => (((e252 x0 (d2 (op (d3 x0 (op x0 x0)) x1) x1)).symm : (d3 x0 x0) = (d1 (d3 x0 (op x0 x0)) (d2 (op (d3 x0 (op x0 x0)) x1) x1))).trans ((e36 (d3 x0 (op x0 x0)) x1) : (d1 (d3 x0 (op x0 x0)) (d2 (op (d3 x0 (op x0 x0)) x1) x1)) = x1))
  intro ua ub
  exact (e272 ua ua).symm.trans (e272 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op (op (op x1 x0) x0) (op x1 (op x0 x2))) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
