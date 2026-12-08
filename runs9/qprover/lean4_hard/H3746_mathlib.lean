import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x0 (op x2 x3))) (op x0 x1)) x0) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x0 (op x2 x3))) (op x0 x1)) x0) x1) := e0
  have e2 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 (op x1 (op x2 x3))) (op x1 x0)) x1) x0) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op (op x0 (op x1 (op x2 x3))) (op x1 x0)) x1) x0) = x1)
  have e3 : ∀ (x0 x2 x3 x4 : M), (op (op (op x0 (op (op x4 x0) (op x2 x3))) (op (op x4 x0) x0)) (op x4 x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op h (op x2 x3))) (op h x0)) h), (e2 x0 h x2 x3)⟩) (op (op (op x0 (op (op x4 x0) (op x2 x3))) (op (op x4 x0) x0)) (op x4 x0)) x4 (e2 x0 (op x4 x0) x2 x3)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x0 (op x0 x0))) (op x0 x1)) x0) := ⟨fun x0 x1 => (op (op (op x1 (op x0 (op x0 x0))) (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x0 (op x0 x0))) (op x0 x1)) x0) x1)).trans ((e2 x1 x0 x0 x0) : (op (op (op (op x1 (op x0 (op x0 x0))) (op x0 x1)) x0) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) (op (op x0 x1) x1)) (op x0 x1))).trans ((e3 x1 (op x0 x1) (op x0 x1) x0) : (op (op (op x1 (op (op x0 x1) (op (op x0 x1) (op x0 x1)))) (op (op x0 x1) x1)) (op x0 x1)) = x0))
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x1 x2)) (op x1 x0)) x1) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op x0 (op x1 h)) (op x1 x0)) x1) x0)) (e2 x0 x2 x0 x0).symm) : (op (op (op (op x0 (op x1 x2)) (op x1 x0)) x1) x0) = (op (op (op (op x0 (op x1 (op (op (op (op x0 (op x2 (op x0 x0))) (op x2 x0)) x2) x0))) (op x1 x0)) x1) x0)).trans ((e2 x0 x1 (op (op (op x0 (op x2 (op x0 x0))) (op x2 x0)) x2) x0) : (op (op (op (op x0 (op x1 (op (op (op (op x0 (op x2 (op x0 x0))) (op x2 x0)) x2) x0))) (op x1 x0)) x1) x0) = x1))
  have e25 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op x1 x0)) x1) = (d1 x1 x0) := fun x0 x1 x2 => (((e7 (op (op (op x0 (op x1 x2)) (op x1 x0)) x1) x0).symm : (op (op (op x0 (op x1 x2)) (op x1 x0)) x1) = (d1 (op (op (op (op x0 (op x1 x2)) (op x1 x0)) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e9 x0 x1 x2)) : (d1 (op (op (op (op x0 (op x1 x2)) (op x1 x0)) x1) x0) x0) = (d1 x1 x0)))
  have e37 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x1 x0)) = (d1 (d1 x1 x0) x1) := fun x0 x1 x2 => (((e7 (op (op x0 (op x1 x2)) (op x1 x0)) x1).symm : (op (op x0 (op x1 x2)) (op x1 x0)) = (d1 (op (op (op x0 (op x1 x2)) (op x1 x0)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e25 x0 x1 x2)) : (d1 (op (op (op x0 (op x1 x2)) (op x1 x0)) x1) x1) = (d1 (d1 x1 x0) x1)))
  have e44 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d1 (d1 x1 x0) x1) (op x1 x0)) := fun x0 x1 x2 => (((e7 (op x0 (op x1 x2)) (op x1 x0)).symm : (op x0 (op x1 x2)) = (d1 (op (op x0 (op x1 x2)) (op x1 x0)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x1 x0))) (e37 x0 x1 x2)) : (d1 (op (op x0 (op x1 x2)) (op x1 x0)) (op x1 x0)) = (d1 (d1 (d1 x1 x0) x1) (op x1 x0))))
  have e50 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 (d1 x0 x1) x0) (op x0 x1)) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x2))) (e44 x1 x0 x2).symm) : (d1 (d1 (d1 (d1 x0 x1) x0) (op x0 x1)) (op x0 x2)) = (d1 (op x1 (op x0 x2)) (op x0 x2))).trans ((e7 x1 (op x0 x2)) : (d1 (op x1 (op x0 x2)) (op x0 x2)) = x1))
  have e57 : ∀ (x0 x2 x3 : M), (d1 (d1 (d1 x0 (d1 x3 (op x0 x2))) x0) (op x0 (d1 x3 (op x0 x2)))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x0 x2))) (fun (h : M) => ⟨(d1 (d1 (d1 x0 h) x0) (op x0 h)), (e50 x0 h x2)⟩) (d1 (d1 (d1 x0 (d1 x3 (op x0 x2))) x0) (op x0 (d1 x3 (op x0 x2)))) x3 (e50 x0 (d1 x3 (op x0 x2)) x2)
  obtain ⟨d2, e58⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 (d1 x1 x0) x1) (op x1 x0)) := ⟨fun x0 x1 => (d1 (d1 (d1 x1 x0) x1) (op x1 x0)), fun x0 x1 => rfl⟩
  have e59 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 x1) x0) (op x0 x1)) = (d2 x1 x0) := fun x0 x1 => ((e58 x1 x0).symm : (d1 (d1 (d1 x0 x1) x0) (op x0 x1)) = (d2 x1 x0))
  have e60 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e58 x0 x1)) : (d1 (d2 x0 x1) (op x1 x2)) = (d1 (d1 (d1 (d1 x1 x0) x1) (op x1 x0)) (op x1 x2))).trans ((e50 x1 x0 x2) : (d1 (d1 (d1 (d1 x1 x0) x1) (op x1 x0)) (op x1 x2)) = x0))
  have e61 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((e58 (d1 x0 (op x1 x2)) x1) : (d2 (d1 x0 (op x1 x2)) x1) = (d1 (d1 (d1 x1 (d1 x0 (op x1 x2))) x1) (op x1 (d1 x0 (op x1 x2))))).trans ((e57 x1 x2 x0) : (d1 (d1 (d1 x1 (d1 x0 (op x1 x2))) x1) (op x1 (d1 x0 (op x1 x2)))) = x0))
  have e75 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d1 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 (d1 x1 x2)) h)) (e6 x1 x2).symm) : (d1 (d2 x0 (d1 x1 x2)) x1) = (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2))).trans ((e60 x0 (d1 x1 x2) x2) : (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2)) = x0))
  have e76 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e60 x0 x1 x2).symm) : (op x0 (op x1 x2)) = (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2))).trans ((e6 (d2 x0 x1) (op x1 x2)) : (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2)) = (d2 x0 x1)))
  have e92 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) x0) = (d2 (d2 x1 x0) x0) := fun x0 x1 => (((e61 (d1 (d1 x0 x1) x0) x0 x1).symm : (d1 (d1 x0 x1) x0) = (d2 (d1 (d1 (d1 x0 x1) x0) (op x0 x1)) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e59 x0 x1)) : (d2 (d1 (d1 (d1 x0 x1) x0) (op x0 x1)) x0) = (d2 (d2 x1 x0) x0)))
  have e95 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e6 (d2 x0 (d1 x1 x2)) x1).symm : (d2 x0 (d1 x1 x2)) = (op (d1 (d2 x0 (d1 x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e75 x0 x1 x2)) : (op (d1 (d2 x0 (d1 x1 x2)) x1) x1) = (op x0 x1)))
  have e124 : ∀ (x0 x1 : M), (op (d2 (d2 x0 x1) x1) x1) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e92 x1 x0).symm) : (op (d2 (d2 x0 x1) x1) x1) = (op (d1 (d1 x1 x0) x1) x1)).trans ((e6 (d1 x1 x0) x1) : (op (d1 (d1 x1 x0) x1) x1) = (d1 x1 x0)))
  have e158 : ∀ (x0 x1 x2 : M), (d1 x0 (d1 x1 (op x0 x2))) = (op (d2 x1 x0) x0) := fun x0 x1 x2 => (((e124 (d1 x1 (op x0 x2)) x0).symm : (d1 x0 (d1 x1 (op x0 x2))) = (op (d2 (d2 (d1 x1 (op x0 x2)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (op (d2 h x0) x0)) (e61 x1 x0 x2)) : (op (d2 (d2 (d1 x1 (op x0 x2)) x0) x0) x0) = (op (d2 x1 x0) x0)))
  have e177 : ∀ (x0 x1 x2 : M), (d2 x0 (op (d2 x1 x2) x2)) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 h)) (e158 x2 x1 x0).symm) : (d2 x0 (op (d2 x1 x2) x2)) = (d2 x0 (d1 x2 (d1 x1 (op x2 x0))))).trans ((e95 x0 x2 (d1 x1 (op x2 x0))) : (d2 x0 (d1 x2 (d1 x1 (op x2 x0)))) = (op x0 x2)))
  have e184 : ∀ (x0 x1 x2 : M), (d2 x0 (op x1 x2)) = (op x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 x0 (op h x2))) (e61 x1 x2 x0).symm) : (d2 x0 (op x1 x2)) = (d2 x0 (op (d2 (d1 x1 (op x2 x0)) x2) x2))).trans ((e177 x0 (d1 x1 (op x2 x0)) x2) : (d2 x0 (op (d2 (d1 x1 (op x2 x0)) x2) x2)) = (op x0 x2)))
  have e194 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => (((e184 x0 (d1 x2 x1) x1).symm : (op x0 x1) = (d2 x0 (op (d1 x2 x1) x1))).trans ((congrArg (fun (h : M) => (d2 x0 h)) (e6 x2 x1)) : (d2 x0 (op (d1 x2 x1) x1)) = (d2 x0 x2)))
  have e202 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e194 (d1 x0 x1) x1 x2).symm : (d2 (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e6 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e203 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e194 x0 x2 x1).symm) : (d1 (d2 x0 x1) x2) = (d1 (op x0 x2) x2)).trans ((e7 x0 x2) : (d1 (op x0 x2) x2) = x0))
  have e225 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e95 x0 x1 x0).symm) : (d1 (op x0 x1) x2) = (d1 (d2 x0 (d1 x1 x0)) x2)).trans ((e203 x0 (d1 x1 x0) x2) : (d1 (d2 x0 (d1 x1 x0)) x2) = x0))
  have e241 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = x2 := fun x0 x1 x2 => (((((e76 (op x0 x1) x2 x1).symm : (d2 (op x0 x1) x2) = (op (op x0 x1) (op x2 x1))).trans ((congrArg (fun (h : M) => (op h (op x2 x1))) (e184 x0 x2 x1).symm) : (op (op x0 x1) (op x2 x1)) = (op (d2 x0 (op x2 x1)) (op x2 x1)))).trans ((e158 (op x2 x1) x0 x0).symm : (op (d2 x0 (op x2 x1)) (op x2 x1)) = (d1 (op x2 x1) (d1 x0 (op (op x2 x1) x0))))).trans ((e225 x2 x1 (d1 x0 (op (op x2 x1) x0))) : (d1 (op x2 x1) (d1 x0 (op (op x2 x1) x0))) = x2))
  have e247 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e202 x0 x0 x1).symm : x0 = (d2 (d1 x0 x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e124 x0 x0).symm) : (d2 (d1 x0 x0) x1) = (d2 (op (d2 (d2 x0 x0) x0) x0) x1))).trans ((e241 (d2 (d2 x0 x0) x0) x0 x1) : (d2 (op (d2 (d2 x0 x0) x0) x0) x1) = x1))
  intro ua ub
  exact (e247 ua ua).symm.trans (e247 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 (op x0 (op x2 x3))) (op x0 x1)) x0) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
