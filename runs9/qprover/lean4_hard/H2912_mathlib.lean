import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 (op x2 (op x1 x1)))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 (op x2 (op x1 x1)))) (op x1 x0)) x1) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 (op x2 (op x0 x0)))) (op x0 x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op x1 (op x2 (op x0 x0)))) (op x0 x1)) x0) = x1)
  have e11 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x3 x0) (op x2 (op x0 x0)))) (op x0 (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op h (op x2 (op x0 x0)))) (op x0 h)), (e6 x0 h x2)⟩) (op (op x0 (op (op x3 x0) (op x2 (op x0 x0)))) (op x0 (op x3 x0))) x3 (e6 x0 (op x3 x0) x2)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 (op x0 (op x1 x1)))) (op x1 x0)) := ⟨fun x0 x1 => (op (op x1 (op x0 (op x0 (op x1 x1)))) (op x1 x0)), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e12 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op x0 (op x0 (op x1 x1)))) (op x1 x0)) x1)).trans ((e6 x1 x0 x0) : (op (op (op x1 (op x0 (op x0 (op x1 x1)))) (op x1 x0)) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e12 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op x0 x1) (op (op x0 x1) (op x1 x1)))) (op x1 (op x0 x1)))).trans ((e11 x1 (op x0 x1) x0) : (op (op x1 (op (op x0 x1) (op (op x0 x1) (op x1 x1)))) (op x1 (op x0 x1))) = x0))
  have e17 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 (op x1 h)) (op x0 x1)) x0)) (e6 (op x0 x0) x2 x0).symm) : (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) = (op (op (op x0 (op x1 (op (op (op (op x0 x0) (op x2 (op x0 (op (op x0 x0) (op x0 x0))))) (op (op x0 x0) x2)) (op x0 x0)))) (op x0 x1)) x0)).trans ((e6 x0 x1 (op (op (op x0 x0) (op x2 (op x0 (op (op x0 x0) (op x0 x0))))) (op (op x0 x0) x2))) : (op (op (op x0 (op x1 (op (op (op (op x0 x0) (op x2 (op x0 (op (op x0 x0) (op x0 x0))))) (op (op x0 x0) x2)) (op x0 x0)))) (op x0 x1)) x0) = x1))
  have e34 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 x1 x0) := fun x0 x1 x2 => (((e15 (op (op x0 (op x1 x2)) (op x0 x1)) x0).symm : (op (op x0 (op x1 x2)) (op x0 x1)) = (d1 (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e17 x0 x1 x2)) : (d1 (op (op (op x0 (op x1 x2)) (op x0 x1)) x0) x0) = (d1 x1 x0)))
  have e54 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d1 (d1 x1 x0) (op x0 x1)) := fun x0 x1 x2 => (((e15 (op x0 (op x1 x2)) (op x0 x1)).symm : (op x0 (op x1 x2)) = (d1 (op (op x0 (op x1 x2)) (op x0 x1)) (op x0 x1))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x1))) (e34 x0 x1 x2)) : (d1 (op (op x0 (op x1 x2)) (op x0 x1)) (op x0 x1)) = (d1 (d1 x1 x0) (op x0 x1))))
  have e59 : ∀ (x0 x1 x2 : M), (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x0 x2))) (e54 x1 x0 x2).symm) : (d1 (d1 (d1 x0 x1) (op x1 x0)) (op x0 x2)) = (d1 (op x1 (op x0 x2)) (op x0 x2))).trans ((e15 x1 (op x0 x2)) : (d1 (op x1 (op x0 x2)) (op x0 x2)) = x1))
  have e66 : ∀ (x0 x2 x3 : M), (d1 (d1 x0 (d1 x3 (op x0 x2))) (op (d1 x3 (op x0 x2)) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (d1 h (op x0 x2))) (fun (h : M) => ⟨(d1 (d1 x0 h) (op h x0)), (e59 x0 h x2)⟩) (d1 (d1 x0 (d1 x3 (op x0 x2))) (op (d1 x3 (op x0 x2)) x0)) x3 (e59 x0 (d1 x3 (op x0 x2)) x2)
  obtain ⟨d2, e67⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (d1 (d1 x1 x0) (op x0 x1)) := ⟨fun x0 x1 => (d1 (d1 x1 x0) (op x0 x1)), fun x0 x1 => rfl⟩
  have e68 : ∀ (x0 x1 : M), (d1 (d1 x0 x1) (op x1 x0)) = (d2 x1 x0) := fun x0 x1 => ((e67 x1 x0).symm : (d1 (d1 x0 x1) (op x1 x0)) = (d2 x1 x0))
  have e69 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) (op x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (op x1 x2))) (e67 x0 x1)) : (d1 (d2 x0 x1) (op x1 x2)) = (d1 (d1 (d1 x1 x0) (op x0 x1)) (op x1 x2))).trans ((e59 x1 x0 x2) : (d1 (d1 (d1 x1 x0) (op x0 x1)) (op x1 x2)) = x0))
  have e70 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (op x1 x2)) x1) = x0 := fun x0 x1 x2 => (((e67 (d1 x0 (op x1 x2)) x1) : (d2 (d1 x0 (op x1 x2)) x1) = (d1 (d1 x1 (d1 x0 (op x1 x2))) (op (d1 x0 (op x1 x2)) x1))).trans ((e66 x1 x2 x0) : (d1 (d1 x1 (d1 x0 (op x1 x2))) (op (d1 x0 (op x1 x2)) x1)) = x0))
  have e84 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 (d1 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (d2 x0 (d1 x1 x2)) h)) (e14 x1 x2).symm) : (d1 (d2 x0 (d1 x1 x2)) x1) = (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2))).trans ((e69 x0 (d1 x1 x2) x2) : (d1 (d2 x0 (d1 x1 x2)) (op (d1 x1 x2) x2)) = x0))
  have e85 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x2)) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (op x1 x2))) (e69 x0 x1 x2).symm) : (op x0 (op x1 x2)) = (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2))).trans ((e14 (d2 x0 x1) (op x1 x2)) : (op (d1 (d2 x0 x1) (op x1 x2)) (op x1 x2)) = (d2 x0 x1)))
  have e101 : ∀ (x0 x1 : M), (d2 (d2 x0 x1) x0) = (d1 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x0)) (e68 x1 x0).symm) : (d2 (d2 x0 x1) x0) = (d2 (d1 (d1 x1 x0) (op x0 x1)) x0)).trans ((e70 (d1 x1 x0) x0 x1) : (d2 (d1 (d1 x1 x0) (op x0 x1)) x0) = (d1 x1 x0)))
  have e104 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x2)) = (op x0 x1) := fun x0 x1 x2 => (((e14 (d2 x0 (d1 x1 x2)) x1).symm : (d2 x0 (d1 x1 x2)) = (op (d1 (d2 x0 (d1 x1 x2)) x1) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e84 x0 x1 x2)) : (op (d1 (d2 x0 (d1 x1 x2)) x1) x1) = (op x0 x1)))
  have e111 : ∀ (x0 x1 x2 : M), (d2 (d1 x0 (d2 x1 x2)) x1) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d1 x0 h) x1)) (e85 x1 x2 x0).symm) : (d2 (d1 x0 (d2 x1 x2)) x1) = (d2 (d1 x0 (op x1 (op x2 x0))) x1)).trans ((e70 x0 x1 (op x2 x0)) : (d2 (d1 x0 (op x1 (op x2 x0))) x1) = x0))
  have e128 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 (op x2 x0) x2) := fun x0 x1 x2 => (((e101 x2 (d1 x0 x1)).symm : (d1 (d1 x0 x1) x2) = (d2 (d2 x2 (d1 x0 x1)) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e104 x2 x0 x1)) : (d2 (d2 x2 (d1 x0 x1)) x2) = (d2 (op x2 x0) x2)))
  have e135 : ∀ (x0 x1 x2 : M), (op x0 x0) = (d1 x1 (d1 x0 (d2 x1 x2))) := fun x0 x1 x2 => ((((e104 x0 x0 (d2 x1 x2)).symm : (op x0 x0) = (d2 x0 (d1 x0 (d2 x1 x2)))).trans ((congrArg (fun (h : M) => (d2 h (d1 x0 (d2 x1 x2)))) (e111 x0 x1 x2).symm) : (d2 x0 (d1 x0 (d2 x1 x2))) = (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))))).trans ((e101 (d1 x0 (d2 x1 x2)) x1) : (d2 (d2 (d1 x0 (d2 x1 x2)) x1) (d1 x0 (d2 x1 x2))) = (d1 x1 (d1 x0 (d2 x1 x2)))))
  have e254 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x0 := fun x0 x1 => ((((e128 x1 (d1 x0 (d2 x1 x0)) x0).symm : (d2 (op x0 x1) x0) = (d1 (d1 x1 (d1 x0 (d2 x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e135 x0 x1 x0).symm) : (d1 (d1 x1 (d1 x0 (d2 x1 x0))) x0) = (d1 (op x0 x0) x0))).trans ((e15 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e276 : ∀ (x0 x1 : M), (d1 x0 x1) = x1 := fun x0 x1 => ((((e101 x1 x0).symm : (d1 x0 x1) = (d2 (d2 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e85 x1 x0 x0).symm) : (d2 (d2 x1 x0) x1) = (d2 (op x1 (op x0 x0)) x1))).trans ((e254 x1 (op x0 x0)) : (d2 (op x1 (op x0 x0)) x1) = x1))
  have e291 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e276 x1 x0).symm) : (op x0 x0) = (op (d1 x1 x0) x0)).trans ((e14 x1 x0) : (op (d1 x1 x0) x0) = x1))
  intro ua ub
  exact (e291 ua ua).symm.trans (e291 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x0 (op x2 (op x1 x1)))) (op x1 x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
