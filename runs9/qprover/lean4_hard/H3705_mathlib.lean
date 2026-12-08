import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x3) x2) (op x0 (op x2 (op (op x0 x2) x2))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x3) x2) (op x0 (op x2 (op (op x0 x2) x2)))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) x1) (op x3 (op x1 (op (op x3 x1) x1)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op (op (op x0 x1) x2) x1) (op x3 (op x1 (op (op x3 x1) x1)))) = x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op (op x0 x1) x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op (op x0 x1) x1))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op x1 (op (op x0 x1) x1))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op x1 (op (op x0 x1) x1))) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (op (op (op x0 x1) x2) x1) (d1 x3 x1)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op (op x0 x1) x2) x1) h)) (e9 x3 x1).symm) : (op (op (op (op x0 x1) x2) x1) (d1 x3 x1)) = (op (op (op (op x0 x1) x2) x1) (op x3 (op x1 (op (op x3 x1) x1))))).trans ((e4 x0 x1 x2 x3) : (op (op (op (op x0 x1) x2) x1) (op x3 (op x1 (op (op x3 x1) x1)))) = x3))
  have e16 : ∀ (x0 x1 x2 x4 : M), (d1 (op (op (op (op x0 x1) x2) x1) x4) x1) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) x2) x1) h)) (fun (h : M) => ⟨(d1 h x1), (e15 x0 x1 x2 h)⟩) (d1 (op (op (op (op x0 x1) x2) x1) x4) x1) x4 (e15 x0 x1 x2 (op (op (op (op x0 x1) x2) x1) x4))
  have e17 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op (op (op x0 x1) x2) x1) x3) x1) = x3 := fun x0 x1 x2 x3 => ((e16 x0 x1 x2 x3) : (d1 (op (op (op (op x0 x1) x2) x1) x3) x1) = x3)
  have e22 : ∀ (x0 x1 x2 : M), (op x0 (d1 x1 (d1 x0 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x1 (d1 x0 x2)))) (e15 x0 x2 (d1 x0 x2) x0).symm) : (op x0 (d1 x1 (d1 x0 x2))) = (op (op (op (op (op x0 x2) (d1 x0 x2)) x2) (d1 x0 x2)) (d1 x1 (d1 x0 x2)))).trans ((e15 (op x0 x2) (d1 x0 x2) x2 x1) : (op (op (op (op (op x0 x2) (d1 x0 x2)) x2) (d1 x0 x2)) (d1 x1 (d1 x0 x2))) = x1))
  have e23 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (d1 x2 x1))) (e15 x0 x1 x0 x0).symm) : (op (op x0 x1) (d1 x2 x1)) = (op (op (op (op (op (op x0 x1) x0) x1) (d1 x0 x1)) x1) (d1 x2 x1))).trans ((e15 (op (op x0 x1) x0) x1 (d1 x0 x1) x2) : (op (op (op (op (op (op x0 x1) x0) x1) (d1 x0 x1)) x1) (d1 x2 x1)) = x2))
  obtain ⟨d2, e26⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x0 x1) x0) x1) x0) := ⟨fun x0 x1 => (op (op (op (op x0 x1) x0) x1) x0), fun x0 x1 => rfl⟩
  have e27 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) x0) x1) x0) = (d2 x0 x1) := fun x0 x1 => ((e26 x0 x1).symm : (op (op (op (op x0 x1) x0) x1) x0) = (d2 x0 x1))
  have e28 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e26 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (op (op (op x0 x1) x0) x1) x0) x1)).trans ((e17 x0 x1 x0 x0) : (d1 (op (op (op (op x0 x1) x0) x1) x0) x1) = x0))
  have e33 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) (d1 x0 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 (op h x1) (d1 x0 x2))) (e15 x0 x2 (d1 x0 x2) x0).symm) : (d1 (op x0 x1) (d1 x0 x2)) = (d1 (op (op (op (op (op x0 x2) (d1 x0 x2)) x2) (d1 x0 x2)) x1) (d1 x0 x2))).trans ((e17 (op x0 x2) (d1 x0 x2) x2 x1) : (d1 (op (op (op (op (op x0 x2) (d1 x0 x2)) x2) (d1 x0 x2)) x1) (d1 x0 x2)) = x1))
  have e45 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) (d1 x2 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d1 x2 x0))) (e27 x0 x1).symm) : (op (d2 x0 x1) (d1 x2 x0)) = (op (op (op (op (op x0 x1) x0) x1) x0) (d1 x2 x0))).trans ((e15 (op x0 x1) x0 x1 x2) : (op (op (op (op (op x0 x1) x0) x1) x0) (d1 x2 x0)) = x2))
  have e65 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 x1) h)) (e28 x2 x1).symm) : (op (op x0 x1) x2) = (op (op x0 x1) (d1 (d2 x2 x1) x1))).trans ((e23 x0 x1 (d2 x2 x1)) : (op (op x0 x1) (d1 (d2 x2 x1) x1)) = (d2 x2 x1)))
  have e84 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (d1 (d2 x1 x2) x3)) = (d1 x0 x1) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h (d1 (d2 x1 x2) x3))) (e45 x1 x2 x0).symm) : (d1 x0 (d1 (d2 x1 x2) x3)) = (d1 (op (d2 x1 x2) (d1 x0 x1)) (d1 (d2 x1 x2) x3))).trans ((e33 (d2 x1 x2) (d1 x0 x1) x3) : (d1 (op (d2 x1 x2) (d1 x0 x1)) (d1 (d2 x1 x2) x3)) = (d1 x0 x1)))
  have e96 : ∀ (x0 x1 : M), (op x0 (op x1 (d2 x1 x1))) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x1 h))) (e65 x0 x1 x1).symm) : (op x0 (op x1 (d2 x1 x1))) = (op x0 (op x1 (op (op x0 x1) x1)))).trans ((e9 x0 x1) : (op x0 (op x1 (op (op x0 x1) x1))) = (d1 x0 x1)))
  have e97 : ∀ (x0 x1 x2 : M), (op x0 (d2 x0 x0)) = (d1 (d1 x1 x0) (d1 x1 x2)) := fun x0 x1 x2 => (((e33 x1 (op x0 (d2 x0 x0)) x2).symm : (op x0 (d2 x0 x0)) = (d1 (op x1 (op x0 (d2 x0 x0))) (d1 x1 x2))).trans ((congrArg (fun (h : M) => (d1 h (d1 x1 x2))) (e96 x1 x0)) : (d1 (op x1 (op x0 (d2 x0 x0))) (d1 x1 x2)) = (d1 (d1 x1 x0) (d1 x1 x2))))
  have e109 : ∀ (x0 x1 : M), (d1 x0 x0) = (op x1 (d2 x1 x1)) := fun x0 x1 => ((((e84 x0 x0 x1 x0).symm : (d1 x0 x0) = (d1 x0 (d1 (d2 x0 x1) x0))).trans ((congrArg (fun (h : M) => (d1 h (d1 (d2 x0 x1) x0))) (e28 x0 x1).symm) : (d1 x0 (d1 (d2 x0 x1) x0)) = (d1 (d1 (d2 x0 x1) x1) (d1 (d2 x0 x1) x0)))).trans ((e97 x1 (d2 x0 x1) x0).symm : (d1 (d1 (d2 x0 x1) x1) (d1 (d2 x0 x1) x0)) = (op x1 (d2 x1 x1))))
  have e134 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => ((((e96 x0 x1).symm : (d1 x0 x1) = (op x0 (op x1 (d2 x1 x1)))).trans ((congrArg (fun (h : M) => (op x0 h)) (e109 (d1 x0 x2) x1).symm) : (op x0 (op x1 (d2 x1 x1))) = (op x0 (d1 (d1 x0 x2) (d1 x0 x2))))).trans ((e22 x0 (d1 x0 x2) x2) : (op x0 (d1 (d1 x0 x2) (d1 x0 x2))) = (d1 x0 x2)))
  have e157 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e134 (d2 x0 x1) x1 x2).symm : (d1 (d2 x0 x1) x2) = (d1 (d2 x0 x1) x1)).trans ((e28 x0 x1) : (d1 (d2 x0 x1) x1) = x0))
  have e168 : ∀ (x0 x1 : M), (op x0 (d2 x0 x0)) = x1 := fun x0 x1 => (((e109 (d2 x1 x0) x0).symm : (op x0 (d2 x0 x0)) = (d1 (d2 x1 x0) (d2 x1 x0))).trans ((e157 x1 x0 (d2 x1 x0)) : (d1 (d2 x1 x0) (d2 x1 x0)) = x1))
  intro ua ub
  exact (e168 ua ua).symm.trans (e168 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op (op x1 x2) x3) x2) (op x0 (op x2 (op (op x0 x2) x2))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
