import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x1 (op x0 x1)) x0)) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op x1 x2)) (op (op x1 (op x0 x1)) x0)) (op x1 x1)) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op x0 x1)) (op (op x0 (op x2 x0)) x2)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op x0 (op x0 x1)) (op (op x0 (op x2 x0)) x2)) (op x0 x0)) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op (op x0 (op x0 x1)) (op (op x0 (op (op x3 (op x0 x0)) x0)) (op x3 (op x0 x0)))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (op x0 x1)) (op (op x0 (op h x0)) h)), (e2 x0 x1 h)⟩) (op (op x0 (op x0 x1)) (op (op x0 (op (op x3 (op x0 x0)) x0)) (op x3 (op x0 x0)))) x3 (e2 x0 x1 (op x3 (op x0 x0)))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x1 x0)) (op (op x1 (op x0 x1)) x0)) := ⟨fun x0 x1 => (op (op x1 (op x1 x0)) (op (op x1 (op x0 x1)) x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e4 x0 x1)) : (op (d1 x0 x1) (op x1 x1)) = (op (op (op x1 (op x1 x0)) (op (op x1 (op x0 x1)) x0)) (op x1 x1))).trans ((e2 x1 x0 x0) : (op (op (op x1 (op x1 x0)) (op (op x1 (op x0 x1)) x0)) (op x1 x1)) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 (op x1 x1)) x1) = x0 := fun x0 x1 => (((e4 (op x0 (op x1 x1)) x1) : (d1 (op x0 (op x1 x1)) x1) = (op (op x1 (op x1 (op x0 (op x1 x1)))) (op (op x1 (op (op x0 (op x1 x1)) x1)) (op x0 (op x1 x1))))).trans ((e3 x1 (op x0 (op x1 x1)) x0) : (op (op x1 (op x1 (op x0 (op x1 x1)))) (op (op x1 (op (op x0 (op x1 x1)) x1)) (op x0 (op x1 x1)))) = x0))
  have e9 : ∀ (x0 x1 x3 : M), (op (op x0 (op (op (op (op x0 (op x0 x1)) x3) (op x0 x0)) x0)) (op (op (op x0 (op x0 x1)) x3) (op x0 x0))) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op x0 (op x0 x1)) h) (op x0 x0))) (fun (h : M) => ⟨(op (op x0 (op h x0)) h), (e2 x0 x1 h)⟩) (op (op x0 (op (op (op (op x0 (op x0 x1)) x3) (op x0 x0)) x0)) (op (op (op x0 (op x0 x1)) x3) (op x0 x0))) x3 (e2 x0 x1 (op (op (op x0 (op x0 x1)) x3) (op x0 x0)))
  have e10 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op (op (op x0 (op x0 x1)) x2) (op x0 x0)) x0)) (op (op (op x0 (op x0 x1)) x2) (op x0 x0))) = x2 := fun x0 x1 x2 => ((e9 x0 x1 x2) : (op (op x0 (op (op (op (op x0 (op x0 x1)) x2) (op x0 x0)) x0)) (op (op (op x0 (op x0 x1)) x2) (op x0 x0))) = x2)
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (op (op x0 (op x2 x0)) x2)) = (d1 x2 x0) := fun x0 x1 x2 => (((e7 (op (op x0 (op x0 x1)) (op (op x0 (op x2 x0)) x2)) x0).symm : (op (op x0 (op x0 x1)) (op (op x0 (op x2 x0)) x2)) = (d1 (op (op (op x0 (op x0 x1)) (op (op x0 (op x2 x0)) x2)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e2 x0 x1 x2)) : (d1 (op (op (op x0 (op x0 x1)) (op (op x0 (op x2 x0)) x2)) (op x0 x0)) x0) = (d1 x2 x0)))
  have e28 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x3)) x2) := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e10 x0 x3 x2).symm) : (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x1)) (op (op x0 (op (op (op (op x0 (op x0 x3)) x2) (op x0 x0)) x0)) (op (op (op x0 (op x0 x3)) x2) (op x0 x0))))).trans ((e15 x0 x1 (op (op (op x0 (op x0 x3)) x2) (op x0 x0))) : (op (op x0 (op x0 x1)) (op (op x0 (op (op (op (op x0 (op x0 x3)) x2) (op x0 x0)) x0)) (op (op (op x0 (op x0 x3)) x2) (op x0 x0)))) = (d1 (op (op (op x0 (op x0 x3)) x2) (op x0 x0)) x0))).trans ((e7 (op (op x0 (op x0 x3)) x2) x0) : (d1 (op (op (op x0 (op x0 x3)) x2) (op x0 x0)) x0) = (op (op x0 (op x0 x3)) x2)))
  have e31 : ∀ (x0 x1 x2 : M), (op x0 (op x0 x1)) = (op x0 (op x0 x2)) := fun x0 x1 x2 => ((((e7 (op x0 (op x0 x1)) x0).symm : (op x0 (op x0 x1)) = (d1 (op (op x0 (op x0 x1)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e28 x0 x2 (op x0 x0) x1).symm) : (d1 (op (op x0 (op x0 x1)) (op x0 x0)) x0) = (d1 (op (op x0 (op x0 x2)) (op x0 x0)) x0))).trans ((e7 (op x0 (op x0 x2)) x0) : (d1 (op (op x0 (op x0 x2)) (op x0 x0)) x0) = (op x0 (op x0 x2))))
  have e48 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x1)) = (d1 x0 x0) := fun x0 x1 => (((e31 (op x0 (op x0 x0)) x0 x1).symm : (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x1)) = (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0))).trans ((e15 x0 x0 x0) : (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) x0)) = (d1 x0 x0)))
  have e280 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) (d1 x1 x0)) = (d1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) h)) (e15 x0 x0 x1).symm) : (op (op x0 (op x0 x0)) (d1 x1 x0)) = (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) (op (op x0 (op x1 x0)) x1)))).trans ((e48 x0 (op (op x0 (op x1 x0)) x1)) : (op (op x0 (op x0 x0)) (op (op x0 (op x0 x0)) (op (op x0 (op x1 x0)) x1))) = (d1 x0 x0)))
  have e303 : ∀ (x0 x1 : M), (op (op x0 (op x0 x0)) x1) = (d1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) h)) (e7 x1 x0).symm) : (op (op x0 (op x0 x0)) x1) = (op (op x0 (op x0 x0)) (d1 (op x1 (op x0 x0)) x0))).trans ((e280 x0 (op x1 (op x0 x0))) : (op (op x0 (op x0 x0)) (d1 (op x1 (op x0 x0)) x0)) = (d1 x0 x0)))
  have e333 : ∀ (x0 x1 : M), (d1 x0 x0) = x1 := fun x0 x1 => (((((((e303 x0 x0).symm : (d1 x0 x0) = (op (op x0 (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) h)) (e6 x0 x0).symm) : (op (op x0 (op x0 x0)) x0) = (op (op x0 (op x0 x0)) (op (d1 x0 x0) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op x0 x0)) (op h (op x0 x0)))) (e303 x0 x1).symm) : (op (op x0 (op x0 x0)) (op (d1 x0 x0) (op x0 x0))) = (op (op x0 (op x0 x0)) (op (op (op x0 (op x0 x0)) x1) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op h x0)) (op (op (op x0 (op x0 x0)) x1) (op x0 x0)))) (e6 x0 x0).symm) : (op (op x0 (op x0 x0)) (op (op (op x0 (op x0 x0)) x1) (op x0 x0))) = (op (op x0 (op (op (d1 x0 x0) (op x0 x0)) x0)) (op (op (op x0 (op x0 x0)) x1) (op x0 x0))))).trans ((congrArg (fun (h : M) => (op (op x0 (op (op h (op x0 x0)) x0)) (op (op (op x0 (op x0 x0)) x1) (op x0 x0)))) (e303 x0 x1).symm) : (op (op x0 (op (op (d1 x0 x0) (op x0 x0)) x0)) (op (op (op x0 (op x0 x0)) x1) (op x0 x0))) = (op (op x0 (op (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) x0)) (op (op (op x0 (op x0 x0)) x1) (op x0 x0))))).trans ((e10 x0 x0 x1) : (op (op x0 (op (op (op (op x0 (op x0 x0)) x1) (op x0 x0)) x0)) (op (op (op x0 (op x0 x0)) x1) (op x0 x0))) = x1))
  intro ua ub
  exact (e333 ua ua).symm.trans (e333 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 : M) => hL x0 x1 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 x1) (op (op x0 (op (op x1 x0) x1)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
