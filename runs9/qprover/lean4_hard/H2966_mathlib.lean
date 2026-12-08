import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x0 (op x1 x2)) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x0 (op x1 x2)) x1) (op x0 x0)) x1))) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op (op (op x1 (op x0 x2)) x0) (op x1 x1)) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op (op (op x1 (op x0 x2)) x0) (op x1 x1)) x0))) = x1)
  have e15 : ∀ (x0 x2 x3 : M), (op x0 (op (op (op (op (op x0 x3) (op x0 x2)) x0) (op (op x0 x3) (op x0 x3))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op (op h (op x0 x2)) x0) (op h h)) x0)), (e6 x0 h x2)⟩) (op x0 (op (op (op (op (op x0 x3) (op x0 x2)) x0) (op (op x0 x3) (op x0 x3))) x0)) x3 (e6 x0 (op x0 x3) x2)
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op (op x0 (op x1 x0)) x1) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op (op x0 (op x1 x0)) x1) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op (op x1 (op x0 x1)) x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1) : (op x0 (op x0 (op (op (op (op x1 (op x0 x1)) x0) (op x1 x1)) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op (op x0 x1) (op x0 (op x0 x1))) x0) (op (op x0 x1) (op x0 x1))) x0))).trans ((e15 x0 (op x0 x1) x1) : (op x0 (op (op (op (op (op x0 x1) (op x0 (op x0 x1))) x0) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e27 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op x0 (op x3 x0))) (op x0 x2)) x0) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op (op (op h (op x0 x2)) x0) (op h h)), (e6 x0 h x2)⟩) (op (op (op (op x0 (op x0 (op x3 x0))) (op x0 x2)) x0) (op (op x0 (op x0 (op x3 x0))) (op x0 (op x0 (op x3 x0))))) x3 (e6 x0 (op x0 (op x0 (op x3 x0))) x2)
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x0 (op x1 x0)) x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x0 (op x1 x0)) x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1 x0) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e28 x1 x0)) : (op x0 (op x0 (op (d3 x1 x0) x0))) = (op x0 (op x0 (op (op (op (op x1 (op x0 x1)) x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1) : (op x0 (op x0 (op (op (op (op x1 (op x0 x1)) x0) (op x1 x1)) x0))) = x1))
  have e31 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0))) x0) = x1 := fun x0 x1 => (((e28 (op x0 (op x0 (op x1 x0))) x0) : (d3 (op x0 (op x0 (op x1 x0))) x0) = (op (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x0 (op x1 x0))))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))).trans ((e27 x0 (op x0 (op x0 (op x1 x0))) x1) : (op (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x0 (op x1 x0))))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) = x1))
  have e37 : ∀ (x0 x1 : M), (op x0 (op x0 (op (op (op x1 x0) (op x0 x0)) x0))) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op h x0) (op x0 x0)) x0)))) (e6 x0 x1 x0).symm) : (op x0 (op x0 (op (op (op x1 x0) (op x0 x0)) x0))) = (op x0 (op x0 (op (op (op (op x0 (op x0 (op (op (op (op x1 (op x0 x0)) x0) (op x1 x1)) x0))) x0) (op x0 x0)) x0)))).trans ((e6 x0 x0 (op (op (op (op x1 (op x0 x0)) x0) (op x1 x1)) x0)) : (op x0 (op x0 (op (op (op (op x0 (op x0 (op (op (op (op x1 (op x0 x0)) x0) (op x1 x1)) x0))) x0) (op x0 x0)) x0))) = x0))
  have e57 : ∀ (x0 x2 : M), (op (d3 (op x0 (op x0 x2)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d3 h x0) x0), (e30 x0 h)⟩) (op (d3 (op x0 (op x0 x2)) x0) x0) x2 (e30 x0 (op x0 (op x0 x2)))
  have e58 : ∀ (x0 x1 : M), (op (d3 (op x0 (op x0 x1)) x0) x0) = x1 := fun x0 x1 => ((e57 x0 x1) : (op (d3 (op x0 (op x0 x1)) x0) x0) = x1)
  obtain ⟨d4, e65⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (op x1 (op x0 x1))) := ⟨fun x0 x1 => (op x1 (op x1 (op x0 x1))), fun x0 x1 => rfl⟩
  have e66 : ∀ (x0 x1 : M), (op x0 (op x0 (op x1 x0))) = (d4 x1 x0) := fun x0 x1 => ((e65 x1 x0).symm : (op x0 (op x0 (op x1 x0))) = (d4 x1 x0))
  have e67 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e65 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op x1 (op x1 (op x0 x1))) x1)).trans ((e31 x1 x0) : (d3 (op x1 (op x1 (op x0 x1))) x1) = x0))
  have e85 : ∀ (x0 x1 : M), (op x0 (op x1 x0)) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e19 x0 (op x0 (op x1 x0))).symm : (op x0 (op x1 x0)) = (d1 (op x0 (op x0 (op x1 x0))) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e66 x0 x1)) : (d1 (op x0 (op x0 (op x1 x0))) x0) = (d1 (d4 x1 x0) x0)))
  have e99 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 (op x1 x0)) x1))) (e58 x1 x0).symm) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1))).trans ((e19 (d3 (op x1 (op x1 x0)) x1) x1) : (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1)) = x1))
  obtain ⟨d5, e141⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (d3 (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e143 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e141 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op x1 (op x1 x0)) x1))).trans ((e99 x0 x1) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e149 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e143 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d1 x1 (d5 x0 x1)))).trans ((e18 (d5 x0 x1) x1) : (op (d5 x0 x1) (d1 x1 (d5 x0 x1))) = x1))
  have e278 : ∀ (x0 x1 : M), (d4 (op (op x0 x1) (op x1 x1)) x1) = x1 := fun x0 x1 => ((((e18 x1 (d4 (op (op x0 x1) (op x1 x1)) x1)).symm : (d4 (op (op x0 x1) (op x1 x1)) x1) = (op x1 (d1 (d4 (op (op x0 x1) (op x1 x1)) x1) x1))).trans ((congrArg (fun (h : M) => (op x1 h)) (e85 x1 (op (op x0 x1) (op x1 x1))).symm) : (op x1 (d1 (d4 (op (op x0 x1) (op x1 x1)) x1) x1)) = (op x1 (op x1 (op (op (op x0 x1) (op x1 x1)) x1))))).trans ((e37 x1 x0) : (op x1 (op x1 (op (op (op x0 x1) (op x1 x1)) x1))) = x1))
  have e287 : ∀ (x0 x1 : M), (d4 (op x0 (op x1 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 (op h (op x1 x1)) x1)) (e149 x1 x0).symm) : (d4 (op x0 (op x1 x1)) x1) = (d4 (op (op (d5 x1 x0) x1) (op x1 x1)) x1)).trans ((e278 (d5 x1 x0) x1) : (d4 (op (op (d5 x1 x0) x1) (op x1 x1)) x1) = x1))
  have e305 : ∀ (x0 x1 : M), (d4 x0 x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e149 (op x1 x1) x0).symm) : (d4 x0 x1) = (d4 (op (d5 (op x1 x1) x0) (op x1 x1)) x1)).trans ((e287 (d5 (op x1 x1) x0) x1) : (d4 (op (d5 (op x1 x1) x0) (op x1 x1)) x1) = x1))
  have e310 : ∀ (x0 x1 : M), (d3 x0 x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x0)) (e305 x1 x0).symm) : (d3 x0 x0) = (d3 (d4 x1 x0) x0)).trans ((e67 x1 x0) : (d3 (d4 x1 x0) x0) = x1))
  intro ua ub
  exact (e310 ua ua).symm.trans (e310 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op (op (op x0 (op x1 x2)) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
