import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x2 x3) x3)) (op x0 (op x3 (op x3 x3))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x2 x3) x3)) (op x0 (op x3 (op x3 x3)))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) x2)) (op x3 (op x2 (op x2 x2)))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op (op x0 (op (op x1 x2) x2)) (op x3 (op x2 (op x2 x2)))) = x3)
  obtain ⟨d1, e9⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op x1 (op x1 x1))) := ⟨fun x0 x1 => (op x0 (op x1 (op x1 x1))), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op x0 (op x1 (op x1 x1))) = (d1 x0 x1) := fun x0 x1 => ((e9 x0 x1).symm : (op x0 (op x1 (op x1 x1))) = (d1 x0 x1))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op x1 x2) x2)) (d1 x3 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (op (op x1 x2) x2)) h)) (e10 x3 x2).symm) : (op (op x0 (op (op x1 x2) x2)) (d1 x3 x2)) = (op (op x0 (op (op x1 x2) x2)) (op x3 (op x2 (op x2 x2))))).trans ((e4 x0 x1 x2 x3) : (op (op x0 (op (op x1 x2) x2)) (op x3 (op x2 (op x2 x2)))) = x3))
  have e17 : ∀ (x0 x1 x2 x4 : M), (d1 (op (op x0 (op (op x1 x2) x2)) x4) x2) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op (op x0 (op (op x1 x2) x2)) h)) (fun (h : M) => ⟨(d1 h x2), (e16 x0 x1 x2 h)⟩) (d1 (op (op x0 (op (op x1 x2) x2)) x4) x2) x4 (e16 x0 x1 x2 (op (op x0 (op (op x1 x2) x2)) x4))
  have e18 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op (op x1 x2) x2)) x3) x2) = x3 := fun x0 x1 x2 x3 => ((e17 x0 x1 x2 x3) : (d1 (op (op x0 (op (op x1 x2) x2)) x3) x2) = x3)
  have e20 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (d1 (d1 x1 x2) x2)) (d1 x3 (op x2 (op x2 x2)))) = x3 := fun x0 x1 x2 x3 => ((((congrArg (fun (h : M) => (op (op x0 (d1 h x2)) (d1 x3 (op x2 (op x2 x2))))) (e10 x1 x2).symm) : (op (op x0 (d1 (d1 x1 x2) x2)) (d1 x3 (op x2 (op x2 x2)))) = (op (op x0 (d1 (op x1 (op x2 (op x2 x2))) x2)) (d1 x3 (op x2 (op x2 x2))))).trans ((congrArg (fun (h : M) => (op (op x0 h) (d1 x3 (op x2 (op x2 x2))))) (e10 (op x1 (op x2 (op x2 x2))) x2).symm) : (op (op x0 (d1 (op x1 (op x2 (op x2 x2))) x2)) (d1 x3 (op x2 (op x2 x2)))) = (op (op x0 (op (op x1 (op x2 (op x2 x2))) (op x2 (op x2 x2)))) (d1 x3 (op x2 (op x2 x2)))))).trans ((e16 x0 x1 (op x2 (op x2 x2)) x3) : (op (op x0 (op (op x1 (op x2 (op x2 x2))) (op x2 (op x2 x2)))) (d1 x3 (op x2 (op x2 x2)))) = x3))
  obtain ⟨d2, e23⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op x0 (op (op x0 x1) x1)) x0) := ⟨fun x0 x1 => (op (op x0 (op (op x0 x1) x1)) x0), fun x0 x1 => rfl⟩
  have e25 : ∀ (x0 x1 : M), (d1 (d2 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e23 x0 x1)) : (d1 (d2 x0 x1) x1) = (d1 (op (op x0 (op (op x0 x1) x1)) x0) x1)).trans ((e18 x0 x0 x1 x0) : (d1 (op (op x0 (op (op x0 x1) x1)) x0) x1) = x0))
  have e29 : ∀ (x0 x1 x2 x3 : M), (d1 (op (op x0 (op x1 (d1 x1 x2))) x3) (d1 x1 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 (op (op x0 (op h (d1 x1 x2))) x3) (d1 x1 x2))) (e16 x0 x0 x2 x1).symm) : (d1 (op (op x0 (op x1 (d1 x1 x2))) x3) (d1 x1 x2)) = (d1 (op (op x0 (op (op (op x0 (op (op x0 x2) x2)) (d1 x1 x2)) (d1 x1 x2))) x3) (d1 x1 x2))).trans ((e18 x0 (op x0 (op (op x0 x2) x2)) (d1 x1 x2) x3) : (d1 (op (op x0 (op (op (op x0 (op (op x0 x2) x2)) (d1 x1 x2)) (d1 x1 x2))) x3) (d1 x1 x2)) = x3))
  obtain ⟨d3, e100⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (op (op x0 (op x1 (d1 x1 x2))) x0) := ⟨fun x0 x1 x2 => (op (op x0 (op x1 (d1 x1 x2))) x0), fun x0 x1 x2 => rfl⟩
  have e102 : ∀ (x0 x1 x2 : M), (d1 (d3 x0 x1 x2) (d1 x1 x2)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d1 x1 x2))) (e100 x0 x1 x2)) : (d1 (d3 x0 x1 x2) (d1 x1 x2)) = (d1 (op (op x0 (op x1 (d1 x1 x2))) x0) (d1 x1 x2))).trans ((e29 x0 x1 x2 x0) : (d1 (op (op x0 (op x1 (d1 x1 x2))) x0) (d1 x1 x2)) = x0))
  have e283 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (d1 x1 x2)) (d1 x3 (op x2 (op x2 x2)))) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (d1 h x2)) (d1 x3 (op x2 (op x2 x2))))) (e25 x1 x2).symm) : (op (op x0 (d1 x1 x2)) (d1 x3 (op x2 (op x2 x2)))) = (op (op x0 (d1 (d1 (d2 x1 x2) x2) x2)) (d1 x3 (op x2 (op x2 x2))))).trans ((e20 x0 (d2 x1 x2) x2 x3) : (op (op x0 (d1 (d1 (d2 x1 x2) x2) x2)) (d1 x3 (op x2 (op x2 x2)))) = x3))
  obtain ⟨d4, e303⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 x0 (op x1 (op x1 x1))) := ⟨fun x0 x1 => (d1 x0 (op x1 (op x1 x1))), fun x0 x1 => rfl⟩
  have e305 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (d1 x1 x2)) (d4 x3 x2)) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 (d1 x1 x2)) h)) (e303 x3 x2)) : (op (op x0 (d1 x1 x2)) (d4 x3 x2)) = (op (op x0 (d1 x1 x2)) (d1 x3 (op x2 (op x2 x2))))).trans ((e283 x0 x1 x2 x3) : (op (op x0 (d1 x1 x2)) (d1 x3 (op x2 (op x2 x2)))) = x3))
  have e331 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) (d4 x2 x3)) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op x0 h) (d4 x2 x3))) (e25 x1 x3).symm) : (op (op x0 x1) (d4 x2 x3)) = (op (op x0 (d1 (d2 x1 x3) x3)) (d4 x2 x3))).trans ((e305 x0 (d2 x1 x3) x3 x2) : (op (op x0 (d1 (d2 x1 x3) x3)) (d4 x2 x3)) = x2))
  have e417 : ∀ (x0 x1 x2 : M), (op x0 (d4 x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h (d4 x1 x2))) (e331 x0 x0 x0 x0).symm) : (op x0 (d4 x1 x2)) = (op (op (op x0 x0) (d4 x0 x0)) (d4 x1 x2))).trans ((e331 (op x0 x0) (d4 x0 x0) x1 x2) : (op (op (op x0 x0) (d4 x0 x0)) (d4 x1 x2)) = x1))
  have e433 : ∀ (x0 x2 x3 : M), (d4 (op x0 x3) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(d4 h x2), (e417 x0 h x2)⟩) (d4 (op x0 x3) x2) x3 (e417 x0 (op x0 x3) x2)
  have e434 : ∀ (x0 x1 x2 : M), (d4 (op x0 x1) x2) = x1 := fun x0 x1 x2 => ((e433 x0 x2 x1) : (d4 (op x0 x1) x2) = x1)
  have e442 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 h)) (e434 x2 x1 x0).symm) : (op x0 x1) = (op x0 (d4 (op x2 x1) x0))).trans ((e417 x0 (op x2 x1) x0) : (op x0 (d4 (op x2 x1) x0)) = (op x2 x1)))
  have e487 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x2 x1) := fun x0 x1 x2 => ((((e10 x0 x1).symm : (d1 x0 x1) = (op x0 (op x1 (op x1 x1)))).trans ((e442 x0 (op x1 (op x1 x1)) x2) : (op x0 (op x1 (op x1 x1))) = (op x2 (op x1 (op x1 x1))))).trans ((e10 x2 x1) : (op x2 (op x1 (op x1 x1))) = (d1 x2 x1)))
  have e543 : ∀ (x0 x1 x2 x3 : M), (d1 x0 (d1 x1 x2)) = x3 := fun x0 x1 x2 x3 => (((e487 (d3 x3 x1 x2) (d1 x1 x2) x0).symm : (d1 x0 (d1 x1 x2)) = (d1 (d3 x3 x1 x2) (d1 x1 x2))).trans ((e102 x3 x1 x2) : (d1 (d3 x3 x1 x2) (d1 x1 x2)) = x3))
  intro ua ub
  exact (e543 ua ua ua ua).symm.trans (e543 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op x2 x3) x3)) (op x0 (op x3 (op x3 x3))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
