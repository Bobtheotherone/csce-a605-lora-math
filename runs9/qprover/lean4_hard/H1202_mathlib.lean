import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x0) x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x0) x0)) (op x1 x1)))) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (op x1 (op (op x2 x1) x1)) (op x0 x0)))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op x0 (op (op x1 (op (op x2 x1) x1)) (op x0 x0)))) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x1 x0) x0)) := ⟨fun x0 x1 => (op x0 (op (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op x0 (op (op x1 x0) x0)) = (d1 x0 x1))
  have e15 : ∀ (x0 x1 x2 : M), (op x0 (op x0 (op (d1 x1 x2) (op x0 x0)))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h (op x0 x0))))) (e9 x1 x2).symm) : (op x0 (op x0 (op (d1 x1 x2) (op x0 x0)))) = (op x0 (op x0 (op (op x1 (op (op x2 x1) x1)) (op x0 x0))))).trans ((e4 x0 x1 x2) : (op x0 (op x0 (op (op x1 (op (op x2 x1) x1)) (op x0 x0)))) = x1))
  have e16 : ∀ (x0 x2 x3 : M), (op x0 (op (d1 (op x0 x3) x2) (op x0 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (d1 h x2) (op x0 x0))), (e15 x0 h x2)⟩) (op x0 (op (d1 (op x0 x3) x2) (op x0 x0))) x3 (e15 x0 (op x0 x3) x2)
  obtain ⟨d2, e17⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (d1 x0 x0) (op x1 x1))) := ⟨fun x0 x1 => (op x1 (op (d1 x0 x0) (op x1 x1))), fun x0 x1 => rfl⟩
  have e19 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e17 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (d1 x1 x1) (op x0 x0))))).trans ((e15 x0 x1 x1) : (op x0 (op x0 (op (d1 x1 x1) (op x0 x0)))) = x1))
  have e20 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e17 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (d1 (op x0 x1) (op x0 x1)) (op x0 x0)))).trans ((e16 x0 (op x0 x1) x1) : (op x0 (op (d1 (op x0 x1) (op x0 x1)) (op x0 x0))) = x1))
  have e22 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 (op x0 x3)) x2) (op x0 x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d1 h x2) (op x0 x0)), (e15 x0 h x2)⟩) (op (d1 (op x0 (op x0 x3)) x2) (op x0 x0)) x3 (e15 x0 (op x0 (op x0 x3)) x2)
  have e27 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 (op x0 x1)) x2) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e22 x0 x2 x1) : (op (d1 (op x0 (op x0 x1)) x2) (op x0 x0)) = x1)
  have e28 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x0 (op x3 (op x0 x0)))) x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op x0 (op h (op x0 x0))))) (fun (h : M) => ⟨(d1 h x2), (e15 x0 h x2)⟩) (d1 (op x0 (op x0 (op x3 (op x0 x0)))) x2) x3 (e15 x0 (op x0 (op x0 (op x3 (op x0 x0)))) x2)
  have e29 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x0 (op x1 (op x0 x0)))) x2) = x1 := fun x0 x1 x2 => ((e28 x0 x2 x1) : (d1 (op x0 (op x0 (op x1 (op x0 x0)))) x2) = x1)
  have e33 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x0 (d2 x0 x1))) = (d1 (d2 x0 x1) x1) := fun x0 x1 => (((congrArg (fun (h : M) => (op (d2 x0 x1) (op h (d2 x0 x1)))) (e19 x1 x0).symm) : (op (d2 x0 x1) (op x0 (d2 x0 x1))) = (op (d2 x0 x1) (op (op x1 (d2 x0 x1)) (d2 x0 x1)))).trans ((e9 (d2 x0 x1) x1) : (op (d2 x0 x1) (op (op x1 (d2 x0 x1)) (d2 x0 x1))) = (d1 (d2 x0 x1) x1)))
  have e35 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 (d1 x1 x0) x1) := fun x0 x1 => (((e20 x1 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op x1 (op (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e9 x1 x0)) : (d2 (op x1 (op (op x0 x1) x1)) x1) = (d2 (d1 x1 x0) x1)))
  have e68 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 (op x1 (op x1 x0)) x2)) = (op x1 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (d1 (op x1 (op x1 x0)) x2))) (e27 x1 x0 x2).symm) : (d2 x0 (d1 (op x1 (op x1 x0)) x2)) = (d2 (op (d1 (op x1 (op x1 x0)) x2) (op x1 x1)) (d1 (op x1 (op x1 x0)) x2))).trans ((e20 (d1 (op x1 (op x1 x0)) x2) (op x1 x1)) : (d2 (op (d1 (op x1 (op x1 x0)) x2) (op x1 x1)) (d1 (op x1 (op x1 x0)) x2)) = (op x1 x1)))
  have e76 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e15 x0 x0 x2).symm) : (d1 x0 x1) = (d1 (op x0 (op x0 (op (d1 x0 x2) (op x0 x0)))) x1)).trans ((e29 x0 (d1 x0 x2) x1) : (d1 (op x0 (op x0 (op (d1 x0 x2) (op x0 x0)))) x1) = (d1 x0 x2)))
  have e101 : ∀ (x0 x1 : M), (d2 (d2 (d1 x0 x1) x0) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e35 x1 x0).symm) : (d2 (d2 (d1 x0 x1) x0) (op x1 x0)) = (d2 (op (op x1 x0) x0) (op x1 x0))).trans ((e20 (op x1 x0) x0) : (d2 (op (op x1 x0) x0) (op x1 x0)) = x0))
  have e145 : ∀ (x0 x1 x2 : M), (d2 (d2 (d1 x0 x1) x0) (op x2 x0)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d2 h x0) (op x2 x0))) (e76 x0 x2 x1).symm) : (d2 (d2 (d1 x0 x1) x0) (op x2 x0)) = (d2 (d2 (d1 x0 x2) x0) (op x2 x0))).trans ((e101 x0 x2) : (d2 (d2 (d1 x0 x2) x0) (op x2 x0)) = x0))
  have e193 : ∀ (x0 x1 x2 : M), (d2 (d2 (d1 (d2 x0 x1) x2) (d2 x0 x1)) x0) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (d2 (d1 (d2 x0 x1) x2) (d2 x0 x1)) h)) (e19 x1 x0).symm) : (d2 (d2 (d1 (d2 x0 x1) x2) (d2 x0 x1)) x0) = (d2 (d2 (d1 (d2 x0 x1) x2) (d2 x0 x1)) (op x1 (d2 x0 x1)))).trans ((e145 (d2 x0 x1) x2 x1) : (d2 (d2 (d1 (d2 x0 x1) x2) (d2 x0 x1)) (op x1 (d2 x0 x1))) = (d2 x0 x1)))
  have e1521 : ∀ (x0 : M), (op (d2 x0 x0) x0) = (d1 (d2 x0 x0) x0) := fun x0 => (((congrArg (fun (h : M) => (op (d2 x0 x0) h)) (e19 x0 x0).symm) : (op (d2 x0 x0) x0) = (op (d2 x0 x0) (op x0 (d2 x0 x0)))).trans ((e33 x0 x0) : (op (d2 x0 x0) (op x0 (d2 x0 x0))) = (d1 (d2 x0 x0) x0)))
  have e1563 : ∀ (x0 : M), (d2 (d1 (d2 x0 x0) x0) (d2 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d2 h (d2 x0 x0))) (e1521 x0).symm) : (d2 (d1 (d2 x0 x0) x0) (d2 x0 x0)) = (d2 (op (d2 x0 x0) x0) (d2 x0 x0))).trans ((e20 (d2 x0 x0) x0) : (d2 (op (d2 x0 x0) x0) (d2 x0 x0)) = x0))
  have e1580 : ∀ (x0 x1 : M), (d2 x0 (op x1 (d2 x0 x0))) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 (d2 x0 x0)))) (e1563 x0).symm) : (d2 x0 (op x1 (d2 x0 x0))) = (d2 (d2 (d1 (d2 x0 x0) x0) (d2 x0 x0)) (op x1 (d2 x0 x0)))).trans ((e145 (d2 x0 x0) x0 x1) : (d2 (d2 (d1 (d2 x0 x0) x0) (d2 x0 x0)) (op x1 (d2 x0 x0))) = (d2 x0 x0)))
  have e3932 : ∀ (x0 x1 x2 : M), (d2 (d2 (d1 (op x0 x0) x1) (op x0 x0)) x2) = (op x0 x0) := fun x0 x1 x2 => (((((congrArg (fun (h : M) => (d2 (d2 (d1 (op x0 x0) x1) h) x2)) (e68 x2 x0 x0).symm) : (d2 (d2 (d1 (op x0 x0) x1) (op x0 x0)) x2) = (d2 (d2 (d1 (op x0 x0) x1) (d2 x2 (d1 (op x0 (op x0 x2)) x0))) x2)).trans ((congrArg (fun (h : M) => (d2 (d2 (d1 h x1) (d2 x2 (d1 (op x0 (op x0 x2)) x0))) x2)) (e68 x2 x0 x0).symm) : (d2 (d2 (d1 (op x0 x0) x1) (d2 x2 (d1 (op x0 (op x0 x2)) x0))) x2) = (d2 (d2 (d1 (d2 x2 (d1 (op x0 (op x0 x2)) x0)) x1) (d2 x2 (d1 (op x0 (op x0 x2)) x0))) x2))).trans ((e193 x2 (d1 (op x0 (op x0 x2)) x0) x1) : (d2 (d2 (d1 (d2 x2 (d1 (op x0 (op x0 x2)) x0)) x1) (d2 x2 (d1 (op x0 (op x0 x2)) x0))) x2) = (d2 x2 (d1 (op x0 (op x0 x2)) x0)))).trans ((e68 x2 x0 x0) : (d2 x2 (d1 (op x0 (op x0 x2)) x0)) = (op x0 x0)))
  have e20082 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 x1) := fun x0 x1 => (((e68 (d2 (d1 (op x1 x1) x0) (op x1 x1)) x0 x0).symm : (op x0 x0) = (d2 (d2 (d1 (op x1 x1) x0) (op x1 x1)) (d1 (op x0 (op x0 (d2 (d1 (op x1 x1) x0) (op x1 x1)))) x0))).trans ((e3932 x1 x0 (d1 (op x0 (op x0 (d2 (d1 (op x1 x1) x0) (op x1 x1)))) x0)) : (d2 (d2 (d1 (op x1 x1) x0) (op x1 x1)) (d1 (op x0 (op x0 (d2 (d1 (op x1 x1) x0) (op x1 x1)))) x0)) = (op x1 x1)))
  have e20129 : ∀ (x0 x1 : M), (d2 (op x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e20082 x1 x0).symm) : (d2 (op x0 x0) x1) = (d2 (op x1 x1) x1)).trans ((e20 x1 x1) : (d2 (op x1 x1) x1) = x1))
  have e20244 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (op x1 x1) := fun x0 x1 => (((((congrArg (fun (h : M) => (op x0 h)) (e20129 x1 (op x1 x1)).symm) : (op x0 (op x1 x1)) = (op x0 (d2 (op x1 x1) (op x1 x1)))).trans ((e20129 x1 (op x0 (d2 (op x1 x1) (op x1 x1)))).symm : (op x0 (d2 (op x1 x1) (op x1 x1))) = (d2 (op x1 x1) (op x0 (d2 (op x1 x1) (op x1 x1)))))).trans ((e1580 (op x1 x1) x0) : (d2 (op x1 x1) (op x0 (d2 (op x1 x1) (op x1 x1)))) = (d2 (op x1 x1) (op x1 x1)))).trans ((e20129 x1 (op x1 x1)) : (d2 (op x1 x1) (op x1 x1)) = (op x1 x1)))
  have e20673 : ∀ (x0 x1 : M), (op x0 x0) = x1 := fun x0 x1 => ((((e20 x1 (op x0 x0)).symm : (op x0 x0) = (d2 (op x1 (op x0 x0)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e20244 x1 x0)) : (d2 (op x1 (op x0 x0)) x1) = (d2 (op x0 x0) x1))).trans ((e20129 x0 x1) : (d2 (op x0 x0) x1) = x1))
  intro ua ub
  exact (e20673 ua ua).symm.trans (e20673 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op x1 (op (op x0 (op (op x2 x0) x0)) (op x1 x1))))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
