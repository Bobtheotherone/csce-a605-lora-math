import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op x1 (op (op x0 (op x2 x2)) (op x2 x3)))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op x1 (op (op x0 (op x2 x2)) (op x2 x3)))) x2) := e0
  have e6 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x0 (op (op x1 (op x2 x2)) (op x2 x3)))) x2) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 x1) (op x0 (op (op x1 (op x2 x2)) (op x2 x3)))) x2) = x1)
  have e11 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x4 x2)) (op x0 (op (op (op x4 x2) (op x2 x2)) (op x2 x3)))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op x0 h) (op x0 (op (op h (op x2 x2)) (op x2 x3)))), (e6 x0 h x2 x3)⟩) (op (op x0 (op x4 x2)) (op x0 (op (op (op x4 x2) (op x2 x2)) (op x2 x3)))) x4 (e6 x0 (op x4 x2) x2 x3)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) := ⟨fun x0 x1 => (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))), fun x0 x1 => rfl⟩
  have e14 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e12 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1)).trans ((e6 x0 x0 x1 x0) : (op (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1) = x0))
  have e15 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e12 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op (op (op x0 x1) (op x1 x1)) (op x1 (op x0 x1)))))).trans ((e11 (op x0 x1) x1 (op x0 x1) x0) : (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op (op (op x0 x1) (op x1 x1)) (op x1 (op x0 x1))))) = x0))
  have e16 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op x1 x2)) (op x0 (op (op (op x1 x2) (op x2 x2)) (op x2 x3)))) = x1 := fun x0 x1 x2 x3 => ((e11 x0 x2 x3 x1) : (op (op x0 (op x1 x2)) (op x0 (op (op (op x1 x2) (op x2 x2)) (op x2 x3)))) = x1)
  have e33 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x0 x1)) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 h)) x1)) (e16 x1 x1 x1 x0).symm) : (op (op (op x0 x1) (op x0 x1)) x1) = (op (op (op x0 x1) (op x0 (op (op x1 (op x1 x1)) (op x1 (op (op (op x1 x1) (op x1 x1)) (op x1 x0)))))) x1)).trans ((e6 x0 x1 x1 (op (op (op x1 x1) (op x1 x1)) (op x1 x0))) : (op (op (op x0 x1) (op x0 (op (op x1 (op x1 x1)) (op x1 (op (op (op x1 x1) (op x1 x1)) (op x1 x0)))))) x1) = x1))
  have e42 : ∀ (x0 x1 : M), (op (op x0 x0) x1) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (op (op x0 h) x1)) (e6 x0 x0 x1 x0).symm) : (op (op x0 x0) x1) = (op (op x0 (op (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1)) x1)).trans ((congrArg (fun (h : M) => (op (op h (op (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1)) x1)) (e6 x0 x0 x1 x0).symm) : (op (op x0 (op (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1)) x1) = (op (op (op (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1) (op (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1)) x1))).trans ((e33 (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1) : (op (op (op (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1) (op (op (op x0 x0) (op x0 (op (op x0 (op x1 x1)) (op x1 x0)))) x1)) x1) = x1))
  have e47 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x1)) = (d1 x1 x1) := fun x0 x1 => (((e15 (op (op x0 x1) (op x0 x1)) x1).symm : (op (op x0 x1) (op x0 x1)) = (d1 (op (op (op x0 x1) (op x0 x1)) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e33 x0 x1)) : (d1 (op (op (op x0 x1) (op x0 x1)) x1) x1) = (d1 x1 x1)))
  have e59 : ∀ (x0 x1 : M), (op x0 x0) = (d1 x1 x1) := fun x0 x1 => (((e15 (op x0 x0) x1).symm : (op x0 x0) = (d1 (op (op x0 x0) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e42 x0 x1)) : (d1 (op (op x0 x0) x1) x1) = (d1 x1 x1)))
  have e62 : ∀ (x0 x1 x2 : M), (op (op x0 (op x1 x1)) (op x0 (op x1 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x1 x1)) (op x0 h))) (e42 (op x1 x1) (op x1 x2)).symm) : (op (op x0 (op x1 x1)) (op x0 (op x1 x2))) = (op (op x0 (op x1 x1)) (op x0 (op (op (op x1 x1) (op x1 x1)) (op x1 x2))))).trans ((e16 x0 x1 x1 x2) : (op (op x0 (op x1 x1)) (op x0 (op (op (op x1 x1) (op x1 x1)) (op x1 x2)))) = x1))
  have e70 : ∀ (x0 x1 : M), (d1 (d1 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e59 x1 x0).symm) : (d1 (d1 x0 x0) x1) = (d1 (op x1 x1) x1)).trans ((e15 x1 x1) : (d1 (op x1 x1) x1) = x1))
  have e78 : ∀ (x0 x1 : M), (op (d1 x0 x0) x1) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e59 x0 x0).symm) : (op (d1 x0 x0) x1) = (op (op x0 x0) x1)).trans ((e42 x0 x1) : (op (op x0 x0) x1) = x1))
  have e104 : ∀ (x0 : M), (op x0 x0) = (d1 x0 x0) := fun x0 => (((e42 x0 (op x0 x0)).symm : (op x0 x0) = (op (op x0 x0) (op x0 x0))).trans ((e47 x0 x0) : (op (op x0 x0) (op x0 x0)) = (d1 x0 x0)))
  have e106 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x1)) (op x0 (op x1 x2))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) (op x0 (op x1 x2)))) (e104 x1).symm) : (op (op x0 (d1 x1 x1)) (op x0 (op x1 x2))) = (op (op x0 (op x1 x1)) (op x0 (op x1 x2)))).trans ((e62 x0 x1 x2) : (op (op x0 (op x1 x1)) (op x0 (op x1 x2))) = x1))
  have e112 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((((e78 x0 (op x0 x1)).symm : (op x0 x1) = (op (d1 x0 x0) (op x0 x1))).trans ((congrArg (fun (h : M) => (op (d1 x0 x0) h)) (e78 x0 (op x0 x1)).symm) : (op (d1 x0 x0) (op x0 x1)) = (op (d1 x0 x0) (op (d1 x0 x0) (op x0 x1))))).trans ((congrArg (fun (h : M) => (op h (op (d1 x0 x0) (op x0 x1)))) (e78 x0 (d1 x0 x0)).symm) : (op (d1 x0 x0) (op (d1 x0 x0) (op x0 x1))) = (op (op (d1 x0 x0) (d1 x0 x0)) (op (d1 x0 x0) (op x0 x1))))).trans ((e106 (d1 x0 x0) x0 x1) : (op (op (d1 x0 x0) (d1 x0 x0)) (op (d1 x0 x0) (op x0 x1))) = x0))
  have e117 : ∀ (x0 x1 : M), (d1 x0 x1) = x0 := fun x0 x1 => (((e112 (d1 x0 x1) x1).symm : (d1 x0 x1) = (op (d1 x0 x1) x1)).trans ((e14 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e118 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e117 x0 x1).symm : x0 = (d1 x0 x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e117 x0 x0).symm) : (d1 x0 x1) = (d1 (d1 x0 x0) x1))).trans ((e70 x0 x1) : (d1 (d1 x0 x0) x1) = x1))
  intro ua ub
  exact (e118 ua ua).symm.trans (e118 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op x1 (op (op x0 (op x2 x2)) (op x2 x3)))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
