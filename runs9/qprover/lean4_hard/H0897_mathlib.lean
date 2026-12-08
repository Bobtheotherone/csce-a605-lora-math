import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op x1 (op (op x0 x2) (op x2 (op x2 x3))))) x2)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op x1 (op (op x0 x2) (op x2 (op x2 x3))))) x2) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 (op x2 x3))))) x2) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 (op x2 x3))))) x2) = x1)
  have e7 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op x4 x2)) (op x0 (op (op (op x4 x2) x2) (op x2 (op x2 x3))))) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op (op x0 h) (op x0 (op (op h x2) (op x2 (op x2 x3))))), (e4 x0 h x2 x3)⟩) (op (op x0 (op x4 x2)) (op x0 (op (op (op x4 x2) x2) (op x2 (op x2 x3))))) x4 (e4 x0 (op x4 x2) x2 x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x1 x0))))) := ⟨fun x0 x1 => (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x1 x0))))), fun x0 x1 => rfl⟩
  have e9 : ∀ (x0 x1 : M), (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x1 x0))))) = (d1 x0 x1) := fun x0 x1 => ((e8 x0 x1).symm : (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x1 x0))))) = (d1 x0 x1))
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x1 x0))))) x1)).trans ((e4 x0 x0 x1 x0) : (op (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x1 x0))))) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op (op (op x0 x1) x1) (op x1 (op x1 (op x0 x1))))))).trans ((e7 (op x0 x1) x1 (op x0 x1) x0) : (op (op (op x0 x1) (op x0 x1)) (op (op x0 x1) (op (op (op x0 x1) x1) (op x1 (op x1 (op x0 x1)))))) = x0))
  have e15 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x2 x3))))) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op h (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x2 x3))))) x2)) (e10 x0 x1).symm) : (op (op x0 (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x2 x3))))) x2) = (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x2 x3))))) x2)).trans ((e4 (d1 x0 x1) x1 x2 x3) : (op (op (op (d1 x0 x1) x1) (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x2 x3))))) x2) = x1))
  obtain ⟨d2, e37⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op (d1 x1 x0) (op (op x0 x2) (op x2 (op x2 x0)))) := ⟨fun x0 x1 x2 => (op (d1 x1 x0) (op (op x0 x2) (op x2 (op x2 x0)))), fun x0 x1 x2 => rfl⟩
  have e39 : ∀ (x0 x1 x2 : M), (op (op x0 (d2 x1 x0 x2)) x2) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 h) x2)) (e37 x1 x0 x2)) : (op (op x0 (d2 x1 x0 x2)) x2) = (op (op x0 (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x2 x1))))) x2)).trans ((e15 x0 x1 x2 x1) : (op (op x0 (op (d1 x0 x1) (op (op x1 x2) (op x2 (op x2 x1))))) x2) = x1))
  have e50 : ∀ (x0 x2 x3 : M), (op x0 (d2 (op x3 x2) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x2)) (fun (h : M) => ⟨(op x0 (d2 h x0 x2)), (e39 x0 h x2)⟩) (op x0 (d2 (op x3 x2) x0 x2)) x3 (e39 x0 (op x3 x2) x2)
  have e51 : ∀ (x0 x1 x2 : M), (op x0 (d2 (op x1 x2) x0 x2)) = x1 := fun x0 x1 x2 => ((e50 x0 x2 x1) : (op x0 (d2 (op x1 x2) x0 x2)) = x1)
  have e79 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 x3)))) x2) = x1 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 h)))) x2)) (e51 x2 x3 x0).symm) : (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 x3)))) x2) = (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 (op x2 (d2 (op x3 x0) x2 x0)))))) x2)).trans ((e4 x0 x1 x2 (d2 (op x3 x0) x2 x0)) : (op (op (op x0 x1) (op x0 (op (op x1 x2) (op x2 (op x2 (d2 (op x3 x0) x2 x0)))))) x2) = x1))
  have e80 : ∀ (x0 x1 x2 : M), (d1 x0 (d2 (op x0 x1) x2 x1)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x2 x1))) (e51 x2 x0 x1).symm) : (d1 x0 (d2 (op x0 x1) x2 x1)) = (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1))).trans ((e11 x2 (d2 (op x0 x1) x2 x1)) : (d1 (op x2 (d2 (op x0 x1) x2 x1)) (d2 (op x0 x1) x2 x1)) = x2))
  have e113 : ∀ (x0 x1 x3 : M), (d2 (op x0 x1) (d1 x0 x3) x1) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d1 x0 h)) (fun (h : M) => ⟨(d2 (op x0 x1) h x1), (e80 x0 x1 h)⟩) (d2 (op x0 x1) (d1 x0 x3) x1) x3 (e80 x0 x1 (d1 x0 x3))
  obtain ⟨d3, e114⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d2 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e116 : ∀ (x0 x1 : M), (d1 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e114 x1 x0)) : (d1 x0 (d3 x1 x0)) = (d1 x0 (d2 (op x0 x1) x1 x1))).trans ((e80 x0 x1 x1) : (d1 x0 (d2 (op x0 x1) x1 x1)) = x1))
  have e117 : ∀ (x0 x1 : M), (d3 (d1 x0 x1) x0) = x1 := fun x0 x1 => (((e114 (d1 x0 x1) x0) : (d3 (d1 x0 x1) x0) = (d2 (op x0 (d1 x0 x1)) (d1 x0 x1) (d1 x0 x1))).trans ((e113 x0 (d1 x0 x1) x1) : (d2 (op x0 (d1 x0 x1)) (d1 x0 x1) (d1 x0 x1)) = x1))
  have e128 : ∀ (x0 x1 : M), (d3 x0 (op x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (op x0 x1))) (e11 x0 x1).symm) : (d3 x0 (op x0 x1)) = (d3 (d1 (op x0 x1) x1) (op x0 x1))).trans ((e117 (op x0 x1) x1) : (d3 (d1 (op x0 x1) x1) (op x0 x1)) = x1))
  have e221 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 (d1 x1 x2))) x1) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 h)) x1)) (e9 x1 x2).symm) : (op (op (op x0 x1) (op x0 (d1 x1 x2))) x1) = (op (op (op x0 x1) (op x0 (op (op x1 x1) (op x1 (op (op x1 x2) (op x2 (op x2 x1))))))) x1)).trans ((e79 x0 x1 x1 (op (op x1 x2) (op x2 (op x2 x1)))) : (op (op (op x0 x1) (op x0 (op (op x1 x1) (op x1 (op (op x1 x2) (op x2 (op x2 x1))))))) x1) = x1))
  have e263 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) (op x0 x2)) x1) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op x0 x1) (op x0 h)) x1)) (e116 x1 x2).symm) : (op (op (op x0 x1) (op x0 x2)) x1) = (op (op (op x0 x1) (op x0 (d1 x1 (d3 x2 x1)))) x1)).trans ((e221 x0 x1 (d3 x2 x1)) : (op (op (op x0 x1) (op x0 (d1 x1 (d3 x2 x1)))) x1) = x1))
  have e282 : ∀ (x0 x1 : M), (op (d1 x0 x1) x0) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x0)) (e9 x0 x1).symm) : (op (d1 x0 x1) x0) = (op (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x1 x0))))) x0)).trans ((e263 x0 x0 (op (op x0 x1) (op x1 (op x1 x0)))) : (op (op (op x0 x0) (op x0 (op (op x0 x1) (op x1 (op x1 x0))))) x0) = x0))
  have e331 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => ((((e117 x1 x0).symm : x0 = (d3 (d1 x1 x0) x1)).trans ((congrArg (fun (h : M) => (d3 (d1 x1 x0) h)) (e282 x1 x0).symm) : (d3 (d1 x1 x0) x1) = (d3 (d1 x1 x0) (op (d1 x1 x0) x1)))).trans ((e128 (d1 x1 x0) x1) : (d3 (d1 x1 x0) (op (d1 x1 x0) x1)) = x1))
  intro ua ub
  exact (e331 ua ua).symm.trans (e331 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 x0) (op x1 (op (op x0 x2) (op x2 (op x2 x3))))) x2)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
