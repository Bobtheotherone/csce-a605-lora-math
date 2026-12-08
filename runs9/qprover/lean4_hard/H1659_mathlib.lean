import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x2 x0) (op (op (op x2 x3) x0) x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x2 x0) (op (op (op x2 x3) x0) x0)) x1))) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op x1 x2) (op (op (op x1 x3) x2) x2)) x0))) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op x0 (op x0 (op (op (op x1 x2) (op (op (op x1 x3) x2) x2)) x0))) = x2)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x2) x0) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x2) x0) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x2) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e8 x2 x0 x1).symm : (op (op (op x0 x1) x2) x2) = (d1 x2 x0 x1))
  have e37 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op x1 x2) (d1 x2 x1 x3)) x0))) = x2 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op x0 (op x0 (op (op (op x1 x2) h) x0)))) (e9 x1 x3 x2).symm) : (op x0 (op x0 (op (op (op x1 x2) (d1 x2 x1 x3)) x0))) = (op x0 (op x0 (op (op (op x1 x2) (op (op (op x1 x3) x2) x2)) x0)))).trans ((e4 x0 x1 x2 x3) : (op x0 (op x0 (op (op (op x1 x2) (op (op (op x1 x3) x2) x2)) x0))) = x2))
  have e38 : ∀ (x0 x1 x3 x4 : M), (op x0 (op (op (op x1 (op x0 x4)) (d1 (op x0 x4) x1 x3)) x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op x1 h) (d1 h x1 x3)) x0)), (e37 x0 x1 h x3)⟩) (op x0 (op (op (op x1 (op x0 x4)) (d1 (op x0 x4) x1 x3)) x0)) x4 (e37 x0 x1 (op x0 x4) x3)
  obtain ⟨d2, e39⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op (op x0 x0) (d1 x0 x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op x0 x0) (d1 x0 x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e41 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e39 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op x0 (op (op (op x1 x1) (d1 x1 x1 x1)) x0)))).trans ((e37 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op x1 x1) (d1 x1 x1 x1)) x0))) = x1))
  have e42 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e39 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op x0 (op (op (op (op x0 x1) (op x0 x1)) (d1 (op x0 x1) (op x0 x1) (op x0 x1))) x0))).trans ((e38 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op (op x0 x1) (op x0 x1)) (d1 (op x0 x1) (op x0 x1) (op x0 x1))) x0)) = x1))
  have e50 : ∀ (x0 x1 x3 x4 : M), (op (op x1 (op x0 (op x0 (op x4 x0)))) (d1 (op x0 (op x0 (op x4 x0))) x1 x3)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op (op x1 h) (d1 h x1 x3)), (e37 x0 x1 h x3)⟩) (op (op x1 (op x0 (op x0 (op x4 x0)))) (d1 (op x0 (op x0 (op x4 x0))) x1 x3)) x4 (e37 x0 x1 (op x0 (op x0 (op x4 x0))) x3)
  obtain ⟨d4, e51⟩ : ∃ d4 : M → M, ∀ (x0 : M), (d4 x0) = (op (op x0 x0) (d1 x0 x0 x0)) := ⟨fun x0 => (op (op x0 x0) (d1 x0 x0 x0)), fun x0 => rfl⟩
  have e53 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d4 x1) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e51 x1)) : (op x0 (op x0 (op (d4 x1) x0))) = (op x0 (op x0 (op (op (op x1 x1) (d1 x1 x1 x1)) x0)))).trans ((e37 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op x1 x1) (d1 x1 x1 x1)) x0))) = x1))
  have e54 : ∀ (x0 x1 : M), (d4 (op x0 (op x0 (op x1 x0)))) = x1 := fun x0 x1 => (((e51 (op x0 (op x0 (op x1 x0)))) : (d4 (op x0 (op x0 (op x1 x0)))) = (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))) (d1 (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))).trans ((e50 x0 (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))) x1) : (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))) (d1 (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) = x1))
  have e73 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d1 x1 x2 (d2 x0 x2)) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e41 x2 x0).symm) : (op (op x0 x1) x1) = (op (op (op x2 (d2 x0 x2)) x1) x1)).trans ((e9 x2 (d2 x0 x2) x1) : (op (op (op x2 (d2 x0 x2)) x1) x1) = (d1 x1 x2 (d2 x0 x2))))
  have e117 : ∀ (x0 x2 : M), (op (d4 (op x0 (op x0 x2))) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d4 h) x0), (e53 x0 h)⟩) (op (d4 (op x0 (op x0 x2))) x0) x2 (e53 x0 (op x0 (op x0 x2)))
  have e118 : ∀ (x0 x1 : M), (op (d4 (op x0 (op x0 x1))) x0) = x1 := fun x0 x1 => ((e117 x0 x1) : (op (d4 (op x0 (op x0 x1))) x0) = x1)
  have e147 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (d1 x1 x0 x2)) = (d4 x1) := fun x0 x1 x2 => (((e54 x0 (op (op x0 x1) (d1 x1 x0 x2))).symm : (op (op x0 x1) (d1 x1 x0 x2)) = (d4 (op x0 (op x0 (op (op (op x0 x1) (d1 x1 x0 x2)) x0))))).trans ((congrArg (fun (h : M) => (d4 h)) (e37 x0 x0 x1 x2)) : (d4 (op x0 (op x0 (op (op (op x0 x1) (d1 x1 x0 x2)) x0)))) = (d4 x1)))
  have e239 : ∀ (x0 x1 : M), (d2 x0 (d4 (op x1 (op x1 x0)))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (d4 (op x1 (op x1 x0))))) (e118 x1 x0).symm) : (d2 x0 (d4 (op x1 (op x1 x0)))) = (d2 (op (d4 (op x1 (op x1 x0))) x1) (d4 (op x1 (op x1 x0))))).trans ((e42 (d4 (op x1 (op x1 x0))) x1) : (d2 (op (d4 (op x1 (op x1 x0))) x1) (d4 (op x1 (op x1 x0)))) = x1))
  obtain ⟨d6, e332⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d4 (op x0 (op x0 x1))) := ⟨fun x0 x1 => (d4 (op x0 (op x0 x1))), fun x0 x1 => rfl⟩
  have e334 : ∀ (x0 x1 : M), (d2 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e332 x1 x0)) : (d2 x0 (d6 x1 x0)) = (d2 x0 (d4 (op x1 (op x1 x0))))).trans ((e239 x0 x1) : (d2 x0 (d4 (op x1 (op x1 x0)))) = x1))
  have e346 : ∀ (x0 x1 : M), (op (d6 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d6 x0 x1) h)) (e334 x1 x0).symm) : (op (d6 x0 x1) x0) = (op (d6 x0 x1) (d2 x1 (d6 x0 x1)))).trans ((e41 (d6 x0 x1) x1) : (op (d6 x0 x1) (d2 x1 (d6 x0 x1))) = x1))
  have e672 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (d2 (d4 x0) (op x1 x0)) := fun x0 x1 x2 => (((e42 (op x1 x0) (d1 x0 x1 x2)).symm : (d1 x0 x1 x2) = (d2 (op (op x1 x0) (d1 x0 x1 x2)) (op x1 x0))).trans ((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e147 x1 x0 x2)) : (d2 (op (op x1 x0) (d1 x0 x1 x2)) (op x1 x0)) = (d2 (d4 x0) (op x1 x0))))
  have e1239 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d2 (d4 x1) (op x2 x1)) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x1)) (e346 x1 x0).symm) : (op x0 x1) = (op (op (d6 x1 x0) x1) x1)).trans ((e73 (d6 x1 x0) x1 x2) : (op (op (d6 x1 x0) x1) x1) = (d1 x1 x2 (d2 (d6 x1 x0) x2)))).trans ((e672 x1 x2 (d2 (d6 x1 x0) x2)) : (d1 x1 x2 (d2 (d6 x1 x0) x2)) = (d2 (d4 x1) (op x2 x1))))
  have e1304 : ∀ (x0 x1 x2 : M), (d2 (d4 x0) (op x1 x0)) = x2 := fun x0 x1 x2 => (((e1239 (d6 x0 x2) x0 x1).symm : (d2 (d4 x0) (op x1 x0)) = (op (d6 x0 x2) x0)).trans ((e346 x0 x2) : (op (d6 x0 x2) x0) = x2))
  intro ua ub
  exact (e1304 ua ua ua).symm.trans (e1304 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op x2 x0) (op (op (op x2 x3) x0) x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
