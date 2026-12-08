import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 (op x1 x0)) (op x0 (op x1 x0)))) x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 (op x1 x0)) (op x0 (op x1 x0)))) x1)) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x2 (op x0 x1)) (op x1 (op x0 x1)))) x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x2 (op x0 x1)) (op x1 (op x0 x1)))) x0)) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 x3) (op (op x2 (op x0 (op x0 x3))) (op (op x0 x3) (op x0 (op x0 x3))))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op h (op (op x2 (op x0 h)) (op h (op x0 h)))) x0), (e2 x0 h x2)⟩) (op (op (op x0 x3) (op (op x2 (op x0 (op x0 x3))) (op (op x0 x3) (op x0 (op x0 x3))))) x0) x3 (e2 x0 (op x0 x3) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x0 (op (op x0 (op x1 x0)) (op x0 (op x1 x0)))) x1) := ⟨fun x0 x1 => (op (op x0 (op (op x0 (op x1 x0)) (op x0 (op x1 x0)))) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e4 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op (op x1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1)))) x0))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1)))) x0)) = x1))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e4 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op (op x0 x1) (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x1) (op x0 (op x0 x1))))) x0)).trans ((e3 x0 (op x0 x1) x1) : (op (op (op x0 x1) (op (op (op x0 x1) (op x0 (op x0 x1))) (op (op x0 x1) (op x0 (op x0 x1))))) x0) = x1))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x0 (op (op x0 (op x1 x0)) (op x0 (op x1 x0)))) := ⟨fun x0 x1 => (op x0 (op (op x0 (op x1 x0)) (op x0 (op x1 x0)))), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op x0 (op (op x0 (op x1 x0)) (op x0 (op x1 x0)))) = (d2 x0 x1) := fun x0 x1 => ((e10 x0 x1).symm : (op x0 (op (op x0 (op x1 x0)) (op x0 (op x1 x0)))) = (d2 x0 x1))
  have e12 : ∀ (x0 x1 : M), (op x0 (op (d2 x1 x0) x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e10 x1 x0)) : (op x0 (op (d2 x1 x0) x0)) = (op x0 (op (op x1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1)))) x0))).trans ((e2 x0 x1 x1) : (op x0 (op (op x1 (op (op x1 (op x0 x1)) (op x1 (op x0 x1)))) x0)) = x1))
  have e20 : ∀ (x0 x2 : M), (op (d2 (op x0 x2) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h x0) x0), (e12 x0 h)⟩) (op (d2 (op x0 x2) x0) x0) x2 (e12 x0 (op x0 x2))
  have e21 : ∀ (x0 x1 : M), (op (d2 (op x0 x1) x0) x0) = x1 := fun x0 x1 => ((e20 x0 x1) : (op (d2 (op x0 x1) x0) x0) = x1)
  have e26 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 x1 (op (d2 x0 x1) x1)).symm : (op (d2 x0 x1) x1) = (d1 (op x1 (op (d2 x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x1 x0)) : (d1 (op x1 (op (d2 x0 x1) x1)) x1) = (d1 x0 x1)))
  have e33 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op x2 (op x1 (op x0 x1)))) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 (op h (op x1 (op x0 x1)))) x0))) (e21 (op x0 x1) x2).symm) : (op x0 (op (op x1 (op x2 (op x1 (op x0 x1)))) x0)) = (op x0 (op (op x1 (op (op (d2 (op (op x0 x1) x2) (op x0 x1)) (op x0 x1)) (op x1 (op x0 x1)))) x0))).trans ((e2 x0 x1 (d2 (op (op x0 x1) x2) (op x0 x1))) : (op x0 (op (op x1 (op (op (d2 (op (op x0 x1) x2) (op x0 x1)) (op x0 x1)) (op x1 (op x0 x1)))) x0)) = x1))
  have e35 : ∀ (x0 x1 : M), (d1 x0 (d2 (op x1 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 (op x1 x0) x1))) (e21 x1 x0).symm) : (d1 x0 (d2 (op x1 x0) x1)) = (d1 (op (d2 (op x1 x0) x1) x1) (d2 (op x1 x0) x1))).trans ((e7 (d2 (op x1 x0) x1) x1) : (d1 (op (d2 (op x1 x0) x1) x1) (d2 (op x1 x0) x1)) = x1))
  have e48 : ∀ (x0 x1 : M), (op x0 (op x1 x1)) = (d2 x0 (d2 x1 x0)) := fun x0 x1 => ((((((congrArg (fun (h : M) => (op x0 (op x1 h))) (e6 x0 x1).symm) : (op x0 (op x1 x1)) = (op x0 (op x1 (op x0 (d1 x1 x0))))).trans ((congrArg (fun (h : M) => (op x0 (op x1 (op x0 h)))) (e26 x1 x0).symm) : (op x0 (op x1 (op x0 (d1 x1 x0)))) = (op x0 (op x1 (op x0 (op (d2 x1 x0) x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op h (op x0 (op (d2 x1 x0) x0))))) (e6 x0 x1).symm) : (op x0 (op x1 (op x0 (op (d2 x1 x0) x0)))) = (op x0 (op (op x0 (d1 x1 x0)) (op x0 (op (d2 x1 x0) x0)))))).trans ((congrArg (fun (h : M) => (op x0 (op (op x0 h) (op x0 (op (d2 x1 x0) x0))))) (e26 x1 x0).symm) : (op x0 (op (op x0 (d1 x1 x0)) (op x0 (op (d2 x1 x0) x0)))) = (op x0 (op (op x0 (op (d2 x1 x0) x0)) (op x0 (op (d2 x1 x0) x0)))))).trans ((e11 x0 (d2 x1 x0)) : (op x0 (op (op x0 (op (d2 x1 x0) x0)) (op x0 (op (d2 x1 x0) x0)))) = (d2 x0 (d2 x1 x0))))
  have e58 : ∀ (x0 x1 : M), (d1 (op x0 x0) (d2 (d2 x1 (d2 x0 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 x0) (d2 h x1))) (e48 x1 x0).symm) : (d1 (op x0 x0) (d2 (d2 x1 (d2 x0 x1)) x1)) = (d1 (op x0 x0) (d2 (op x1 (op x0 x0)) x1))).trans ((e35 (op x0 x0) x1) : (d1 (op x0 x0) (d2 (op x1 (op x0 x0)) x1)) = x1))
  have e91 : ∀ (x0 x2 : M), (d2 (d2 (d1 (op x0 x0) x2) (d2 x0 (d1 (op x0 x0) x2))) (d1 (op x0 x0) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 (op x0 x0) h)) (fun (h : M) => ⟨(d2 (d2 h (d2 x0 h)) h), (e58 x0 h)⟩) (d2 (d2 (d1 (op x0 x0) x2) (d2 x0 (d1 (op x0 x0) x2))) (d1 (op x0 x0) x2)) x2 (e58 x0 (d1 (op x0 x0) x2))
  obtain ⟨d3, e92⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (d2 x0 (d2 x1 x0)) x0) := ⟨fun x0 x1 => (d2 (d2 x0 (d2 x1 x0)) x0), fun x0 x1 => rfl⟩
  have e94 : ∀ (x0 x1 : M), (d1 (op x0 x0) (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 x0) h)) (e92 x1 x0)) : (d1 (op x0 x0) (d3 x1 x0)) = (d1 (op x0 x0) (d2 (d2 x1 (d2 x0 x1)) x1))).trans ((e58 x0 x1) : (d1 (op x0 x0) (d2 (d2 x1 (d2 x0 x1)) x1)) = x1))
  have e95 : ∀ (x0 x1 : M), (d3 (d1 (op x0 x0) x1) x0) = x1 := fun x0 x1 => (((e92 (d1 (op x0 x0) x1) x0) : (d3 (d1 (op x0 x0) x1) x0) = (d2 (d2 (d1 (op x0 x0) x1) (d2 x0 (d1 (op x0 x0) x1))) (d1 (op x0 x0) x1))).trans ((e91 x0 x1) : (d2 (d2 (d1 (op x0 x0) x1) (d2 x0 (d1 (op x0 x0) x1))) (d1 (op x0 x0) x1)) = x1))
  have e103 : ∀ (x0 x1 : M), (op x0 x0) = (op (d3 x1 x0) x1) := fun x0 x1 => (((e6 (d3 x1 x0) (op x0 x0)).symm : (op x0 x0) = (op (d3 x1 x0) (d1 (op x0 x0) (d3 x1 x0)))).trans ((congrArg (fun (h : M) => (op (d3 x1 x0) h)) (e94 x0 x1)) : (op (d3 x1 x0) (d1 (op x0 x0) (d3 x1 x0))) = (op (d3 x1 x0) x1)))
  have e139 : ∀ (x0 x1 x2 : M), (d3 (d1 (op (d3 x0 x1) x0) x2) x1) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d3 (d1 h x2) x1)) (e103 x1 x0).symm) : (d3 (d1 (op (d3 x0 x1) x0) x2) x1) = (d3 (d1 (op x1 x1) x2) x1)).trans ((e95 x1 x2) : (d3 (d1 (op x1 x1) x2) x1) = x2))
  obtain ⟨d4, e160⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (d1 (op (d3 x0 x1) x0) x0) := ⟨fun x0 x1 => (d1 (op (d3 x0 x1) x0) x0), fun x0 x1 => rfl⟩
  have e161 : ∀ (x0 x1 : M), (d1 (op (d3 x0 x1) x0) x0) = (d4 x0 x1) := fun x0 x1 => ((e160 x0 x1).symm : (d1 (op (d3 x0 x1) x0) x0) = (d4 x0 x1))
  have e162 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e160 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (d1 (op (d3 x0 x1) x0) x0) x1)).trans ((e139 x0 x1 x0) : (d3 (d1 (op (d3 x0 x1) x0) x0) x1) = x0))
  have e169 : ∀ (x0 x1 : M), (op x0 x0) = (op x1 (d4 x1 x0)) := fun x0 x1 => (((e103 x0 (d4 x1 x0)) : (op x0 x0) = (op (d3 (d4 x1 x0) x0) (d4 x1 x0))).trans ((congrArg (fun (h : M) => (op h (d4 x1 x0))) (e162 x1 x0)) : (op (d3 (d4 x1 x0) x0) (d4 x1 x0)) = (op x1 (d4 x1 x0))))
  have e178 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = (op x0 (d4 x0 x1)) := fun x0 x1 => (((e6 x0 (op (d3 x0 x1) x0)).symm : (op (d3 x0 x1) x0) = (op x0 (d1 (op (d3 x0 x1) x0) x0))).trans ((congrArg (fun (h : M) => (op x0 h)) (e161 x0 x1)) : (op x0 (d1 (op (d3 x0 x1) x0) x0)) = (op x0 (d4 x0 x1))))
  have e201 : ∀ (x0 x1 x2 : M), (d2 x0 (d2 x1 x0)) = (op x0 (op x2 (d4 x2 x1))) := fun x0 x1 x2 => (((e48 x0 x1).symm : (d2 x0 (d2 x1 x0)) = (op x0 (op x1 x1))).trans ((congrArg (fun (h : M) => (op x0 h)) (e169 x1 x2)) : (op x0 (op x1 x1)) = (op x0 (op x2 (d4 x2 x1)))))
  have e1861 : ∀ (x0 x1 x2 : M), (op x0 (op (d2 x1 (d2 x2 x1)) x0)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op x0 (op h x0))) (e201 x1 x2 (op x1 (op x0 x1)))) : (op x0 (op (d2 x1 (d2 x2 x1)) x0)) = (op x0 (op (op x1 (op (op x1 (op x0 x1)) (d4 (op x1 (op x0 x1)) x2))) x0))).trans ((congrArg (fun (h : M) => (op x0 (op (op x1 h) x0))) (e178 (op x1 (op x0 x1)) x2).symm) : (op x0 (op (op x1 (op (op x1 (op x0 x1)) (d4 (op x1 (op x0 x1)) x2))) x0)) = (op x0 (op (op x1 (op (d3 (op x1 (op x0 x1)) x2) (op x1 (op x0 x1)))) x0)))).trans ((e33 x0 x1 (d3 (op x1 (op x0 x1)) x2)) : (op x0 (op (op x1 (op (d3 (op x1 (op x0 x1)) x2) (op x1 (op x0 x1)))) x0)) = x1))
  have e1886 : ∀ (x0 x2 x3 : M), (op (d2 (op x0 x3) (d2 x2 (op x0 x3))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d2 h (d2 x2 h)) x0), (e1861 x0 h x2)⟩) (op (d2 (op x0 x3) (d2 x2 (op x0 x3))) x0) x3 (e1861 x0 (op x0 x3) x2)
  have e1887 : ∀ (x0 x1 x2 : M), (op (d2 (op x0 x1) (d2 x2 (op x0 x1))) x0) = x1 := fun x0 x1 x2 => ((e1886 x0 x2 x1) : (op (d2 (op x0 x1) (d2 x2 (op x0 x1))) x0) = x1)
  have e1990 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 x2) x0)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x1 h) x0))) (e1887 (op x1 (op x0 x1)) x2 x0).symm) : (op x0 (op (op x1 x2) x0)) = (op x0 (op (op x1 (op (d2 (op (op x1 (op x0 x1)) x2) (d2 x0 (op (op x1 (op x0 x1)) x2))) (op x1 (op x0 x1)))) x0))).trans ((e33 x0 x1 (d2 (op (op x1 (op x0 x1)) x2) (d2 x0 (op (op x1 (op x0 x1)) x2)))) : (op x0 (op (op x1 (op (d2 (op (op x1 (op x0 x1)) x2) (d2 x0 (op (op x1 (op x0 x1)) x2))) (op x1 (op x0 x1)))) x0)) = x1))
  have e2224 : ∀ (x0 x1 x2 : M), (op x0 (op x1 x0)) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h x0))) (e6 x2 x1).symm) : (op x0 (op x1 x0)) = (op x0 (op (op x2 (d1 x1 x2)) x0))).trans ((e1990 x0 x2 (d1 x1 x2)) : (op x0 (op (op x2 (d1 x1 x2)) x0)) = x2))
  intro ua ub
  exact (e2224 ua ua ua).symm.trans (e2224 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x2 (op x1 x0)) (op x0 (op x1 x0)))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
