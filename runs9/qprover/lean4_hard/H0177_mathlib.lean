import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x0)) x2) (op (op x1 x0) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x0)) x2) (op (op x1 x0) x0)) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 (op x0 x1)) x2) (op (op x0 x1) x1)) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op x0 (op x0 x1)) x2) (op (op x0 x1) x1)) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op x0 (op x0 (op x3 x0))) x2) (op (op x0 (op x3 x0)) (op x3 x0))) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op x0 (op x0 h)) x2) (op (op x0 h) h)), (e2 x0 h x2)⟩) (op (op (op x0 (op x0 (op x3 x0))) x2) (op (op x0 (op x3 x0)) (op x3 x0))) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op x1 (op x1 x0)) x0) (op (op x1 x0) x0)) := ⟨fun x0 x1 => (op (op (op x1 (op x1 x0)) x0) (op (op x1 x0) x0)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op x1 (op x1 x0)) x0) (op (op x1 x0) x0)) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op x1 (op x1 x0)) x0) (op (op x1 x0) x0)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op x1 (op x1 (op x0 x1))) (op x0 x1)) (op (op x1 (op x0 x1)) (op x0 x1)))).trans ((e3 x1 (op x0 x1) x0) : (op (op (op x1 (op x1 (op x0 x1))) (op x0 x1)) (op (op x1 (op x0 x1)) (op x0 x1))) = x0))
  have e11 : ∀ (x0 x1 x2 : M), (op (op (op (op (d1 x0 x1) x0) x2) (op x0 x1)) (d1 x0 x1)) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op (op (op (d1 x0 x1) x0) x2) (op h x1)) (d1 x0 x1))) (e6 x0 x1).symm) : (op (op (op (op (d1 x0 x1) x0) x2) (op x0 x1)) (d1 x0 x1)) = (op (op (op (op (d1 x0 x1) x0) x2) (op (op (d1 x0 x1) x1) x1)) (d1 x0 x1))).trans ((congrArg (fun (h : M) => (op (op (op (op (d1 x0 x1) h) x2) (op (op (d1 x0 x1) x1) x1)) (d1 x0 x1))) (e6 x0 x1).symm) : (op (op (op (op (d1 x0 x1) x0) x2) (op (op (d1 x0 x1) x1) x1)) (d1 x0 x1)) = (op (op (op (op (d1 x0 x1) (op (d1 x0 x1) x1)) x2) (op (op (d1 x0 x1) x1) x1)) (d1 x0 x1)))).trans ((e2 (d1 x0 x1) x1 x2) : (op (op (op (op (d1 x0 x1) (op (d1 x0 x1) x1)) x2) (op (op (d1 x0 x1) x1) x1)) (d1 x0 x1)) = x1))
  have e26 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op x0 x0)) (d1 x0 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op h x1) (op x0 x0)) (d1 x0 x0))) (e6 x0 x0).symm) : (op (op (op x0 x1) (op x0 x0)) (d1 x0 x0)) = (op (op (op (op (d1 x0 x0) x0) x1) (op x0 x0)) (d1 x0 x0))).trans ((e11 x0 x0 x1) : (op (op (op (op (d1 x0 x0) x0) x1) (op x0 x0)) (d1 x0 x0)) = x0))
  have e33 : ∀ (x0 x1 : M), (op (op x0 x1) (op x0 x0)) = (d1 x0 (d1 x0 x0)) := fun x0 x1 => (((e7 (op (op x0 x1) (op x0 x0)) (d1 x0 x0)).symm : (op (op x0 x1) (op x0 x0)) = (d1 (op (op (op x0 x1) (op x0 x0)) (d1 x0 x0)) (d1 x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (d1 x0 x0))) (e26 x0 x1)) : (d1 (op (op (op x0 x1) (op x0 x0)) (d1 x0 x0)) (d1 x0 x0)) = (d1 x0 (d1 x0 x0))))
  have e38 : ∀ (x0 x1 : M), (op (op (d1 x0 (d1 x0 x0)) (op (op x0 x1) x1)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h (op (op x0 x1) x1)) x0)) (e33 x0 (op x0 x1)).symm) : (op (op (d1 x0 (d1 x0 x0)) (op (op x0 x1) x1)) x0) = (op (op (op (op x0 (op x0 x1)) (op x0 x0)) (op (op x0 x1) x1)) x0)).trans ((e2 x0 x1 (op x0 x0)) : (op (op (op (op x0 (op x0 x1)) (op x0 x0)) (op (op x0 x1) x1)) x0) = x1))
  have e42 : ∀ (x0 x1 : M), (op x0 x1) = (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)) := fun x0 x1 => (((e7 (op x0 x1) (op x0 x0)).symm : (op x0 x1) = (d1 (op (op x0 x1) (op x0 x0)) (op x0 x0))).trans ((congrArg (fun (h : M) => (d1 h (op x0 x0))) (e33 x0 x1)) : (d1 (op (op x0 x1) (op x0 x0)) (op x0 x0)) = (d1 (d1 x0 (d1 x0 x0)) (op x0 x0))))
  have e55 : ∀ (x0 x1 : M), (d1 (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e42 x0 x1).symm) : (d1 (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)) x1) = (d1 (op x0 x1) x1)).trans ((e7 x0 x1) : (d1 (op x0 x1) x1) = x0))
  have e76 : ∀ (x1 x2 : M), (d1 (d1 (d1 x2 x1) (d1 (d1 x2 x1) (d1 x2 x1))) (op (d1 x2 x1) (d1 x2 x1))) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d1 h x1)) (fun (h : M) => ⟨(d1 (d1 h (d1 h h)) (op h h)), (e55 h x1)⟩) (d1 (d1 (d1 x2 x1) (d1 (d1 x2 x1) (d1 x2 x1))) (op (d1 x2 x1) (d1 x2 x1))) x2 (e55 (d1 x2 x1) x1)
  obtain ⟨d2, e77⟩ : ∃ d2 : M → M, ∀ (x0 : M), (d2 x0) = (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)) := ⟨fun x0 => (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)), fun x0 => rfl⟩
  have e78 : ∀ (x0 : M), (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)) = (d2 x0) := fun x0 => ((e77 x0).symm : (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)) = (d2 x0))
  have e79 : ∀ (x0 x1 : M), (d1 (d2 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h x1)) (e77 x0)) : (d1 (d2 x0) x1) = (d1 (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)) x1)).trans ((e55 x0 x1) : (d1 (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)) x1) = x0))
  have e80 : ∀ (x0 x1 : M), (d2 (d1 x0 x1)) = x0 := fun x0 x1 => (((e77 (d1 x0 x1)) : (d2 (d1 x0 x1)) = (d1 (d1 (d1 x0 x1) (d1 (d1 x0 x1) (d1 x0 x1))) (op (d1 x0 x1) (d1 x0 x1)))).trans ((e76 x1 x0) : (d1 (d1 (d1 x0 x1) (d1 (d1 x0 x1) (d1 x0 x1))) (op (d1 x0 x1) (d1 x0 x1))) = x0))
  have e90 : ∀ (x0 x1 : M), (op x0 x1) = (d2 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e79 x0 x1).symm) : (op x0 x1) = (op (d1 (d2 x0) x1) x1)).trans ((e6 (d2 x0) x1) : (op (d1 (d2 x0) x1) x1) = (d2 x0)))
  have e97 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e80 x0 x2).symm) : (d1 x0 x1) = (d1 (d2 (d1 x0 x2)) x1)).trans ((e79 (d1 x0 x2) x1) : (d1 (d2 (d1 x0 x2)) x1) = (d1 x0 x2)))
  have e103 : ∀ (x0 : M), (d1 x0 (d1 x0 x0)) = (d2 (d2 x0)) := fun x0 => (((e80 (d1 x0 (d1 x0 x0)) (op x0 x0)).symm : (d1 x0 (d1 x0 x0)) = (d2 (d1 (d1 x0 (d1 x0 x0)) (op x0 x0)))).trans ((congrArg (fun (h : M) => (d2 h)) (e78 x0)) : (d2 (d1 (d1 x0 (d1 x0 x0)) (op x0 x0))) = (d2 (d2 x0))))
  have e104 : ∀ (x0 : M), (d2 (d2 (d2 x0))) = x0 := fun x0 => (((e103 (d2 x0)).symm : (d2 (d2 (d2 x0))) = (d1 (d2 x0) (d1 (d2 x0) (d2 x0)))).trans ((e79 x0 (d1 (d2 x0) (d2 x0))) : (d1 (d2 x0) (d1 (d2 x0) (d2 x0))) = x0))
  have e105 : ∀ (x0 x1 : M), (d1 x0 x1) = (d2 (d2 x0)) := fun x0 x1 => (((e97 x0 (d1 x0 x0) x1).symm : (d1 x0 x1) = (d1 x0 (d1 x0 x0))).trans ((e103 x0) : (d1 x0 (d1 x0 x0)) = (d2 (d2 x0))))
  have e108 : ∀ (x0 x1 : M), (d2 x0) = x1 := fun x0 x1 => (((((((((e90 x0 x0).symm : (d2 x0) = (op x0 x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e104 x0).symm) : (op x0 x0) = (op (d2 (d2 (d2 x0))) x0))).trans ((congrArg (fun (h : M) => (op h x0)) (e90 (d2 (d2 x0)) (d2 (d2 x0))).symm) : (op (d2 (d2 (d2 x0))) x0) = (op (op (d2 (d2 x0)) (d2 (d2 x0))) x0))).trans ((congrArg (fun (h : M) => (op (op (d2 (d2 x0)) h) x0)) (e90 (d2 x0) x1).symm) : (op (op (d2 (d2 x0)) (d2 (d2 x0))) x0) = (op (op (d2 (d2 x0)) (op (d2 x0) x1)) x0))).trans ((congrArg (fun (h : M) => (op (op (d2 (d2 x0)) (op h x1)) x0)) (e90 x0 x1).symm) : (op (op (d2 (d2 x0)) (op (d2 x0) x1)) x0) = (op (op (d2 (d2 x0)) (op (op x0 x1) x1)) x0))).trans ((congrArg (fun (h : M) => (op (op h (op (op x0 x1) x1)) x0)) (e105 x0 (d2 (d2 x0))).symm) : (op (op (d2 (d2 x0)) (op (op x0 x1) x1)) x0) = (op (op (d1 x0 (d2 (d2 x0))) (op (op x0 x1) x1)) x0))).trans ((congrArg (fun (h : M) => (op (op (d1 x0 h) (op (op x0 x1) x1)) x0)) (e105 x0 x0).symm) : (op (op (d1 x0 (d2 (d2 x0))) (op (op x0 x1) x1)) x0) = (op (op (d1 x0 (d1 x0 x0)) (op (op x0 x1) x1)) x0))).trans ((e38 x0 x1) : (op (op (d1 x0 (d1 x0 x0)) (op (op x0 x1) x1)) x0) = x1))
  intro ua ub
  exact (e108 ua ua).symm.trans (e108 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op x1 (op x1 x0)) x2) (op (op x1 x0) x0)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
