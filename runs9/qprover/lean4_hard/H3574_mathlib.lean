import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) x1) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) x1) x1) (op x1 x1)) := e0
  have e4 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x1) x0) x0) (op x0 x0)) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) x2) x1) x0) x0) (op x0 x0)) = x1)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op (op x1 x0) x2) x0) := ⟨fun x0 x1 x2 => (op (op (op x1 x0) x2) x0), fun x0 x1 x2 => rfl⟩
  have e9 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x2) x1) = (d1 x1 x0 x2) := fun x0 x1 x2 => ((e8 x1 x0 x2).symm : (op (op (op x0 x1) x2) x1) = (d1 x1 x0 x2))
  have e14 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1 x2) x2) = (d1 x2 (op x1 x0) x0) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x2)) (e9 x1 x0 x2).symm) : (op (d1 x0 x1 x2) x2) = (op (op (op (op x1 x0) x2) x0) x2)).trans ((e9 (op x1 x0) x2 x0) : (op (op (op (op x1 x0) x2) x0) x2) = (d1 x2 (op x1 x0) x0)))
  have e29 : ∀ (x0 x1 x2 : M), (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1)) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op h x1) x1) (op x1 x1))) (e9 x1 x0 x2).symm) : (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1)) = (op (op (op (op (op (op x1 x0) x2) x0) x1) x1) (op x1 x1))).trans ((e4 x1 x0 x2) : (op (op (op (op (op (op x1 x0) x2) x0) x1) x1) (op x1 x1)) = x0))
  have e30 : ∀ (x1 x2 x3 : M), (op (op (d1 (op x3 (op x1 x1)) x1 x2) x1) x1) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op h (op x1 x1))) (fun (h : M) => ⟨(op (op (d1 h x1 x2) x1) x1), (e29 h x1 x2)⟩) (op (op (d1 (op x3 (op x1 x1)) x1 x2) x1) x1) x3 (e29 (op x3 (op x1 x1)) x1 x2)
  obtain ⟨d2, e31⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (d1 x0 x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (d1 x0 x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e33 : ∀ (x0 x1 : M), (op (d2 x0 x1) (op x1 x1)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op x1 x1))) (e31 x0 x1)) : (op (d2 x0 x1) (op x1 x1)) = (op (op (op (d1 x0 x1 x0) x1) x1) (op x1 x1))).trans ((e29 x0 x1 x0) : (op (op (op (d1 x0 x1 x0) x1) x1) (op x1 x1)) = x0))
  have e35 : ∀ (x0 x1 x2 : M), (op (op (d1 (op x0 (op x1 x1)) x1 x2) x1) x1) = x0 := fun x0 x1 x2 => ((e30 x1 x2 x0) : (op (op (d1 (op x0 (op x1 x1)) x1 x2) x1) x1) = x0)
  obtain ⟨d3, e37⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (op (d1 x0 x1 x0) x1) = (d3 x0 x1) := fun x0 x1 => ((e37 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d3 x0 x1))
  obtain ⟨d4, e71⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op x0 x1) (op x1 x1)) := ⟨fun x0 x1 => (op (op x0 x1) (op x1 x1)), fun x0 x1 => rfl⟩
  have e72 : ∀ (x0 x1 : M), (op (op x0 x1) (op x1 x1)) = (d4 x0 x1) := fun x0 x1 => ((e71 x0 x1).symm : (op (op x0 x1) (op x1 x1)) = (d4 x0 x1))
  have e122 : ∀ (x1 x2 x3 : M), (op (op (op (d1 x3 x1 x2) x1) x1) (op x1 x1)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (op (op (d1 h x1 x2) x1) x1)) (fun (h : M) => ⟨(op h (op x1 x1)), (e35 h x1 x2)⟩) (op (op (op (d1 x3 x1 x2) x1) x1) (op x1 x1)) x3 (e35 (op (op (d1 x3 x1 x2) x1) x1) x1 x2)
  have e123 : ∀ (x0 x1 x2 : M), (d4 (op (d1 x0 x1 x2) x1) x1) = x0 := fun x0 x1 x2 => (((e72 (op (d1 x0 x1 x2) x1) x1).symm : (d4 (op (d1 x0 x1 x2) x1) x1) = (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1))).trans ((e122 x1 x2 x0) : (op (op (op (d1 x0 x1 x2) x1) x1) (op x1 x1)) = x0))
  obtain ⟨d5, e139⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (op (d1 x0 x1 x0) x1) := ⟨fun x0 x1 => (op (d1 x0 x1 x0) x1), fun x0 x1 => rfl⟩
  have e140 : ∀ (x0 x1 : M), (d3 x0 x1) = (d5 x0 x1) := fun x0 x1 => (((e38 x0 x1).symm : (d3 x0 x1) = (op (d1 x0 x1 x0) x1)).trans ((e139 x0 x1).symm : (op (d1 x0 x1 x0) x1) = (d5 x0 x1)))
  have e141 : ∀ (x0 x1 : M), (d4 (d5 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x1)) (e139 x0 x1)) : (d4 (d5 x0 x1) x1) = (d4 (op (d1 x0 x1 x0) x1) x1)).trans ((e123 x0 x1 x0) : (d4 (op (d1 x0 x1 x0) x1) x1) = x0))
  have e144 : ∀ (x1 x2 x3 : M), (d1 (d4 (op x3 x1) x1) x1 x2) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (d4 (op h x1) x1)) (fun (h : M) => ⟨(d1 h x1 x2), (e123 h x1 x2)⟩) (d1 (d4 (op x3 x1) x1) x1 x2) x3 (e123 (d4 (op x3 x1) x1) x1 x2)
  have e145 : ∀ (x0 x1 x2 : M), (d1 (d4 (op x0 x1) x1) x1 x2) = x0 := fun x0 x1 x2 => ((e144 x1 x2 x0) : (d1 (d4 (op x0 x1) x1) x1 x2) = x0)
  have e147 : ∀ (x0 x1 : M), (d4 (d1 x0 (op x0 x1) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h x0)) (e14 x1 x0 x0).symm) : (d4 (d1 x0 (op x0 x1) x1) x0) = (d4 (op (d1 x1 x0 x0) x0) x0)).trans ((e123 x1 x0 x0) : (d4 (op (d1 x1 x0 x0) x0) x0) = x1))
  have e167 : ∀ (x0 x1 x2 : M), (d1 x0 x1 x0) = (d1 x0 x1 x2) := fun x0 x1 x2 => (((((e145 (d1 x0 x1 x0) x1 x2).symm : (d1 x0 x1 x0) = (d1 (d4 (op (d1 x0 x1 x0) x1) x1) x1 x2)).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x1 x2)) (e38 x0 x1)) : (d1 (d4 (op (d1 x0 x1 x0) x1) x1) x1 x2) = (d1 (d4 (d3 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 (d4 h x1) x1 x2)) (e140 x0 x1)) : (d1 (d4 (d3 x0 x1) x1) x1 x2) = (d1 (d4 (d5 x0 x1) x1) x1 x2))).trans ((congrArg (fun (h : M) => (d1 h x1 x2)) (e141 x0 x1)) : (d1 (d4 (d5 x0 x1) x1) x1 x2) = (d1 x0 x1 x2)))
  have e229 : ∀ (x0 x2 : M), (d1 x0 (op x0 (d4 x2 x0)) (d4 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 h x0)) (fun (h : M) => ⟨(d1 x0 (op x0 h) h), (e147 x0 h)⟩) (d1 x0 (op x0 (d4 x2 x0)) (d4 x2 x0)) x2 (e147 x0 (d4 x2 x0))
  have e230 : ∀ (x0 x1 : M), (d1 x0 (op x0 (d4 x1 x0)) x0) = x1 := fun x0 x1 => (((e167 x0 (op x0 (d4 x1 x0)) (d4 x1 x0)) : (d1 x0 (op x0 (d4 x1 x0)) x0) = (d1 x0 (op x0 (d4 x1 x0)) (d4 x1 x0))).trans ((e229 x0 x1) : (d1 x0 (op x0 (d4 x1 x0)) (d4 x1 x0)) = x1))
  have e245 : ∀ (x0 x2 : M), (op x0 (d4 (d1 x0 x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 x0 h x0)) (fun (h : M) => ⟨(op x0 (d4 h x0)), (e230 x0 h)⟩) (op x0 (d4 (d1 x0 x2 x0) x0)) x2 (e230 x0 (d1 x0 x2 x0))
  have e246 : ∀ (x0 x1 : M), (op x0 (d4 (d1 x0 x1 x0) x0)) = x1 := fun x0 x1 => ((e245 x0 x1) : (op x0 (d4 (d1 x0 x1 x0) x0)) = x1)
  have e259 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 x1 x2 x1) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x1)) (e246 (op x2 x1) x0).symm) : (op x0 x1) = (op (op (op x2 x1) (d4 (d1 (op x2 x1) x0 (op x2 x1)) (op x2 x1))) x1)).trans ((e9 x2 x1 (d4 (d1 (op x2 x1) x0 (op x2 x1)) (op x2 x1))) : (op (op (op x2 x1) (d4 (d1 (op x2 x1) x0 (op x2 x1)) (op x2 x1))) x1) = (d1 x1 x2 (d4 (d1 (op x2 x1) x0 (op x2 x1)) (op x2 x1))))).trans ((e167 x1 x2 (d4 (d1 (op x2 x1) x0 (op x2 x1)) (op x2 x1))).symm : (d1 x1 x2 (d4 (d1 (op x2 x1) x0 (op x2 x1)) (op x2 x1))) = (d1 x1 x2 x1)))
  have e280 : ∀ (x0 x1 x2 : M), (d1 (op x0 x0) x1 (op x0 x0)) = x2 := fun x0 x1 x2 => (((e259 (d2 x2 x0) (op x0 x0) x1).symm : (d1 (op x0 x0) x1 (op x0 x0)) = (op (d2 x2 x0) (op x0 x0))).trans ((e33 x2 x0) : (op (d2 x2 x0) (op x0 x0)) = x2))
  intro ua ub
  exact (e280 ua ua ua).symm.trans (e280 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) x2) x0) x1) x1) (op x1 x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
