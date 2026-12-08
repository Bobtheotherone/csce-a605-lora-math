import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x1 (op x2 (op x3 x1))) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x1 (op x0 x1)) (op (op x1 (op x2 (op x3 x1))) x1))) := e0
  have e8 : ∀ (x0 x1 x2 x3 : M), (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 (op x3 x0))) x0))) = x1 := fun x0 x1 x2 x3 => ((e1 x1 x0 x2 x3).symm : (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op x2 (op x3 x0))) x0))) = x1)
  have e36 : ∀ (x0 x2 x3 x4 : M), (op (op x0 (op (op x0 x4) x0)) (op (op x0 (op x2 (op x3 x0))) x0)) = x4 := by
    intro x0 x2 x3 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (op x0 (op h x0)) (op (op x0 (op x2 (op x3 x0))) x0)), (e8 x0 h x2 x3)⟩) (op (op x0 (op (op x0 x4) x0)) (op (op x0 (op x2 (op x3 x0))) x0)) x4 (e8 x0 (op x0 x4) x2 x3)
  obtain ⟨d1, e37⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op x0 x1)) (op (op x1 (op x0 (op x0 x1))) x1)) := ⟨fun x0 x1 => (op (op x1 (op x0 x1)) (op (op x1 (op x0 (op x0 x1))) x1)), fun x0 x1 => rfl⟩
  have e38 : ∀ (x0 x1 : M), (op (op x0 (op x1 x0)) (op (op x0 (op x1 (op x1 x0))) x0)) = (d1 x1 x0) := fun x0 x1 => ((e37 x1 x0).symm : (op (op x0 (op x1 x0)) (op (op x0 (op x1 (op x1 x0))) x0)) = (d1 x1 x0))
  have e40 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e37 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) (op (op x0 x1) x0))) x0))).trans ((e36 x0 (op x0 x1) (op x0 x1) x1) : (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) (op (op x0 x1) x0))) x0)) = x1))
  have e60 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op (op x0 (op x1 x0)) (op h x0)))) (e8 x0 x2 x0 x0).symm) : (op x0 (op (op x0 (op x1 x0)) (op x2 x0))) = (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op (op x0 (op x2 x0)) (op (op x0 (op x0 (op x0 x0))) x0))) x0)))).trans ((e8 x0 x1 (op x0 (op x2 x0)) (op x0 (op x0 (op x0 x0)))) : (op x0 (op (op x0 (op x1 x0)) (op (op x0 (op (op x0 (op x2 x0)) (op (op x0 (op x0 (op x0 x0))) x0))) x0))) = x1))
  have e91 : ∀ (x0 x2 x3 : M), (op x0 (op (op x0 (op x3 (op x2 x0))) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op x2 x0)))) (fun (h : M) => ⟨(op x0 (op h x0)), (e60 x0 h x2)⟩) (op x0 (op (op x0 (op x3 (op x2 x0))) x0)) x3 (e60 x0 (op x0 (op x3 (op x2 x0))) x2)
  have e92 : ∀ (x0 x1 x2 : M), (op x0 (op (op x0 (op x1 (op x2 x0))) x0)) = x1 := fun x0 x1 x2 => ((e91 x0 x2 x1) : (op x0 (op (op x0 (op x1 (op x2 x0))) x0)) = x1)
  have e93 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op x0 x3) (op x2 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op (op x0 h) (op x2 x0)))) (fun (h : M) => ⟨(op h x0), (e60 x0 h x2)⟩) (op (op x0 (op (op x0 x3) (op x2 x0))) x0) x3 (e60 x0 (op x0 (op (op x0 x3) (op x2 x0))) x2)
  have e94 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 x1) (op x2 x0))) x0) = x1 := fun x0 x1 x2 => ((e93 x0 x2 x1) : (op (op x0 (op (op x0 x1) (op x2 x0))) x0) = x1)
  have e153 : ∀ (x0 x1 : M), (op x0 (op (op x0 x1) x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op (op x0 h) x0))) (e92 x0 x1 x0).symm) : (op x0 (op (op x0 x1) x0)) = (op x0 (op (op x0 (op x0 (op (op x0 (op x1 (op x0 x0))) x0))) x0))).trans ((e92 x0 x0 (op x0 (op x1 (op x0 x0)))) : (op x0 (op (op x0 (op x0 (op (op x0 (op x1 (op x0 x0))) x0))) x0)) = x0))
  have e187 : ∀ (x0 x1 : M), (op x0 x1) = x1 := fun x0 x1 => (((((congrArg (fun (h : M) => (op x0 h)) (e94 x0 x1 (op x0 x1)).symm) : (op x0 x1) = (op x0 (op (op x0 (op (op x0 x1) (op (op x0 x1) x0))) x0))).trans ((congrArg (fun (h : M) => (op h (op (op x0 (op (op x0 x1) (op (op x0 x1) x0))) x0))) (e153 x0 x1).symm) : (op x0 (op (op x0 (op (op x0 x1) (op (op x0 x1) x0))) x0)) = (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) (op (op x0 x1) x0))) x0)))).trans ((e38 x0 (op x0 x1)) : (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) (op (op x0 x1) x0))) x0)) = (d1 (op x0 x1) x0))).trans ((e40 x0 x1) : (d1 (op x0 x1) x0) = x1))
  have e192 : ∀ (x0 x1 : M), (op x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e94 x0 x1 x0).symm) : (op x0 x1) = (op x0 (op (op x0 (op (op x0 x1) (op x0 x0))) x0))).trans ((e153 x0 (op (op x0 x1) (op x0 x0))) : (op x0 (op (op x0 (op (op x0 x1) (op x0 x0))) x0)) = x0))
  have e197 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e187 x1 x0).symm : x0 = (op x1 x0)).trans ((e192 x1 x0) : (op x1 x0) = x1))
  intro ua ub
  exact (e197 ua ua).symm.trans (e197 ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x1 x2) x3) x1)) (op (op x1 x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op (op x1 (op (op (op x1 x2) x3) x1)) (op (op x1 x0) x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
