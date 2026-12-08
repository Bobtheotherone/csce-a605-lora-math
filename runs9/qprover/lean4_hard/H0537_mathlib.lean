import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x1)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x1)) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op x0 x1) x0) x2) (op x0 x0)) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op (op (op (op x0 x1) x0) x2) (op x0 x0)) x0) = x2)
  have e3 : ∀ (x0 x1 x3 : M), (op (op (op (op x0 x1) x0) (op x3 x0)) (op x0 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op x0 x1) x0) h) (op x0 x0)), (e2 x0 x1 h)⟩) (op (op (op (op x0 x1) x0) (op x3 x0)) (op x0 x0)) x3 (e2 x0 x1 (op x3 x0))
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op x1 x0) x1) x0) (op x1 x1)) := ⟨fun x0 x1 => (op (op (op (op x1 x0) x1) x0) (op x1 x1)), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op x1 x0) x1) x0) (op x1 x1)) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op x1 x0) x1) x0) (op x1 x1)) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op x1 (op x0 x1)) x1) (op x0 x1)) (op x1 x1))).trans ((e3 x1 (op x0 x1) x0) : (op (op (op (op x1 (op x0 x1)) x1) (op x0 x1)) (op x1 x1)) = x0))
  have e8 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x0) (op x2 x0)) (op x0 x0)) = x2 := fun x0 x1 x2 => ((e3 x0 x1 x2) : (op (op (op (op x0 x1) x0) (op x2 x0)) (op x0 x0)) = x2)
  obtain ⟨d3, e25⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op x1 x1)) x1) := ⟨fun x0 x1 => (op (op x0 (op x1 x1)) x1), fun x0 x1 => rfl⟩
  have e26 : ∀ (x0 x1 : M), (op (op x0 (op x1 x1)) x1) = (d3 x0 x1) := fun x0 x1 => ((e25 x0 x1).symm : (op (op x0 (op x1 x1)) x1) = (d3 x0 x1))
  have e52 : ∀ (x0 x1 x3 : M), (op (op (op (op (op x0 x1) x0) x3) (op x0 x0)) x0) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (op (op (op (op x0 x1) x0) h) (op x0 x0))) (fun (h : M) => ⟨(op h x0), (e8 x0 x1 h)⟩) (op (op (op (op (op x0 x1) x0) x3) (op x0 x0)) x0) x3 (e8 x0 x1 (op (op (op (op x0 x1) x0) x3) (op x0 x0)))
  have e53 : ∀ (x0 x1 x2 : M), (d3 (op (op (op x0 x1) x0) x2) x0) = x2 := fun x0 x1 x2 => (((e26 (op (op (op x0 x1) x0) x2) x0).symm : (d3 (op (op (op x0 x1) x0) x2) x0) = (op (op (op (op (op x0 x1) x0) x2) (op x0 x0)) x0)).trans ((e52 x0 x1 x2) : (op (op (op (op (op x0 x1) x0) x2) (op x0 x0)) x0) = x2))
  have e66 : ∀ (x0 x1 x3 : M), (op (op (op x0 x1) x0) (d3 x3 x0)) = x3 := by
    intro x0 x1 x3
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op (op x0 x1) x0) h), (e53 x0 x1 h)⟩) (op (op (op x0 x1) x0) (d3 x3 x0)) x3 (e53 x0 x1 (d3 x3 x0))
  obtain ⟨d4, e67⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x0) x1) x0) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) x0), fun x0 x1 => rfl⟩
  have e70 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e67 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (op x1 (d3 x0 x1)) x1) (d3 x0 x1))).trans ((e66 x1 (d3 x0 x1) x0) : (op (op (op x1 (d3 x0 x1)) x1) (d3 x0 x1)) = x0))
  have e71 : ∀ (x0 x1 x2 : M), (op (op (op x0 x1) x0) (d3 x2 x0)) = x2 := fun x0 x1 x2 => ((e66 x0 x1 x2) : (op (op (op x0 x1) x0) (d3 x2 x0)) = x2)
  have e75 : ∀ (x0 x1 : M), (d3 (op (d3 x0 x0) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x0)) (e26 x0 x0).symm) : (d3 (op (d3 x0 x0) x1) x0) = (d3 (op (op (op x0 (op x0 x0)) x0) x1) x0)).trans ((e53 x0 (op x0 x0) x1) : (d3 (op (op (op x0 (op x0 x0)) x0) x1) x0) = x1))
  have e78 : ∀ (x0 : M), (d3 x0 (op x0 x0)) = (op x0 x0) := fun x0 => (((congrArg (fun (h : M) => (d3 h (op x0 x0))) (e8 x0 x0 x0).symm) : (d3 x0 (op x0 x0)) = (d3 (op (op (op (op x0 x0) x0) (op x0 x0)) (op x0 x0)) (op x0 x0))).trans ((e53 (op x0 x0) x0 (op x0 x0)) : (d3 (op (op (op (op x0 x0) x0) (op x0 x0)) (op x0 x0)) (op x0 x0)) = (op x0 x0)))
  have e88 : ∀ (x0 x1 : M), (op (d3 x0 x0) (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d3 x1 x0))) (e26 x0 x0).symm) : (op (d3 x0 x0) (d3 x1 x0)) = (op (op (op x0 (op x0 x0)) x0) (d3 x1 x0))).trans ((e71 x0 (op x0 x0) x1) : (op (op (op x0 (op x0 x0)) x0) (d3 x1 x0)) = x1))
  have e99 : ∀ (x0 : M), (d4 (op x0 x0) (op x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d4 h (op x0 x0))) (e78 x0).symm) : (d4 (op x0 x0) (op x0 x0)) = (d4 (d3 x0 (op x0 x0)) (op x0 x0))).trans ((e70 x0 (op x0 x0)) : (d4 (d3 x0 (op x0 x0)) (op x0 x0)) = x0))
  have e111 : ∀ (x0 : M), (d3 (d3 x0 x0) x0) = x0 := fun x0 => ((((congrArg (fun (h : M) => (d3 (d3 x0 x0) h)) (e88 x0 x0).symm) : (d3 (d3 x0 x0) x0) = (d3 (d3 x0 x0) (op (d3 x0 x0) (d3 x0 x0)))).trans ((e78 (d3 x0 x0)) : (d3 (d3 x0 x0) (op (d3 x0 x0) (d3 x0 x0))) = (op (d3 x0 x0) (d3 x0 x0)))).trans ((e88 x0 x0) : (op (d3 x0 x0) (d3 x0 x0)) = x0))
  have e112 : ∀ (x0 : M), (d3 x0 x0) = (d4 x0 x0) := fun x0 => (((e70 (d3 x0 x0) x0).symm : (d3 x0 x0) = (d4 (d3 (d3 x0 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e111 x0)) : (d4 (d3 (d3 x0 x0) x0) x0) = (d4 x0 x0)))
  have e114 : ∀ (x0 : M), (op (d3 x0 x0) x0) = (d3 x0 x0) := fun x0 => (((congrArg (fun (h : M) => (op (d3 x0 x0) h)) (e111 x0).symm) : (op (d3 x0 x0) x0) = (op (d3 x0 x0) (d3 (d3 x0 x0) x0))).trans ((e88 x0 (d3 x0 x0)) : (op (d3 x0 x0) (d3 (d3 x0 x0) x0)) = (d3 x0 x0)))
  have e117 : ∀ (x0 x1 : M), (d3 (op (d4 x0 x0) x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x0)) (e112 x0).symm) : (d3 (op (d4 x0 x0) x1) x0) = (d3 (op (d3 x0 x0) x1) x0)).trans ((e75 x0 x1) : (d3 (op (d3 x0 x0) x1) x0) = x1))
  have e118 : ∀ (x0 x2 : M), (op (d4 x0 x0) (d3 x2 x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (d4 x0 x0) h), (e117 x0 h)⟩) (op (d4 x0 x0) (d3 x2 x0)) x2 (e117 x0 (d3 x2 x0))
  have e119 : ∀ (x0 x1 : M), (op (d4 x0 x0) (d3 x1 x0)) = x1 := fun x0 x1 => ((e118 x0 x1) : (op (d4 x0 x0) (d3 x1 x0)) = x1)
  have e120 : ∀ (x0 x1 : M), (op (d4 x0 x0) x1) = (d4 x1 x0) := fun x0 x1 => (((e70 (op (d4 x0 x0) x1) x0).symm : (op (d4 x0 x0) x1) = (d4 (d3 (op (d4 x0 x0) x1) x0) x0)).trans ((congrArg (fun (h : M) => (d4 h x0)) (e117 x0 x1)) : (d4 (d3 (op (d4 x0 x0) x1) x0) x0) = (d4 x1 x0)))
  have e123 : ∀ (x0 x1 : M), (d4 x0 x0) = (d1 x1 (d3 x1 x0)) := fun x0 x1 => (((e7 (d4 x0 x0) (d3 x1 x0)).symm : (d4 x0 x0) = (d1 (op (d4 x0 x0) (d3 x1 x0)) (d3 x1 x0))).trans ((congrArg (fun (h : M) => (d1 h (d3 x1 x0))) (e119 x0 x1)) : (d1 (op (d4 x0 x0) (d3 x1 x0)) (d3 x1 x0)) = (d1 x1 (d3 x1 x0))))
  have e134 : ∀ (x0 : M), (op (d4 x0 x0) x0) = (d4 x0 x0) := fun x0 => ((((congrArg (fun (h : M) => (op h x0)) (e112 x0).symm) : (op (d4 x0 x0) x0) = (op (d3 x0 x0) x0)).trans ((e114 x0) : (op (d3 x0 x0) x0) = (d3 x0 x0))).trans ((e112 x0) : (d3 x0 x0) = (d4 x0 x0)))
  have e137 : ∀ (x0 : M), (op x0 x0) = (d4 x0 x0) := fun x0 => ((((((congrArg (fun (h : M) => (op h x0)) (e99 x0).symm) : (op x0 x0) = (op (d4 (op x0 x0) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e134 (op x0 x0)).symm) : (op (d4 (op x0 x0) (op x0 x0)) x0) = (op (op (d4 (op x0 x0) (op x0 x0)) (op x0 x0)) x0))).trans ((e26 (d4 (op x0 x0) (op x0 x0)) x0) : (op (op (d4 (op x0 x0) (op x0 x0)) (op x0 x0)) x0) = (d3 (d4 (op x0 x0) (op x0 x0)) x0))).trans ((congrArg (fun (h : M) => (d3 h x0)) (e99 x0)) : (d3 (d4 (op x0 x0) (op x0 x0)) x0) = (d3 x0 x0))).trans ((e112 x0) : (d3 x0 x0) = (d4 x0 x0)))
  have e142 : ∀ (x0 : M), (op x0 (op x0 x0)) = x0 := fun x0 => ((((congrArg (fun (h : M) => (op h (op x0 x0))) (e99 x0).symm) : (op x0 (op x0 x0)) = (op (d4 (op x0 x0) (op x0 x0)) (op x0 x0))).trans ((e134 (op x0 x0)) : (op (d4 (op x0 x0) (op x0 x0)) (op x0 x0)) = (d4 (op x0 x0) (op x0 x0)))).trans ((e99 x0) : (d4 (op x0 x0) (op x0 x0)) = x0))
  have e143 : ∀ (x0 : M), (d1 (d4 x0 x0) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e137 x0).symm) : (d1 (d4 x0 x0) x0) = (d1 (op x0 x0) x0)).trans ((e7 x0 x0) : (d1 (op x0 x0) x0) = x0))
  have e146 : ∀ (x0 : M), (op x0 (d4 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (op x0 h)) (e137 x0).symm) : (op x0 (d4 x0 x0)) = (op x0 (op x0 x0))).trans ((e142 x0) : (op x0 (op x0 x0)) = x0))
  have e147 : ∀ (x0 : M), (d1 x0 (d4 x0 x0)) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h (d4 x0 x0))) (e146 x0).symm) : (d1 x0 (d4 x0 x0)) = (d1 (op x0 (d4 x0 x0)) (d4 x0 x0))).trans ((e7 x0 (d4 x0 x0)) : (d1 (op x0 (d4 x0 x0)) (d4 x0 x0)) = x0))
  have e157 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d4 x0 x0) := fun x0 x1 => ((((e7 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 (op (op (op x0 x1) x0) x0) h)) (e53 x0 x1 x0).symm) : (d1 (op (op (op x0 x1) x0) x0) x0) = (d1 (op (op (op x0 x1) x0) x0) (d3 (op (op (op x0 x1) x0) x0) x0)))).trans ((e123 x0 (op (op (op x0 x1) x0) x0)).symm : (d1 (op (op (op x0 x1) x0) x0) (d3 (op (op (op x0 x1) x0) x0) x0)) = (d4 x0 x0)))
  have e159 : ∀ (x0 : M), (d4 x0 x0) = x0 := fun x0 => ((((e123 x0 x0) : (d4 x0 x0) = (d1 x0 (d3 x0 x0))).trans ((congrArg (fun (h : M) => (d1 x0 h)) (e112 x0)) : (d1 x0 (d3 x0 x0)) = (d1 x0 (d4 x0 x0)))).trans ((e147 x0) : (d1 x0 (d4 x0 x0)) = x0))
  have e166 : ∀ (x0 : M), (d1 x0 x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 h x0)) (e159 x0).symm) : (d1 x0 x0) = (d1 (d4 x0 x0) x0)).trans ((e143 x0) : (d1 (d4 x0 x0) x0) = x0))
  have e167 : ∀ (x0 x1 : M), (op x0 x1) = (d4 x1 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e159 x0).symm) : (op x0 x1) = (op (d4 x0 x0) x1)).trans ((e120 x0 x1) : (op (d4 x0 x0) x1) = (d4 x1 x0)))
  have e168 : ∀ (x0 x1 : M), (d4 x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((e167 (d1 x1 x0) x0).symm : (d4 x0 (d1 x1 x0)) = (op (d1 x1 x0) x0)).trans ((e6 x1 x0) : (op (d1 x1 x0) x0) = x1))
  have e169 : ∀ (x0 x2 : M), (d1 (d4 x0 x2) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d4 x0 h)) (fun (h : M) => ⟨(d1 h x0), (e168 x0 h)⟩) (d1 (d4 x0 x2) x0) x2 (e168 x0 (d4 x0 x2))
  have e170 : ∀ (x0 x1 : M), (d1 (d4 x0 x1) x0) = x1 := fun x0 x1 => ((e169 x0 x1) : (d1 (d4 x0 x1) x0) = x1)
  have e176 : ∀ (x0 x1 : M), (d4 x0 (d4 x1 x0)) = x0 := fun x0 x1 => (((((e167 (d4 x1 x0) x0).symm : (d4 x0 (d4 x1 x0)) = (op (d4 x1 x0) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e167 x0 x1).symm) : (op (d4 x1 x0) x0) = (op (op x0 x1) x0))).trans ((e157 x0 x1) : (op (op x0 x1) x0) = (d4 x0 x0))).trans ((e159 x0) : (d4 x0 x0) = x0))
  have e178 : ∀ (x0 x1 : M), (d4 x0 x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e70 x1 x0).symm) : (d4 x0 x1) = (d4 x0 (d4 (d3 x1 x0) x0))).trans ((e176 x0 (d3 x1 x0)) : (d4 x0 (d4 (d3 x1 x0) x0)) = x0))
  have e180 : ∀ (x0 x1 : M), (d4 x0 x1) = x1 := fun x0 x1 => ((((e170 x1 (d4 x0 x1)).symm : (d4 x0 x1) = (d1 (d4 x1 (d4 x0 x1)) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e176 x1 x0)) : (d1 (d4 x1 (d4 x0 x1)) x1) = (d1 x1 x1))).trans ((e166 x1) : (d1 x1 x1) = x1))
  have e182 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e178 x0 x1).symm : x0 = (d4 x0 x1)).trans ((e180 x0 x1) : (d4 x0 x1) = x1))
  intro ua ub
  exact (e182 ua ua).symm.trans (e182 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op x1 x2) x1) x0) (op x1 x1)) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
