import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) (op x2 x0)) x1) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) (op x2 x0)) x1) x0) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) (op x2 x1)) x0) x1) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op (op (op (op x0 x1) (op x2 x1)) x0) x1) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 (op x3 x0)) (op x2 (op x3 x0))) x0) (op x3 x0)) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op (op (op (op x0 h) (op x2 h)) x0) h) x0), (e2 x0 h x2)⟩) (op (op (op (op (op x0 (op x3 x0)) (op x2 (op x3 x0))) x0) (op x3 x0)) x0) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op (op (op (op x1 x0) (op x0 x0)) x1) x0) x1) := ⟨fun x0 x1 => (op (op (op (op (op x1 x0) (op x0 x0)) x1) x0) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op (op (op (op x1 x0) (op x0 x0)) x1) x0) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op (op x1 x0) (op x0 x0)) x1) x0) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) x1) (op x0 x1)) x1)).trans ((e3 x1 (op x0 x1) x0) : (op (op (op (op (op x1 (op x0 x1)) (op (op x0 x1) (op x0 x1))) x1) (op x0 x1)) x1) = x0))
  have e9 : ∀ (x0 x2 x3 : M), (op (op (op (op x0 (op (op x3 x0) x0)) (op x2 (op (op x3 x0) x0))) x0) (op (op x3 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op (op (op (op x0 h) (op x2 h)) x0) h), (e2 x0 h x2)⟩) (op (op (op (op x0 (op (op x3 x0) x0)) (op x2 (op (op x3 x0) x0))) x0) (op (op x3 x0) x0)) x3 (e2 x0 (op (op x3 x0) x0) x2)
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op (op x1 x0) (op x0 x0)) x1) x0) := ⟨fun x0 x1 => (op (op (op (op x1 x0) (op x0 x0)) x1) x0), fun x0 x1 => rfl⟩
  have e11 : ∀ (x0 x1 : M), (op (op (op (op x0 x1) (op x1 x1)) x0) x1) = (d2 x1 x0) := fun x0 x1 => ((e10 x1 x0).symm : (op (op (op (op x0 x1) (op x1 x1)) x0) x1) = (d2 x1 x0))
  have e12 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e10 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op (op (op (op x1 x0) (op x0 x0)) x1) x0) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op (op (op (op x1 x0) (op x0 x0)) x1) x0) x1) x1) = x0))
  have e13 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x1) x1) = x0 := fun x0 x1 => (((e10 (op (op x0 x1) x1) x1) : (d2 (op (op x0 x1) x1) x1) = (op (op (op (op x1 (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) x1) (op (op x0 x1) x1))).trans ((e9 x1 (op (op x0 x1) x1) x0) : (op (op (op (op x1 (op (op x0 x1) x1)) (op (op (op x0 x1) x1) (op (op x0 x1) x1))) x1) (op (op x0 x1) x1)) = x0))
  have e15 : ∀ (x0 x1 x2 : M), (op (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op (op (op (op (op x0 x1) h) x0) x1) x0) x0)) (e2 x1 x2 x0).symm) : (op (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0) = (op (op (op (op (op (op x0 x1) (op (op (op (op (op (op x1 x2) (op x0 x2)) x1) x2) x1) x1)) x0) x1) x0) x0)).trans ((e2 x0 x1 (op (op (op (op (op x1 x2) (op x0 x2)) x1) x2) x1)) : (op (op (op (op (op (op x0 x1) (op (op (op (op (op (op x1 x2) (op x0 x2)) x1) x2) x1) x1)) x0) x1) x0) x0) = x1))
  have e24 : ∀ (x0 x1 : M), (op (d2 x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((e7 (op (d2 x0 x1) x1) x1).symm : (op (d2 x0 x1) x1) = (d1 (op (op (d2 x0 x1) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d1 h x1)) (e12 x0 x1)) : (d1 (op (op (d2 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e28 : ∀ (x0 x1 : M), (d2 (op x0 x1) x1) = (d1 x0 x1) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 (op h x1) x1)) (e6 x0 x1).symm) : (d2 (op x0 x1) x1) = (d2 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e13 (d1 x0 x1) x1) : (d2 (op (op (d1 x0 x1) x1) x1) x1) = (d1 x0 x1)))
  have e38 : ∀ (x0 : M), (op (op x0 x0) (op x0 x0)) = (d2 (d2 x0 x0) x0) := fun x0 => (((e13 (op (op x0 x0) (op x0 x0)) x0).symm : (op (op x0 x0) (op x0 x0)) = (d2 (op (op (op (op x0 x0) (op x0 x0)) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e11 x0 x0)) : (d2 (op (op (op (op x0 x0) (op x0 x0)) x0) x0) x0) = (d2 (d2 x0 x0) x0)))
  have e68 : ∀ (x0 x1 x2 : M), (op (op (op (op x0 x1) x2) x0) x1) = (d2 x1 x0) := fun x0 x1 x2 => ((((e7 (op (op (op (op x0 x1) x2) x0) x1) x0).symm : (op (op (op (op x0 x1) x2) x0) x1) = (d1 (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0)).trans ((e28 (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0).symm : (d1 (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0) = (d2 (op (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0) x0))).trans ((congrArg (fun (h : M) => (d2 h x0)) (e15 x0 x1 x2)) : (d2 (op (op (op (op (op (op x0 x1) x2) x0) x1) x0) x0) x0) = (d2 x1 x0)))
  have e81 : ∀ (x0 x1 x2 : M), (d1 (d2 x0 x1) x0) = (op (op (op x1 x0) x2) x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x0)) (e68 x1 x0 x2).symm) : (d1 (d2 x0 x1) x0) = (d1 (op (op (op (op x1 x0) x2) x1) x0) x0)).trans ((e7 (op (op (op x1 x0) x2) x1) x0) : (d1 (op (op (op (op x1 x0) x2) x1) x0) x0) = (op (op (op x1 x0) x2) x1)))
  have e88 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d1 (d1 (d2 x1 x0) x1) x0) := fun x0 x1 x2 => (((e7 (op (op x0 x1) x2) x0).symm : (op (op x0 x1) x2) = (d1 (op (op (op x0 x1) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e81 x1 x0 x2).symm) : (d1 (op (op (op x0 x1) x2) x0) x0) = (d1 (d1 (d2 x1 x0) x1) x0)))
  have e111 : ∀ (x0 x1 x2 x3 : M), (op (op x0 x1) x2) = (op (op x0 x1) x3) := fun x0 x1 x2 x3 => ((((e7 (op (op x0 x1) x2) x0).symm : (op (op x0 x1) x2) = (d1 (op (op (op x0 x1) x2) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e81 x1 x0 x2).symm) : (d1 (op (op (op x0 x1) x2) x0) x0) = (d1 (d1 (d2 x1 x0) x1) x0))).trans ((e88 x0 x1 x3).symm : (d1 (d1 (d2 x1 x0) x1) x0) = (op (op x0 x1) x3)))
  have e124 : ∀ (x0 x1 x2 : M), (op x0 x1) = (op x0 x2) := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op h x1)) (e6 x0 x0).symm) : (op x0 x1) = (op (op (d1 x0 x0) x0) x1)).trans ((e111 (d1 x0 x0) x0 x1 x2) : (op (op (d1 x0 x0) x0) x1) = (op (op (d1 x0 x0) x0) x2))).trans ((congrArg (fun (h : M) => (op h x2)) (e6 x0 x0)) : (op (op (d1 x0 x0) x0) x2) = (op x0 x2)))
  have e144 : ∀ (x0 x1 x2 : M), (op (d1 x0 x1) x2) = x0 := fun x0 x1 x2 => (((e124 (d1 x0 x1) x1 x2).symm : (op (d1 x0 x1) x2) = (op (d1 x0 x1) x1)).trans ((e6 x0 x1) : (op (d1 x0 x1) x1) = x0))
  have e145 : ∀ (x0 x1 x2 : M), (d1 (op x0 x1) x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x2)) (e124 x0 x2 x1).symm) : (d1 (op x0 x1) x2) = (d1 (op x0 x2) x2)).trans ((e7 x0 x2) : (d1 (op x0 x2) x2) = x0))
  have e146 : ∀ (x0 x1 x2 : M), (op (d2 x0 x1) x2) = (d1 x0 x1) := fun x0 x1 x2 => (((e124 (d2 x0 x1) x1 x2).symm : (op (d2 x0 x1) x2) = (op (d2 x0 x1) x1)).trans ((e24 x0 x1) : (op (d2 x0 x1) x1) = (d1 x0 x1)))
  have e147 : ∀ (x0 x1 x2 : M), (d2 (op x0 x1) x2) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x2)) (e124 x0 x2 x1).symm) : (d2 (op x0 x1) x2) = (d2 (op x0 x2) x2)).trans ((e28 x0 x2) : (d2 (op x0 x2) x2) = (d1 x0 x2)))
  have e156 : ∀ (x0 x1 x2 : M), (d1 x0 x1) = (d1 x0 x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d1 h x1)) (e144 x0 x2 x1).symm) : (d1 x0 x1) = (d1 (op (d1 x0 x2) x1) x1)).trans ((e7 (d1 x0 x2) x1) : (d1 (op (d1 x0 x2) x1) x1) = (d1 x0 x2)))
  have e157 : ∀ (x0 x1 x2 : M), (d1 (d1 x0 x1) x2) = (d2 x0 x2) := fun x0 x1 x2 => (((e28 (d1 x0 x1) x2).symm : (d1 (d1 x0 x1) x2) = (d2 (op (d1 x0 x1) x2) x2)).trans ((congrArg (fun (h : M) => (d2 h x2)) (e144 x0 x1 x2)) : (d2 (op (d1 x0 x1) x2) x2) = (d2 x0 x2)))
  have e178 : ∀ (x0 x1 : M), (d2 (d2 (d2 x0 x0) x0) x1) = x0 := fun x0 x1 => ((((congrArg (fun (h : M) => (d2 h x1)) (e38 x0).symm) : (d2 (d2 (d2 x0 x0) x0) x1) = (d2 (op (op x0 x0) (op x0 x0)) x1)).trans ((e147 (op x0 x0) (op x0 x0) x1) : (d2 (op (op x0 x0) (op x0 x0)) x1) = (d1 (op x0 x0) x1))).trans ((e145 x0 x0 x1) : (d1 (op x0 x0) x1) = x0))
  have e187 : ∀ (x0 x1 x2 : M), (d2 x0 x1) = (d2 x0 x2) := fun x0 x1 x2 => ((((e157 x0 x0 x1).symm : (d2 x0 x1) = (d1 (d1 x0 x0) x1)).trans ((e156 (d1 x0 x0) x2 x1).symm : (d1 (d1 x0 x0) x1) = (d1 (d1 x0 x0) x2))).trans ((e157 x0 x0 x2) : (d1 (d1 x0 x0) x2) = (d2 x0 x2)))
  have e195 : ∀ (x1 x2 : M), (d2 (d2 (d2 x2 x1) (d2 x2 x1)) (d2 x2 x1)) = x2 := by
    intro x1 x2
    exact hfin (fun (h : M) => (d2 h x1)) (fun (h : M) => ⟨(d2 (d2 h h) h), (e178 h x1)⟩) (d2 (d2 (d2 x2 x1) (d2 x2 x1)) (d2 x2 x1)) x2 (e178 (d2 x2 x1) x1)
  obtain ⟨d3, e196⟩ : ∃ d3 : M → M, ∀ (x0 : M), (d3 x0) = (d2 (d2 x0 x0) x0) := ⟨fun x0 => (d2 (d2 x0 x0) x0), fun x0 => rfl⟩
  have e197 : ∀ (x0 : M), (d2 (d2 x0 x0) x0) = (d3 x0) := fun x0 => ((e196 x0).symm : (d2 (d2 x0 x0) x0) = (d3 x0))
  have e198 : ∀ (x0 x1 : M), (d2 (d3 x0) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h x1)) (e196 x0)) : (d2 (d3 x0) x1) = (d2 (d2 (d2 x0 x0) x0) x1)).trans ((e178 x0 x1) : (d2 (d2 (d2 x0 x0) x0) x1) = x0))
  have e199 : ∀ (x0 x1 : M), (d3 (d2 x0 x1)) = x0 := fun x0 x1 => (((e196 (d2 x0 x1)) : (d3 (d2 x0 x1)) = (d2 (d2 (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1))).trans ((e195 x1 x0) : (d2 (d2 (d2 x0 x1) (d2 x0 x1)) (d2 x0 x1)) = x0))
  have e214 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (d3 x0) x2) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op h x1)) (e198 x0 x2).symm) : (op x0 x1) = (op (d2 (d3 x0) x2) x1)).trans ((e146 (d3 x0) x2 x1) : (op (d2 (d3 x0) x2) x1) = (d1 (d3 x0) x2)))
  have e226 : ∀ (x0 : M), (d2 x0 x0) = (d3 (d3 x0)) := fun x0 => (((e199 (d2 x0 x0) x0).symm : (d2 x0 x0) = (d3 (d2 (d2 x0 x0) x0))).trans ((congrArg (fun (h : M) => (d3 h)) (e197 x0)) : (d3 (d2 (d2 x0 x0) x0)) = (d3 (d3 x0))))
  have e230 : ∀ (x0 x1 : M), (d2 x0 x1) = (d3 (d3 x0)) := fun x0 x1 => (((e187 x0 x0 x1).symm : (d2 x0 x1) = (d2 x0 x0)).trans ((e226 x0) : (d2 x0 x0) = (d3 (d3 x0))))
  have e231 : ∀ (x0 : M), (d3 (d3 (d3 x0))) = x0 := fun x0 => (((e226 (d3 x0)).symm : (d3 (d3 (d3 x0))) = (d2 (d3 x0) (d3 x0))).trans ((e198 x0 (d3 x0)) : (d2 (d3 x0) (d3 x0)) = x0))
  have e236 : ∀ (x0 x1 x2 : M), (d3 (op (op x0 x1) x2)) = (d3 (d3 x1)) := fun x0 x1 x2 => (((((e144 (d3 (op (op x0 x1) x2)) x0 x1).symm : (d3 (op (op x0 x1) x2)) = (op (d1 (d3 (op (op x0 x1) x2)) x0) x1)).trans ((congrArg (fun (h : M) => (op h x1)) (e214 (op (op x0 x1) x2) x0 x0).symm) : (op (d1 (d3 (op (op x0 x1) x2)) x0) x1) = (op (op (op (op x0 x1) x2) x0) x1))).trans ((e68 x0 x1 x2) : (op (op (op (op x0 x1) x2) x0) x1) = (d2 x1 x0))).trans ((e230 x1 x0) : (d2 x1 x0) = (d3 (d3 x1))))
  have e240 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x2) = (d3 x0) := fun x0 x1 x2 => ((((e111 x0 x1 x0 x2).symm : (op (op x0 x1) x2) = (op (op x0 x1) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e214 x0 x1 x0)) : (op (op x0 x1) x0) = (op (d1 (d3 x0) x0) x0))).trans ((e144 (d3 x0) x0 x0) : (op (d1 (d3 x0) x0) x0) = (d3 x0)))
  have e349 : ∀ (x0 x1 : M), (d3 (d3 x0)) = (d3 (d3 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h)) (e240 x0 x1 x0).symm) : (d3 (d3 x0)) = (d3 (op (op x0 x1) x0))).trans ((e236 x0 x1 x0) : (d3 (op (op x0 x1) x0)) = (d3 (d3 x1))))
  have e350 : ∀ (x0 x1 : M), (d3 (d3 x0)) = x1 := fun x0 x1 => (((e349 (d3 x1) x0).symm : (d3 (d3 x0)) = (d3 (d3 (d3 x1)))).trans ((e231 x1) : (d3 (d3 (d3 x1))) = x1))
  intro ua ub
  exact (e350 ua ua).symm.trans (e350 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op (op (op (op x1 x0) (op x2 x0)) x1) x0) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
