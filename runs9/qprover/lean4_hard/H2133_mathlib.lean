import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x1 x2) (op (op x1 x0) (op x1 x3))) x0)) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op (op x1 (op (op (op x1 x2) (op (op x1 x0) (op x1 x3))) x0)) x1) := e0
  have e4 : ∀ (x0 x1 x2 x3 : M), (op (op x0 (op (op (op x0 x1) (op (op x0 x2) (op x0 x3))) x2)) x0) = x2 := fun x0 x1 x2 x3 => ((e1 x2 x0 x1 x3).symm : (op (op x0 (op (op (op x0 x1) (op (op x0 x2) (op x0 x3))) x2)) x0) = x2)
  have e7 : ∀ (x0 x1 x3 x4 : M), (op x0 (op (op (op x0 x1) (op (op x0 (op x4 x0)) (op x0 x3))) (op x4 x0))) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (op (op (op x0 x1) (op (op x0 h) (op x0 x3))) h)), (e4 x0 x1 h x3)⟩) (op x0 (op (op (op x0 x1) (op (op x0 (op x4 x0)) (op x0 x3))) (op x4 x0))) x4 (e4 x0 x1 (op x4 x0) x3)
  obtain ⟨d1, e8⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op x1 x0) (op (op x1 x0) (op x1 x0))) x0)) := ⟨fun x0 x1 => (op x1 (op (op (op x1 x0) (op (op x1 x0) (op x1 x0))) x0)), fun x0 x1 => rfl⟩
  have e10 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e8 x0 x1)) : (op (d1 x0 x1) x1) = (op (op x1 (op (op (op x1 x0) (op (op x1 x0) (op x1 x0))) x0)) x1)).trans ((e4 x1 x0 x0 x0) : (op (op x1 (op (op (op x1 x0) (op (op x1 x0) (op x1 x0))) x0)) x1) = x0))
  have e11 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e8 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op x1 (op (op (op x1 (op x0 x1)) (op (op x1 (op x0 x1)) (op x1 (op x0 x1)))) (op x0 x1)))).trans ((e7 x1 (op x0 x1) (op x0 x1) x0) : (op x1 (op (op (op x1 (op x0 x1)) (op (op x1 (op x0 x1)) (op x1 (op x0 x1)))) (op x0 x1))) = x0))
  have e13 : ∀ (x0 x1 x3 x4 : M), (op (op (op x0 x1) (op (op x0 (op (op x0 x4) x0)) (op x0 x3))) (op (op x0 x4) x0)) = x4 := by
    intro x0 x1 x3 x4
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(op (op (op x0 x1) (op (op x0 h) (op x0 x3))) h), (e4 x0 x1 h x3)⟩) (op (op (op x0 x1) (op (op x0 (op (op x0 x4) x0)) (op x0 x3))) (op (op x0 x4) x0)) x4 (e4 x0 x1 (op (op x0 x4) x0) x3)
  obtain ⟨d2, e14⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (op (op x1 x0) (op (op x1 x0) (op x1 x0))) x0) := ⟨fun x0 x1 => (op (op (op x1 x0) (op (op x1 x0) (op x1 x0))) x0), fun x0 x1 => rfl⟩
  have e15 : ∀ (x0 x1 : M), (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x1) = (d2 x1 x0) := fun x0 x1 => ((e14 x1 x0).symm : (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x1) = (d2 x1 x0))
  have e16 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x0)) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e14 x1 x0)) : (op (op x0 (d2 x1 x0)) x0) = (op (op x0 (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x1)) x0)).trans ((e4 x0 x1 x1 x1) : (op (op x0 (op (op (op x0 x1) (op (op x0 x1) (op x0 x1))) x1)) x0) = x1))
  have e17 : ∀ (x0 x1 : M), (d2 (op (op x0 x1) x0) x0) = x1 := fun x0 x1 => (((e14 (op (op x0 x1) x0) x0) : (d2 (op (op x0 x1) x0) x0) = (op (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) x0)) (op x0 (op (op x0 x1) x0)))) (op (op x0 x1) x0))).trans ((e13 x0 (op (op x0 x1) x0) (op (op x0 x1) x0) x1) : (op (op (op x0 (op (op x0 x1) x0)) (op (op x0 (op (op x0 x1) x0)) (op x0 (op (op x0 x1) x0)))) (op (op x0 x1) x0)) = x1))
  have e25 : ∀ (x0 x2 : M), (op x0 (d2 (op x2 x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d2 h x0)), (e16 x0 h)⟩) (op x0 (d2 (op x2 x0) x0)) x2 (e16 x0 (op x2 x0))
  have e26 : ∀ (x0 x1 : M), (op x0 (d2 (op x1 x0) x0)) = x1 := fun x0 x1 => ((e25 x0 x1) : (op x0 (d2 (op x1 x0) x0)) = x1)
  have e33 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) (op (op x0 x2) (op x0 x3))) x2) = (d2 x2 x0) := fun x0 x1 x2 x3 => (((e17 x0 (op (op (op x0 x1) (op (op x0 x2) (op x0 x3))) x2)).symm : (op (op (op x0 x1) (op (op x0 x2) (op x0 x3))) x2) = (d2 (op (op x0 (op (op (op x0 x1) (op (op x0 x2) (op x0 x3))) x2)) x0) x0)).trans ((congrArg (fun (h : M) => (d2 h x0)) (e4 x0 x1 x2 x3)) : (d2 (op (op x0 (op (op (op x0 x1) (op (op x0 x2) (op x0 x3))) x2)) x0) x0) = (d2 x2 x0)))
  have e41 : ∀ (x0 x1 : M), (d1 x0 (d2 (op x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d2 (op x0 x1) x1))) (e26 x1 x0).symm) : (d1 x0 (d2 (op x0 x1) x1)) = (d1 (op x1 (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1))).trans ((e11 x1 (d2 (op x0 x1) x1)) : (d1 (op x1 (d2 (op x0 x1) x1)) (d2 (op x0 x1) x1)) = x1))
  have e52 : ∀ (x0 x1 : M), (d2 x0 (d1 x1 x0)) = (op (op x1 (op x1 x1)) x0) := fun x0 x1 => (((((e15 (d1 x1 x0) x0).symm : (d2 x0 (d1 x1 x0)) = (op (op (op (d1 x1 x0) x0) (op (op (d1 x1 x0) x0) (op (d1 x1 x0) x0))) x0)).trans ((congrArg (fun (h : M) => (op (op h (op (op (d1 x1 x0) x0) (op (d1 x1 x0) x0))) x0)) (e10 x1 x0)) : (op (op (op (d1 x1 x0) x0) (op (op (d1 x1 x0) x0) (op (d1 x1 x0) x0))) x0) = (op (op x1 (op (op (d1 x1 x0) x0) (op (d1 x1 x0) x0))) x0))).trans ((congrArg (fun (h : M) => (op (op x1 (op h (op (d1 x1 x0) x0))) x0)) (e10 x1 x0)) : (op (op x1 (op (op (d1 x1 x0) x0) (op (d1 x1 x0) x0))) x0) = (op (op x1 (op x1 (op (d1 x1 x0) x0))) x0))).trans ((congrArg (fun (h : M) => (op (op x1 (op x1 h)) x0)) (e10 x1 x0)) : (op (op x1 (op x1 (op (d1 x1 x0) x0))) x0) = (op (op x1 (op x1 x1)) x0)))
  have e70 : ∀ (x0 x1 : M), (d1 (op x0 (op x0 x0)) (d2 (d2 x1 (d1 x0 x1)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 (op x0 x0)) (d2 h x1))) (e52 x1 x0)) : (d1 (op x0 (op x0 x0)) (d2 (d2 x1 (d1 x0 x1)) x1)) = (d1 (op x0 (op x0 x0)) (d2 (op (op x0 (op x0 x0)) x1) x1))).trans ((e41 (op x0 (op x0 x0)) x1) : (d1 (op x0 (op x0 x0)) (d2 (op (op x0 (op x0 x0)) x1) x1)) = x1))
  have e114 : ∀ (x0 x2 : M), (d2 (d2 (d1 (op x0 (op x0 x0)) x2) (d1 x0 (d1 (op x0 (op x0 x0)) x2))) (d1 (op x0 (op x0 x0)) x2)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d1 (op x0 (op x0 x0)) h)) (fun (h : M) => ⟨(d2 (d2 h (d1 x0 h)) h), (e70 x0 h)⟩) (d2 (d2 (d1 (op x0 (op x0 x0)) x2) (d1 x0 (d1 (op x0 (op x0 x0)) x2))) (d1 (op x0 (op x0 x0)) x2)) x2 (e70 x0 (d1 (op x0 (op x0 x0)) x2))
  obtain ⟨d3, e115⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d2 (d2 x0 (d1 x1 x0)) x0) := ⟨fun x0 x1 => (d2 (d2 x0 (d1 x1 x0)) x0), fun x0 x1 => rfl⟩
  have e117 : ∀ (x0 x1 : M), (d1 (op x0 (op x0 x0)) (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 (op x0 x0)) h)) (e115 x1 x0)) : (d1 (op x0 (op x0 x0)) (d3 x1 x0)) = (d1 (op x0 (op x0 x0)) (d2 (d2 x1 (d1 x0 x1)) x1))).trans ((e70 x0 x1) : (d1 (op x0 (op x0 x0)) (d2 (d2 x1 (d1 x0 x1)) x1)) = x1))
  have e118 : ∀ (x0 x1 : M), (d3 (d1 (op x0 (op x0 x0)) x1) x0) = x1 := fun x0 x1 => (((e115 (d1 (op x0 (op x0 x0)) x1) x0) : (d3 (d1 (op x0 (op x0 x0)) x1) x0) = (d2 (d2 (d1 (op x0 (op x0 x0)) x1) (d1 x0 (d1 (op x0 (op x0 x0)) x1))) (d1 (op x0 (op x0 x0)) x1))).trans ((e114 x0 x1) : (d2 (d2 (d1 (op x0 (op x0 x0)) x1) (d1 x0 (d1 (op x0 (op x0 x0)) x1))) (d1 (op x0 (op x0 x0)) x1)) = x1))
  have e147 : ∀ (x0 : M), (op x0 x0) = (d3 x0 x0) := fun x0 => (((e118 x0 (op x0 x0)).symm : (op x0 x0) = (d3 (d1 (op x0 (op x0 x0)) (op x0 x0)) x0)).trans ((congrArg (fun (h : M) => (d3 h x0)) (e11 x0 (op x0 x0))) : (d3 (d1 (op x0 (op x0 x0)) (op x0 x0)) x0) = (d3 x0 x0)))
  have e188 : ∀ (x0 x1 : M), (d1 (op x0 (d3 x0 x0)) (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 (op x0 h) (d3 x1 x0))) (e147 x0).symm) : (d1 (op x0 (d3 x0 x0)) (d3 x1 x0)) = (d1 (op x0 (op x0 x0)) (d3 x1 x0))).trans ((e117 x0 x1) : (d1 (op x0 (op x0 x0)) (d3 x1 x0)) = x1))
  have e191 : ∀ (x0 x1 : M), (op x0 (d3 x0 x0)) = (op x1 (d3 x1 x0)) := fun x0 x1 => (((e10 (op x0 (d3 x0 x0)) (d3 x1 x0)).symm : (op x0 (d3 x0 x0)) = (op (d1 (op x0 (d3 x0 x0)) (d3 x1 x0)) (d3 x1 x0))).trans ((congrArg (fun (h : M) => (op h (d3 x1 x0))) (e188 x0 x1)) : (op (d1 (op x0 (d3 x0 x0)) (d3 x1 x0)) (d3 x1 x0)) = (op x1 (d3 x1 x0))))
  have e298 : ∀ (x0 x1 : M), (d2 x0 (d1 x1 x0)) = (op (op x1 (d3 x1 x1)) x0) := fun x0 x1 => (((e52 x0 x1) : (d2 x0 (d1 x1 x0)) = (op (op x1 (op x1 x1)) x0)).trans ((congrArg (fun (h : M) => (op (op x1 h) x0)) (e147 x1)) : (op (op x1 (op x1 x1)) x0) = (op (op x1 (d3 x1 x1)) x0)))
  have e314 : ∀ (x0 x1 x2 : M), (d2 x0 (d1 x1 x0)) = (op (op x2 (d3 x2 x1)) x0) := fun x0 x1 x2 => (((e298 x0 x1) : (d2 x0 (d1 x1 x0)) = (op (op x1 (d3 x1 x1)) x0)).trans ((congrArg (fun (h : M) => (op h x0)) (e191 x1 x2)) : (op (op x1 (d3 x1 x1)) x0) = (op (op x2 (d3 x2 x1)) x0)))
  have e483 : ∀ (x0 x1 x2 : M), (op (op x0 (d3 x0 (op x1 x2))) x2) = (d2 x2 x1) := fun x0 x1 x2 => (((e314 x2 (op x1 x2) x0).symm : (op (op x0 (d3 x0 (op x1 x2))) x2) = (d2 x2 (d1 (op x1 x2) x2))).trans ((congrArg (fun (h : M) => (d2 x2 h)) (e11 x1 x2)) : (d2 x2 (d1 (op x1 x2) x2)) = (d2 x2 x1)))
  have e17354 : ∀ (x0 x1 x2 x3 : M), (op (d2 (op (op x0 x1) (op x0 x2)) x3) x1) = (d2 x1 x0) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (op h x1)) (e483 x0 x3 (op (op x0 x1) (op x0 x2))).symm) : (op (d2 (op (op x0 x1) (op x0 x2)) x3) x1) = (op (op (op x0 (d3 x0 (op x3 (op (op x0 x1) (op x0 x2))))) (op (op x0 x1) (op x0 x2))) x1)).trans ((e33 x0 (d3 x0 (op x3 (op (op x0 x1) (op x0 x2)))) x1 x2) : (op (op (op x0 (d3 x0 (op x3 (op (op x0 x1) (op x0 x2))))) (op (op x0 x1) (op x0 x2))) x1) = (d2 x1 x0)))
  have e17646 : ∀ (x0 x1 x2 x3 : M), (d1 (d2 x0 x1) x0) = (d2 (op (op x1 x0) (op x1 x2)) x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x0)) (e17354 x1 x0 x2 x3).symm) : (d1 (d2 x0 x1) x0) = (d1 (op (d2 (op (op x1 x0) (op x1 x2)) x3) x0) x0)).trans ((e11 (d2 (op (op x1 x0) (op x1 x2)) x3) x0) : (d1 (op (d2 (op (op x1 x0) (op x1 x2)) x3) x0) x0) = (d2 (op (op x1 x0) (op x1 x2)) x3)))
  have e17922 : ∀ (x0 x1 x2 : M), (op x0 x1) = (d1 (op x0 x2) (d1 (d2 x2 x0) x2)) := fun x0 x1 x2 => (((e41 (op x0 x2) (op x0 x1)).symm : (op x0 x1) = (d1 (op x0 x2) (d2 (op (op x0 x2) (op x0 x1)) (op x0 x1)))).trans ((congrArg (fun (h : M) => (d1 (op x0 x2) h)) (e17646 x2 x0 x1 (op x0 x1)).symm) : (d1 (op x0 x2) (d2 (op (op x0 x2) (op x0 x1)) (op x0 x1))) = (d1 (op x0 x2) (d1 (d2 x2 x0) x2))))
  have e18375 : ∀ (x0 x1 x2 : M), (d2 (op (d1 (op x0 x1) (d1 (d2 x1 x0) x1)) x0) x0) = x2 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op h x0) x0)) (e17922 x0 x2 x1).symm) : (d2 (op (d1 (op x0 x1) (d1 (d2 x1 x0) x1)) x0) x0) = (d2 (op (op x0 x2) x0) x0)).trans ((e17 x0 x2) : (d2 (op (op x0 x2) x0) x0) = x2))
  intro ua ub
  exact (e18375 ua ua ua).symm.trans (e18375 ua ua ub)
#print axioms fincollapse

theorem fincollapse_law (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (hL : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) (op x0 x1)) (op x3 x1))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M (fun a b => op b a) hfin hinj (fun (x0 x1 x2 x3 : M) => hL x0 x1 x3 x2)
#print axioms fincollapse_law

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op (op x0 (op (op (op x2 x1) (op x0 x1)) (op x3 x1))) x1))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse_law M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
