import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x0) x1)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x0) x1)) (op (op x2 x1) x1))) := e0
  have e6 : ∀ (x0 x1 x2 : M), (op x0 (op (op x1 (op (op x1 x1) x0)) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op x0 (op (op x1 (op (op x1 x1) x0)) (op (op x2 x0) x0))) = x1)
  obtain ⟨d1, e12⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x0 (op (op x0 x0) x1)) := ⟨fun x0 x1 => (op x0 (op (op x0 x0) x1)), fun x0 x1 => rfl⟩
  have e13 : ∀ (x0 x1 : M), (op x0 (op (op x0 x0) x1)) = (d1 x0 x1) := fun x0 x1 => ((e12 x0 x1).symm : (op x0 (op (op x0 x0) x1)) = (d1 x0 x1))
  have e19 : ∀ (x0 x1 x2 : M), (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (e13 x1 x0).symm) : (op x0 (op (d1 x1 x0) (op (op x2 x0) x0))) = (op x0 (op (op x1 (op (op x1 x1) x0)) (op (op x2 x0) x0)))).trans ((e6 x0 x1 x2) : (op x0 (op (op x1 (op (op x1 x1) x0)) (op (op x2 x0) x0))) = x1))
  have e20 : ∀ (x0 x2 x3 : M), (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op (d1 h x0) (op (op x2 x0) x0)), (e19 x0 h x2)⟩) (op (d1 (op x0 x3) x0) (op (op x2 x0) x0)) x3 (e19 x0 (op x0 x3) x2)
  obtain ⟨d2, e21⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op (d1 x0 x1) (op (op x0 x1) x1)) := ⟨fun x0 x1 => (op (d1 x0 x1) (op (op x0 x1) x1)), fun x0 x1 => rfl⟩
  have e23 : ∀ (x0 x1 : M), (op x0 (d2 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e21 x1 x0)) : (op x0 (d2 x1 x0)) = (op x0 (op (d1 x1 x0) (op (op x1 x0) x0)))).trans ((e19 x0 x1 x1) : (op x0 (op (d1 x1 x0) (op (op x1 x0) x0))) = x1))
  have e24 : ∀ (x0 x1 : M), (d2 (op x0 x1) x0) = x1 := fun x0 x1 => (((e21 (op x0 x1) x0) : (d2 (op x0 x1) x0) = (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0))).trans ((e20 x0 (op x0 x1) x1) : (op (d1 (op x0 x1) x0) (op (op (op x0 x1) x0) x0)) = x1))
  have e25 : ∀ (x0 x1 x2 : M), (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1 := fun x0 x1 x2 => ((e20 x0 x2 x1) : (op (d1 (op x0 x1) x0) (op (op x2 x0) x0)) = x1)
  have e26 : ∀ (x0 x2 x3 : M), (d1 (op x0 (op x3 (op (op x2 x0) x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op x0 (op h (op (op x2 x0) x0)))) (fun (h : M) => ⟨(d1 h x0), (e19 x0 h x2)⟩) (d1 (op x0 (op x3 (op (op x2 x0) x0))) x0) x3 (e19 x0 (op x0 (op x3 (op (op x2 x0) x0))) x2)
  have e27 : ∀ (x0 x1 x2 : M), (d1 (op x0 (op x1 (op (op x2 x0) x0))) x0) = x1 := fun x0 x1 x2 => ((e26 x0 x2 x1) : (d1 (op x0 (op x1 (op (op x2 x0) x0))) x0) = x1)
  have e52 : ∀ (x0 x1 x2 : M), (op (op x0 x1) x1) = (d2 x2 (d1 (op x1 x2) x1)) := fun x0 x1 x2 => (((e24 (d1 (op x1 x2) x1) (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1))).trans ((congrArg (fun (h : M) => (d2 h (d1 (op x1 x2) x1))) (e25 x1 x2 x0)) : (d2 (op (d1 (op x1 x2) x1) (op (op x0 x1) x1)) (d1 (op x1 x2) x1)) = (d2 x2 (d1 (op x1 x2) x1))))
  have e59 : ∀ (x0 : M), (d1 (op x0 (d1 x0 x0)) x0) = x0 := fun x0 => (((congrArg (fun (h : M) => (d1 (op x0 h) x0)) (e13 x0 x0).symm) : (d1 (op x0 (d1 x0 x0)) x0) = (d1 (op x0 (op x0 (op (op x0 x0) x0))) x0)).trans ((e27 x0 x0 x0) : (d1 (op x0 (op x0 (op (op x0 x0) x0))) x0) = x0))
  have e71 : ∀ (x0 x1 : M), (op x0 (op (op x1 x0) x0)) = (d1 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (op h (op (op x1 x0) x0))) (e59 x0).symm) : (op x0 (op (op x1 x0) x0)) = (op (d1 (op x0 (d1 x0 x0)) x0) (op (op x1 x0) x0))).trans ((e25 x0 (d1 x0 x0) x1) : (op (d1 (op x0 (d1 x0 x0)) x0) (op (op x1 x0) x0)) = (d1 x0 x0)))
  have e100 : ∀ (x0 x1 : M), (op (op x0 x1) x1) = (d2 (d1 x1 x1) x1) := fun x0 x1 => (((e24 x1 (op (op x0 x1) x1)).symm : (op (op x0 x1) x1) = (d2 (op x1 (op (op x0 x1) x1)) x1)).trans ((congrArg (fun (h : M) => (d2 h x1)) (e71 x1 x0)) : (d2 (op x1 (op (op x0 x1) x1)) x1) = (d2 (d1 x1 x1) x1)))
  have e125 : ∀ (x0 x1 : M), (d2 (d2 (d1 x0 x0) x0) (op x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 x0))) (e100 x1 x0).symm) : (d2 (d2 (d1 x0 x0) x0) (op x1 x0)) = (d2 (op (op x1 x0) x0) (op x1 x0))).trans ((e24 (op x1 x0) x0) : (d2 (op (op x1 x0) x0) (op x1 x0)) = x0))
  have e150 : ∀ (x0 x1 x2 : M), (d2 (op (op x0 x1) x1) (op x2 x1)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h (op x2 x1))) (e100 x0 x1)) : (d2 (op (op x0 x1) x1) (op x2 x1)) = (d2 (d2 (d1 x1 x1) x1) (op x2 x1))).trans ((e125 x1 x2) : (d2 (d2 (d1 x1 x1) x1) (op x2 x1)) = x1))
  have e163 : ∀ (x0 x1 x2 : M), (d2 (op x0 (d2 x0 x1)) (op x2 (d2 x0 x1))) = (d2 x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 (op h (d2 x0 x1)) (op x2 (d2 x0 x1)))) (e23 x1 x0).symm) : (d2 (op x0 (d2 x0 x1)) (op x2 (d2 x0 x1))) = (d2 (op (op x1 (d2 x0 x1)) (d2 x0 x1)) (op x2 (d2 x0 x1)))).trans ((e150 x1 (d2 x0 x1) x2) : (d2 (op (op x1 (d2 x0 x1)) (d2 x0 x1)) (op x2 (d2 x0 x1))) = (d2 x0 x1)))
  have e923 : ∀ (x0 x1 : M), (d2 x0 (op x1 (d2 x0 x0))) = (d2 x0 x0) := fun x0 x1 => (((congrArg (fun (h : M) => (d2 h (op x1 (d2 x0 x0)))) (e23 x0 x0).symm) : (d2 x0 (op x1 (d2 x0 x0))) = (d2 (op x0 (d2 x0 x0)) (op x1 (d2 x0 x0)))).trans ((e163 x0 x0 x1) : (d2 (op x0 (d2 x0 x0)) (op x1 (d2 x0 x0))) = (d2 x0 x0)))
  have e948 : ∀ (x0 x1 : M), (op (op x0 (d2 x1 x1)) (d2 x1 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 (d2 x1 x1)) h)) (e923 x1 x0).symm) : (op (op x0 (d2 x1 x1)) (d2 x1 x1)) = (op (op x0 (d2 x1 x1)) (d2 x1 (op x0 (d2 x1 x1))))).trans ((e23 (op x0 (d2 x1 x1)) x1) : (op (op x0 (d2 x1 x1)) (d2 x1 (op x0 (d2 x1 x1)))) = x1))
  have e960 : ∀ (x0 x1 : M), (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1))) = x1 := fun x0 x1 => (((e52 x0 (d2 x1 x1) x0).symm : (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1))) = (op (op x0 (d2 x1 x1)) (d2 x1 x1))).trans ((e948 x0 x1) : (op (op x0 (d2 x1 x1)) (d2 x1 x1)) = x1))
  have e996 : ∀ (x0 x2 : M), (d1 (op (d2 (d2 x0 x2) (d2 x0 x2)) x0) (d2 (d2 x0 x2) (d2 x0 x2))) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d2 x0 h)) (fun (h : M) => ⟨(d1 (op (d2 h h) x0) (d2 h h)), (e960 x0 h)⟩) (d1 (op (d2 (d2 x0 x2) (d2 x0 x2)) x0) (d2 (d2 x0 x2) (d2 x0 x2))) x2 (e960 x0 (d2 x0 x2))
  obtain ⟨d3, e997⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (d1 (op (d2 x0 x0) x1) (d2 x0 x0)) := ⟨fun x0 x1 => (d1 (op (d2 x0 x0) x1) (d2 x0 x0)), fun x0 x1 => rfl⟩
  have e999 : ∀ (x0 x1 : M), (d2 x0 (d3 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d2 x0 h)) (e997 x1 x0)) : (d2 x0 (d3 x1 x0)) = (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1)))).trans ((e960 x0 x1) : (d2 x0 (d1 (op (d2 x1 x1) x0) (d2 x1 x1))) = x1))
  have e1000 : ∀ (x0 x1 : M), (d3 (d2 x0 x1) x0) = x1 := fun x0 x1 => (((e997 (d2 x0 x1) x0) : (d3 (d2 x0 x1) x0) = (d1 (op (d2 (d2 x0 x1) (d2 x0 x1)) x0) (d2 (d2 x0 x1) (d2 x0 x1)))).trans ((e996 x0 x1) : (d1 (op (d2 (d2 x0 x1) (d2 x0 x1)) x0) (d2 (d2 x0 x1) (d2 x0 x1))) = x1))
  have e1010 : ∀ (x0 x1 : M), (op (d3 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d3 x0 x1) h)) (e999 x1 x0).symm) : (op (d3 x0 x1) x0) = (op (d3 x0 x1) (d2 x1 (d3 x0 x1)))).trans ((e23 (d3 x0 x1) x1) : (op (d3 x0 x1) (d2 x1 (d3 x0 x1))) = x1))
  have e1039 : ∀ (x0 x1 : M), (op x0 (d2 x1 x1)) = x1 := fun x0 x1 => ((((e1000 x1 (op x0 (d2 x1 x1))).symm : (op x0 (d2 x1 x1)) = (d3 (d2 x1 (op x0 (d2 x1 x1))) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e923 x1 x0)) : (d3 (d2 x1 (op x0 (d2 x1 x1))) x1) = (d3 (d2 x1 x1) x1))).trans ((e1000 x1 x1) : (d3 (d2 x1 x1) x1) = x1))
  have e1112 : ∀ (x0 x1 : M), x0 = x1 := fun x0 x1 => (((e1010 (d2 x1 x1) x0).symm : x0 = (op (d3 (d2 x1 x1) x0) (d2 x1 x1))).trans ((e1039 (d3 (d2 x1 x1) x0) x1) : (op (d3 (d2 x1 x1) x0) (d2 x1 x1)) = x1))
  intro ua ub
  exact (e1112 ua ua).symm.trans (e1112 ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op x1 (op (op x0 (op (op x0 x0) x1)) (op (op x2 x1) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
