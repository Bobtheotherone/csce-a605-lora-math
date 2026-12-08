import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x1 x0) x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x1 x0) x2)) x0)) x1) x1) := e0
  have e2 : ∀ (x0 x1 x2 : M), (op (op (op x0 (op (op x1 (op (op x0 x1) x2)) x1)) x0) x0) = x1 := fun x0 x1 x2 => ((e1 x1 x0 x2).symm : (op (op (op x0 (op (op x1 (op (op x0 x1) x2)) x1)) x0) x0) = x1)
  have e3 : ∀ (x0 x2 x3 : M), (op (op x0 (op (op (op x3 x0) (op (op x0 (op x3 x0)) x2)) (op x3 x0))) x0) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op (op x0 (op (op h (op (op x0 h) x2)) h)) x0), (e2 x0 h x2)⟩) (op (op x0 (op (op (op x3 x0) (op (op x0 (op x3 x0)) x2)) (op x3 x0))) x0) x3 (e2 x0 (op x3 x0) x2)
  obtain ⟨d1, e4⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op (op x1 (op (op x0 (op (op x1 x0) x0)) x0)) x1) := ⟨fun x0 x1 => (op (op x1 (op (op x0 (op (op x1 x0) x0)) x0)) x1), fun x0 x1 => rfl⟩
  have e6 : ∀ (x0 x1 : M), (op (d1 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e4 x0 x1)) : (op (d1 x0 x1) x1) = (op (op (op x1 (op (op x0 (op (op x1 x0) x0)) x0)) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 (op (op x0 (op (op x1 x0) x0)) x0)) x1) x1) = x0))
  have e7 : ∀ (x0 x1 : M), (d1 (op x0 x1) x1) = x0 := fun x0 x1 => (((e4 (op x0 x1) x1) : (d1 (op x0 x1) x1) = (op (op x1 (op (op (op x0 x1) (op (op x1 (op x0 x1)) (op x0 x1))) (op x0 x1))) x1)).trans ((e3 x1 (op x0 x1) x0) : (op (op x1 (op (op (op x0 x1) (op (op x1 (op x0 x1)) (op x0 x1))) (op x0 x1))) x1) = x0))
  obtain ⟨d2, e10⟩ : ∃ d2 : M → M → M, ∀ (x0 x1 : M), (d2 x0 x1) = (op x1 (op (op x0 (op (op x1 x0) x0)) x0)) := ⟨fun x0 x1 => (op x1 (op (op x0 (op (op x1 x0) x0)) x0)), fun x0 x1 => rfl⟩
  have e12 : ∀ (x0 x1 : M), (op (op (d2 x0 x1) x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op h x1) x1)) (e10 x0 x1)) : (op (op (d2 x0 x1) x1) x1) = (op (op (op x1 (op (op x0 (op (op x1 x0) x0)) x0)) x1) x1)).trans ((e2 x1 x0 x0) : (op (op (op x1 (op (op x0 (op (op x1 x0) x0)) x0)) x1) x1) = x0))
  have e15 : ∀ (x0 x2 x3 : M), (op (op (op (op (op x0 x3) x0) x0) (op (op x0 (op (op (op x0 x3) x0) x0)) x2)) (op (op (op x0 x3) x0) x0)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op (op x0 h) x0) x0)) (fun (h : M) => ⟨(op (op h (op (op x0 h) x2)) h), (e2 x0 h x2)⟩) (op (op (op (op (op x0 x3) x0) x0) (op (op x0 (op (op (op x0 x3) x0) x0)) x2)) (op (op (op x0 x3) x0) x0)) x3 (e2 x0 (op (op (op x0 x3) x0) x0) x2)
  obtain ⟨d3, e16⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op x0 (op (op x1 x0) x0)) x0) := ⟨fun x0 x1 => (op (op x0 (op (op x1 x0) x0)) x0), fun x0 x1 => rfl⟩
  have e17 : ∀ (x0 x1 : M), (op (op x0 (op (op x1 x0) x0)) x0) = (d3 x0 x1) := fun x0 x1 => ((e16 x0 x1).symm : (op (op x0 (op (op x1 x0) x0)) x0) = (d3 x0 x1))
  have e18 : ∀ (x0 x1 : M), (op (op (op x0 (d3 x1 x0)) x0) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (op (op x0 h) x0) x0)) (e16 x1 x0)) : (op (op (op x0 (d3 x1 x0)) x0) x0) = (op (op (op x0 (op (op x1 (op (op x0 x1) x1)) x1)) x0) x0)).trans ((e2 x0 x1 x1) : (op (op (op x0 (op (op x1 (op (op x0 x1) x1)) x1)) x0) x0) = x1))
  have e19 : ∀ (x0 x1 : M), (d3 (op (op (op x0 x1) x0) x0) x0) = x1 := fun x0 x1 => (((e16 (op (op (op x0 x1) x0) x0) x0) : (d3 (op (op (op x0 x1) x0) x0) x0) = (op (op (op (op (op x0 x1) x0) x0) (op (op x0 (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0))) (op (op (op x0 x1) x0) x0))).trans ((e15 x0 (op (op (op x0 x1) x0) x0) x1) : (op (op (op (op (op x0 x1) x0) x0) (op (op x0 (op (op (op x0 x1) x0) x0)) (op (op (op x0 x1) x0) x0))) (op (op (op x0 x1) x0) x0)) = x1))
  have e38 : ∀ (x0 x2 : M), (op x0 (d3 (op (op x2 x0) x0) x0)) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op (op h x0) x0)) (fun (h : M) => ⟨(op x0 (d3 h x0)), (e18 x0 h)⟩) (op x0 (d3 (op (op x2 x0) x0) x0)) x2 (e18 x0 (op (op x2 x0) x0))
  have e39 : ∀ (x0 x1 : M), (op x0 (d3 (op (op x1 x0) x0) x0)) = x1 := fun x0 x1 => ((e38 x0 x1) : (op x0 (d3 (op (op x1 x0) x0) x0)) = x1)
  have e46 : ∀ (x0 x2 : M), (op (op (op x0 (d3 x2 x0)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (d3 h x0)) (fun (h : M) => ⟨(op (op (op x0 h) x0) x0), (e19 x0 h)⟩) (op (op (op x0 (d3 x2 x0)) x0) x0) x2 (e19 x0 (d3 x2 x0))
  obtain ⟨d4, e47⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op (op (op x1 x0) x1) x1) := ⟨fun x0 x1 => (op (op (op x1 x0) x1) x1), fun x0 x1 => rfl⟩
  have e48 : ∀ (x0 x1 : M), (op (op (op x0 x1) x0) x0) = (d4 x1 x0) := fun x0 x1 => ((e47 x1 x0).symm : (op (op (op x0 x1) x0) x0) = (d4 x1 x0))
  have e49 : ∀ (x0 x1 : M), (d3 (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h x1)) (e47 x0 x1)) : (d3 (d4 x0 x1) x1) = (d3 (op (op (op x1 x0) x1) x1) x1)).trans ((e19 x1 x0) : (d3 (op (op (op x1 x0) x1) x1) x1) = x0))
  have e50 : ∀ (x0 x1 : M), (d4 (d3 x0 x1) x1) = x0 := fun x0 x1 => (((e47 (d3 x0 x1) x1) : (d4 (d3 x0 x1) x1) = (op (op (op x1 (d3 x0 x1)) x1) x1)).trans ((e46 x1 x0) : (op (op (op x1 (d3 x0 x1)) x1) x1) = x0))
  have e51 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x1 x0) x2)) x0) = (d3 x0 x1) := fun x0 x1 x2 => (((e19 x1 (op (op x0 (op (op x1 x0) x2)) x0)).symm : (op (op x0 (op (op x1 x0) x2)) x0) = (d3 (op (op (op x1 (op (op x0 (op (op x1 x0) x2)) x0)) x1) x1) x1)).trans ((congrArg (fun (h : M) => (d3 h x1)) (e2 x1 x0 x2)) : (d3 (op (op (op x1 (op (op x0 (op (op x1 x0) x2)) x0)) x1) x1) x1) = (d3 x0 x1)))
  have e62 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d1 (d4 x1 x0) x0) := fun x0 x1 => (((e7 (op (op x0 x1) x0) x0).symm : (op (op x0 x1) x0) = (d1 (op (op (op x0 x1) x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e48 x0 x1)) : (d1 (op (op (op x0 x1) x0) x0) x0) = (d1 (d4 x1 x0) x0)))
  have e71 : ∀ (x0 x1 : M), (op (op x0 x1) x0) = (d3 x0 (d2 x1 x0)) := fun x0 x1 => (((congrArg (fun (h : M) => (op (op x0 h) x0)) (e12 x1 x0).symm) : (op (op x0 x1) x0) = (op (op x0 (op (op (d2 x1 x0) x0) x0)) x0)).trans ((e17 x0 (d2 x1 x0)) : (op (op x0 (op (op (d2 x1 x0) x0) x0)) x0) = (d3 x0 (d2 x1 x0))))
  have e88 : ∀ (x0 x1 : M), (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op (op x0 x1) x1) x1))) (e39 x1 x0).symm) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1))).trans ((e7 x1 (d3 (op (op x0 x1) x1) x1)) : (d1 (op x1 (d3 (op (op x0 x1) x1) x1)) (d3 (op (op x0 x1) x1) x1)) = x1))
  have e111 : ∀ (x0 x1 : M), (d1 (d4 x0 x1) x1) = (d3 x1 (d2 x0 x1)) := fun x0 x1 => (((e62 x1 x0).symm : (d1 (d4 x0 x1) x1) = (op (op x1 x0) x1)).trans ((e71 x1 x0) : (op (op x1 x0) x1) = (d3 x1 (d2 x0 x1))))
  have e113 : ∀ (x0 x1 : M), (d3 x0 (d2 (d3 x1 x0) x0)) = (d1 x1 x0) := fun x0 x1 => (((e111 (d3 x1 x0) x0).symm : (d3 x0 (d2 (d3 x1 x0) x0)) = (d1 (d4 (d3 x1 x0) x0) x0)).trans ((congrArg (fun (h : M) => (d1 h x0)) (e50 x1 x0)) : (d1 (d4 (d3 x1 x0) x0) x0) = (d1 x1 x0)))
  obtain ⟨d5, e116⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op (op x1 x0) x0) x0) := ⟨fun x0 x1 => (d3 (op (op x1 x0) x0) x0), fun x0 x1 => rfl⟩
  have e117 : ∀ (x0 x1 : M), (d3 (op (op x0 x1) x1) x1) = (d5 x1 x0) := fun x0 x1 => ((e116 x1 x0).symm : (d3 (op (op x0 x1) x1) x1) = (d5 x1 x0))
  have e118 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e116 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op (op x0 x1) x1) x1))).trans ((e88 x0 x1) : (d1 x0 (d3 (op (op x0 x1) x1) x1)) = x1))
  have e124 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e118 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d1 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e6 x1 (d5 x0 x1)) : (op (d1 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e131 : ∀ (x0 x1 : M), (d3 (op x0 x1) x1) = (d5 x1 (d1 x0 x1)) := fun x0 x1 => (((congrArg (fun (h : M) => (d3 (op h x1) x1)) (e6 x0 x1).symm) : (d3 (op x0 x1) x1) = (d3 (op (op (d1 x0 x1) x1) x1) x1)).trans ((e117 (d1 x0 x1) x1) : (d3 (op (op (d1 x0 x1) x1) x1) x1) = (d5 x1 (d1 x0 x1))))
  have e159 : ∀ (x0 x1 : M), (d4 (d1 x0 x1) (d2 (d3 x0 x1) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 h (d2 (d3 x0 x1) x1))) (e113 x1 x0).symm) : (d4 (d1 x0 x1) (d2 (d3 x0 x1) x1)) = (d4 (d3 x1 (d2 (d3 x0 x1) x1)) (d2 (d3 x0 x1) x1))).trans ((e50 x1 (d2 (d3 x0 x1) x1)) : (d4 (d3 x1 (d2 (d3 x0 x1) x1)) (d2 (d3 x0 x1) x1)) = x1))
  have e221 : ∀ (x0 x1 : M), (d4 x0 (d2 (d5 x1 (d1 x0 x1)) x1)) = x1 := fun x0 x1 => ((((congrArg (fun (h : M) => (d4 x0 (d2 h x1))) (e131 x0 x1).symm) : (d4 x0 (d2 (d5 x1 (d1 x0 x1)) x1)) = (d4 x0 (d2 (d3 (op x0 x1) x1) x1))).trans ((congrArg (fun (h : M) => (d4 h (d2 (d3 (op x0 x1) x1) x1))) (e7 x0 x1).symm) : (d4 x0 (d2 (d3 (op x0 x1) x1) x1)) = (d4 (d1 (op x0 x1) x1) (d2 (d3 (op x0 x1) x1) x1)))).trans ((e159 (op x0 x1) x1) : (d4 (d1 (op x0 x1) x1) (d2 (d3 (op x0 x1) x1) x1)) = x1))
  obtain ⟨d6, e270⟩ : ∃ d6 : M → M → M, ∀ (x0 x1 : M), (d6 x0 x1) = (d2 (d5 x0 (d1 x1 x0)) x0) := ⟨fun x0 x1 => (d2 (d5 x0 (d1 x1 x0)) x0), fun x0 x1 => rfl⟩
  have e272 : ∀ (x0 x1 : M), (d4 x0 (d6 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e270 x1 x0)) : (d4 x0 (d6 x1 x0)) = (d4 x0 (d2 (d5 x1 (d1 x0 x1)) x1))).trans ((e221 x0 x1) : (d4 x0 (d2 (d5 x1 (d1 x0 x1)) x1)) = x1))
  have e279 : ∀ (x0 x1 : M), (d3 x0 (d6 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d3 h (d6 x0 x1))) (e272 x1 x0).symm) : (d3 x0 (d6 x0 x1)) = (d3 (d4 x1 (d6 x0 x1)) (d6 x0 x1))).trans ((e49 x1 (d6 x0 x1)) : (d3 (d4 x1 (d6 x0 x1)) (d6 x0 x1)) = x1))
  have e365 : ∀ (x0 x1 x2 : M), (d3 x0 (d2 (op (op x1 x0) x2) x0)) = (d3 x0 x1) := fun x0 x1 x2 => ((((e111 (op (op x1 x0) x2) x0).symm : (d3 x0 (d2 (op (op x1 x0) x2) x0)) = (d1 (d4 (op (op x1 x0) x2) x0) x0)).trans ((e62 x0 (op (op x1 x0) x2)).symm : (d1 (d4 (op (op x1 x0) x2) x0) x0) = (op (op x0 (op (op x1 x0) x2)) x0))).trans ((e51 x0 x1 x2) : (op (op x0 (op (op x1 x0) x2)) x0) = (d3 x0 x1)))
  have e375 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (d3 x0 (d2 x2 x0)) := fun x0 x1 x2 => (((e365 x0 x1 (d5 (op x1 x0) x2)).symm : (d3 x0 x1) = (d3 x0 (d2 (op (op x1 x0) (d5 (op x1 x0) x2)) x0))).trans ((congrArg (fun (h : M) => (d3 x0 (d2 h x0))) (e124 (op x1 x0) x2)) : (d3 x0 (d2 (op (op x1 x0) (d5 (op x1 x0) x2)) x0)) = (d3 x0 (d2 x2 x0))))
  have e408 : ∀ (x0 x1 x2 : M), (d3 x0 (d2 x1 x0)) = x2 := fun x0 x1 x2 => (((e375 x0 (d6 x0 x2) x1).symm : (d3 x0 (d2 x1 x0)) = (d3 x0 (d6 x0 x2))).trans ((e279 x0 x2) : (d3 x0 (d6 x0 x2)) = x2))
  intro ua ub
  exact (e408 ua ua ua).symm.trans (e408 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op (op x1 (op (op x0 (op (op x1 x0) x2)) x0)) x1) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
