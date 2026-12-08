import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op x0 (op x1 x0)))) x1)) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op x0 (op x1 x0)))) x1) := e0
  have j2 : ∀ (c910 c900 c901 : M), (op c900 (op c910 c900)) = (op c901 (op c910 c901)) → c900 = c901 := by
    intro c910 c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op x2 (op x0 x2)))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op x2 (op x0 x2)))) x0) = x2)
    have s2_4 : (op c900 (op c910 c900)) = (op c901 (op c910 c901)) := (hyp : (op c900 (op c910 c900)) = (op c901 (op c910 c901)))
    have s2_6 : c900 = c901 := ((((s2_3 c910 c900 c900).symm : c900 = (op (op c910 (op (op c910 (op c910 c900)) (op c900 (op c910 c900)))) c910)).trans ((congrArg (fun (h : M) => (op (op c910 (op (op c910 (op c910 c900)) h)) c910)) s2_4) : (op (op c910 (op (op c910 (op c910 c900)) (op c900 (op c910 c900)))) c910) = (op (op c910 (op (op c910 (op c910 c900)) (op c901 (op c910 c901)))) c910))).trans ((s2_3 c910 c900 c901) : (op (op c910 (op (op c910 (op c910 c900)) (op c901 (op c910 c901)))) c910) = c901))
    exact (s2_6 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M → M, ∀ (x1 x2 : M), (op (i1 x2 x1) (op x1 (i1 x2 x1))) = x2 :=
    ⟨fun x2 x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2), fun x1 x2 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 (op x1 x0))) (fun a b h => j2 x1 a b h) x2)⟩
  have e3 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => j2 x1 (i1 (op x0 (op x1 x0)) x1) x0 (e2 x1 (op x0 (op x1 x0)))
  have e6 : ∀ (x0 x1 x2 : M), (op (op x0 (op (op x0 (op x0 x1)) (op x2 (op x0 x2)))) x0) = x2 := fun x0 x1 x2 => ((e1 x2 x0 x1).symm : (op (op x0 (op (op x0 (op x0 x1)) (op x2 (op x0 x2)))) x0) = x2)
  have e7 : ∀ (x0 x1 : M), (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0 := fun x0 x1 => ((e2 x1 x0) : (op (i1 x0 x1) (op x1 (i1 x0 x1))) = x0)
  have e8 : ∀ (x0 x1 : M), (i1 (op x0 (op x1 x0)) x1) = x0 := fun x0 x1 => ((e3 x0 x1) : (i1 (op x0 (op x1 x0)) x1) = x0)
  obtain ⟨d1, e14⟩ : ∃ d1 : M → M → M → M, ∀ (x0 x1 x2 : M), (d1 x0 x1 x2) = (op (op x1 (op x1 x2)) (op x0 (op x1 x0))) := ⟨fun x0 x1 x2 => (op (op x1 (op x1 x2)) (op x0 (op x1 x0))), fun x0 x1 x2 => rfl⟩
  have e15 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) (op x2 (op x0 x2))) = (d1 x2 x0 x1) := fun x0 x1 x2 => ((e14 x2 x0 x1).symm : (op (op x0 (op x0 x1)) (op x2 (op x0 x2))) = (d1 x2 x0 x1))
  have e28 : ∀ (x0 x1 x2 : M), (op (op x0 (op x0 x1)) x2) = (d1 (i1 x2 x0) x0 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op x0 (op x0 x1)) h)) (e7 x2 x0).symm) : (op (op x0 (op x0 x1)) x2) = (op (op x0 (op x0 x1)) (op (i1 x2 x0) (op x0 (i1 x2 x0))))).trans ((e15 x0 x1 (i1 x2 x0)) : (op (op x0 (op x0 x1)) (op (i1 x2 x0) (op x0 (i1 x2 x0)))) = (d1 (i1 x2 x0) x0 x1)))
  have e38 : ∀ (x0 x1 x2 : M), (i1 (op x0 (d1 (i1 x0 x1) x1 x2)) (op x1 (op x1 x2))) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (i1 (op x0 h) (op x1 (op x1 x2)))) (e28 x1 x2 x0).symm) : (i1 (op x0 (d1 (i1 x0 x1) x1 x2)) (op x1 (op x1 x2))) = (i1 (op x0 (op (op x1 (op x1 x2)) x0)) (op x1 (op x1 x2)))).trans ((e8 x0 (op x1 (op x1 x2))) : (i1 (op x0 (op (op x1 (op x1 x2)) x0)) (op x1 (op x1 x2))) = x0))
  have e44 : ∀ (x1 x2 x3 : M), (op (i1 x3 (op x1 (op x1 x2))) (d1 (i1 (i1 x3 (op x1 (op x1 x2))) x1) x1 x2)) = x3 := by
    intro x1 x2 x3
    exact hfin (fun (h : M) => (i1 h (op x1 (op x1 x2)))) (fun (h : M) => ⟨(op h (d1 (i1 h x1) x1 x2)), (e38 h x1 x2)⟩) (op (i1 x3 (op x1 (op x1 x2))) (d1 (i1 (i1 x3 (op x1 (op x1 x2))) x1) x1 x2)) x3 (e38 (i1 x3 (op x1 (op x1 x2))) x1 x2)
  obtain ⟨d2, e45⟩ : ∃ d2 : M → M → M → M, ∀ (x0 x1 x2 : M), (d2 x0 x1 x2) = (op x0 (d1 (i1 x0 x1) x1 x2)) := ⟨fun x0 x1 x2 => (op x0 (d1 (i1 x0 x1) x1 x2)), fun x0 x1 x2 => rfl⟩
  have e46 : ∀ (x0 x1 x2 : M), (op x0 (d1 (i1 x0 x1) x1 x2)) = (d2 x0 x1 x2) := fun x0 x1 x2 => ((e45 x0 x1 x2).symm : (op x0 (d1 (i1 x0 x1) x1 x2)) = (d2 x0 x1 x2))
  have e48 : ∀ (x0 x1 x2 : M), (d2 (i1 x0 (op x1 (op x1 x2))) x1 x2) = x0 := fun x0 x1 x2 => (((e45 (i1 x0 (op x1 (op x1 x2))) x1 x2) : (d2 (i1 x0 (op x1 (op x1 x2))) x1 x2) = (op (i1 x0 (op x1 (op x1 x2))) (d1 (i1 (i1 x0 (op x1 (op x1 x2))) x1) x1 x2))).trans ((e44 x1 x2 x0) : (op (i1 x0 (op x1 (op x1 x2))) (d1 (i1 (i1 x0 (op x1 (op x1 x2))) x1) x1 x2)) = x0))
  obtain ⟨d3, e59⟩ : ∃ d3 : M → M → M → M, ∀ (x0 x1 x2 : M), (d3 x0 x1 x2) = (i1 x0 (op x1 (op x1 x2))) := ⟨fun x0 x1 x2 => (i1 x0 (op x1 (op x1 x2))), fun x0 x1 x2 => rfl⟩
  have e60 : ∀ (x0 x1 x2 : M), (i1 x0 (op x1 (op x1 x2))) = (d3 x0 x1 x2) := fun x0 x1 x2 => ((e59 x0 x1 x2).symm : (i1 x0 (op x1 (op x1 x2))) = (d3 x0 x1 x2))
  have e61 : ∀ (x0 x1 x2 : M), (d2 (d3 x0 x1 x2) x1 x2) = x0 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e59 x0 x1 x2)) : (d2 (d3 x0 x1 x2) x1 x2) = (d2 (i1 x0 (op x1 (op x1 x2))) x1 x2)).trans ((e48 x0 x1 x2) : (d2 (i1 x0 (op x1 (op x1 x2))) x1 x2) = x0))
  have e81 : ∀ (x0 x1 x2 : M), (op (op x0 (d1 x1 x0 x2)) x0) = x1 := fun x0 x1 x2 => ((((congrArg (fun (h : M) => (op (op x0 (d1 h x0 x2)) x0)) (e8 x1 x0).symm) : (op (op x0 (d1 x1 x0 x2)) x0) = (op (op x0 (d1 (i1 (op x1 (op x0 x1)) x0) x0 x2)) x0)).trans ((congrArg (fun (h : M) => (op (op x0 h) x0)) (e28 x0 x2 (op x1 (op x0 x1))).symm) : (op (op x0 (d1 (i1 (op x1 (op x0 x1)) x0) x0 x2)) x0) = (op (op x0 (op (op x0 (op x0 x2)) (op x1 (op x0 x1)))) x0))).trans ((e6 x0 x2 x1) : (op (op x0 (op (op x0 (op x0 x2)) (op x1 (op x0 x1)))) x0) = x1))
  have e82 : ∀ (x0 x2 x3 : M), (op x0 (d1 (op x3 x0) x0 x2)) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op h x0)) (fun (h : M) => ⟨(op x0 (d1 h x0 x2)), (e81 x0 h x2)⟩) (op x0 (d1 (op x3 x0) x0 x2)) x3 (e81 x0 (op x3 x0) x2)
  obtain ⟨d4, e83⟩ : ∃ d4 : M → M → M, ∀ (x0 x1 : M), (d4 x0 x1) = (op x1 (d1 x0 x1 x0)) := ⟨fun x0 x1 => (op x1 (d1 x0 x1 x0)), fun x0 x1 => rfl⟩
  have e85 : ∀ (x0 x1 : M), (op (d4 x0 x1) x1) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (op h x1)) (e83 x0 x1)) : (op (d4 x0 x1) x1) = (op (op x1 (d1 x0 x1 x0)) x1)).trans ((e81 x1 x0 x0) : (op (op x1 (d1 x0 x1 x0)) x1) = x0))
  have e86 : ∀ (x0 x1 : M), (d4 (op x0 x1) x1) = x0 := fun x0 x1 => (((e83 (op x0 x1) x1) : (d4 (op x0 x1) x1) = (op x1 (d1 (op x0 x1) x1 (op x0 x1)))).trans ((e82 x1 (op x0 x1) x0) : (op x1 (d1 (op x0 x1) x1 (op x0 x1))) = x0))
  have e87 : ∀ (x0 x1 x2 : M), (op x0 (d1 (op x1 x0) x0 x2)) = x1 := fun x0 x1 x2 => ((e82 x0 x2 x1) : (op x0 (d1 (op x1 x0) x0 x2)) = x1)
  have e88 : ∀ (x0 x2 x3 : M), (d1 (op (op x0 x3) x0) x0 x2) = x3 := by
    intro x0 x2 x3
    exact hfin (fun (h : M) => (op (op x0 h) x0)) (fun (h : M) => ⟨(d1 h x0 x2), (e81 x0 h x2)⟩) (d1 (op (op x0 x3) x0) x0 x2) x3 (e81 x0 (op (op x0 x3) x0) x2)
  have e89 : ∀ (x0 x1 x2 : M), (d1 (op (op x0 x1) x0) x0 x2) = x1 := fun x0 x1 x2 => ((e88 x0 x2 x1) : (d1 (op (op x0 x1) x0) x0 x2) = x1)
  have e98 : ∀ (x0 x1 : M), (i1 (op x0 x1) (d4 x1 x0)) = x0 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 (op x0 h) (d4 x1 x0))) (e85 x1 x0).symm) : (i1 (op x0 x1) (d4 x1 x0)) = (i1 (op x0 (op (d4 x1 x0) x0)) (d4 x1 x0))).trans ((e8 x0 (d4 x1 x0)) : (i1 (op x0 (op (d4 x1 x0) x0)) (d4 x1 x0)) = x0))
  have e124 : ∀ (x0 x1 x2 : M), (d4 x0 (d1 (op x0 x1) x1 x2)) = x1 := fun x0 x1 x2 => (((congrArg (fun (h : M) => (d4 h (d1 (op x0 x1) x1 x2))) (e87 x1 x0 x2).symm) : (d4 x0 (d1 (op x0 x1) x1 x2)) = (d4 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2))).trans ((e86 x1 (d1 (op x0 x1) x1 x2)) : (d4 (op x1 (d1 (op x0 x1) x1 x2)) (d1 (op x0 x1) x1 x2)) = x1))
  have e131 : ∀ (x0 x1 x2 x3 : M), (d1 x0 x1 x2) = (d1 x0 x1 x3) := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d1 h x1 x2)) (e81 x1 x0 x3).symm) : (d1 x0 x1 x2) = (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2)).trans ((e89 x1 (d1 x0 x1 x3) x2) : (d1 (op (op x1 (d1 x0 x1 x3)) x1) x1 x2) = (d1 x0 x1 x3)))
  have e146 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 x2) = (d2 x0 x1 x3) := fun x0 x1 x2 x3 => ((((e46 x0 x1 x2).symm : (d2 x0 x1 x2) = (op x0 (d1 (i1 x0 x1) x1 x2))).trans ((congrArg (fun (h : M) => (op x0 h)) (e131 (i1 x0 x1) x1 x3 x2).symm) : (op x0 (d1 (i1 x0 x1) x1 x2)) = (op x0 (d1 (i1 x0 x1) x1 x3)))).trans ((e46 x0 x1 x3) : (op x0 (d1 (i1 x0 x1) x1 x3)) = (d2 x0 x1 x3)))
  have e154 : ∀ (x0 x1 x2 x3 : M), (d2 (d3 x0 x1 x2) x1 x3) = x0 := fun x0 x1 x2 x3 => (((e146 (d3 x0 x1 x2) x1 x2 x3).symm : (d2 (d3 x0 x1 x2) x1 x3) = (d2 (d3 x0 x1 x2) x1 x2)).trans ((e61 x0 x1 x2) : (d2 (d3 x0 x1 x2) x1 x2) = x0))
  obtain ⟨d5, e193⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d1 (op x1 x0) x0 x0) := ⟨fun x0 x1 => (d1 (op x1 x0) x0 x0), fun x0 x1 => rfl⟩
  have e195 : ∀ (x0 x1 : M), (d4 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d4 x0 h)) (e193 x1 x0)) : (d4 x0 (d5 x1 x0)) = (d4 x0 (d1 (op x0 x1) x1 x1))).trans ((e124 x0 x1 x1) : (d4 x0 (d1 (op x0 x1) x1 x1)) = x1))
  have e204 : ∀ (x0 x1 : M), (op x0 (d5 x0 x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op h (d5 x0 x1))) (e195 x1 x0).symm) : (op x0 (d5 x0 x1)) = (op (d4 x1 (d5 x0 x1)) (d5 x0 x1))).trans ((e85 x1 (d5 x0 x1)) : (op (d4 x1 (d5 x0 x1)) (d5 x0 x1)) = x1))
  have e223 : ∀ (x0 x1 x2 : M), (d3 x0 x1 (d5 x1 x2)) = (i1 x0 (op x1 x2)) := fun x0 x1 x2 => (((e60 x0 x1 (d5 x1 x2)).symm : (d3 x0 x1 (d5 x1 x2)) = (i1 x0 (op x1 (op x1 (d5 x1 x2))))).trans ((congrArg (fun (h : M) => (i1 x0 (op x1 h))) (e204 x1 x2)) : (i1 x0 (op x1 (op x1 (d5 x1 x2)))) = (i1 x0 (op x1 x2))))
  have e224 : ∀ (x0 x1 : M), (i1 x0 (d4 (d5 x1 x0) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (i1 h (d4 (d5 x1 x0) x1))) (e204 x1 x0).symm) : (i1 x0 (d4 (d5 x1 x0) x1)) = (i1 (op x1 (d5 x1 x0)) (d4 (d5 x1 x0) x1))).trans ((e98 x1 (d5 x1 x0)) : (i1 (op x1 (d5 x1 x0)) (d4 (d5 x1 x0) x1)) = x1))
  have e356 : ∀ (x0 x1 x2 x3 : M), (d2 (i1 x0 (op x1 x2)) x1 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x1 x3)) (e223 x0 x1 x2).symm) : (d2 (i1 x0 (op x1 x2)) x1 x3) = (d2 (d3 x0 x1 (d5 x1 x2)) x1 x3)).trans ((e154 x0 x1 (d5 x1 x2) x3) : (d2 (d3 x0 x1 (d5 x1 x2)) x1 x3) = x0))
  have e369 : ∀ (x0 x1 x2 x3 : M), (d2 (i1 x0 x1) x2 x3) = x0 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 (i1 x0 h) x2 x3)) (e204 x2 x1).symm) : (d2 (i1 x0 x1) x2 x3) = (d2 (i1 x0 (op x2 (d5 x2 x1))) x2 x3)).trans ((e356 x0 x2 (d5 x2 x1) x3) : (d2 (i1 x0 (op x2 (d5 x2 x1))) x2 x3) = x0))
  have e382 : ∀ (x0 x1 x2 x3 : M), (d2 x0 x1 x2) = x3 := fun x0 x1 x2 x3 => (((congrArg (fun (h : M) => (d2 h x1 x2)) (e224 x3 x0).symm) : (d2 x0 x1 x2) = (d2 (i1 x3 (d4 (d5 x0 x3) x0)) x1 x2)).trans ((e369 x3 (d4 (d5 x0 x3) x0) x1 x2) : (d2 (i1 x3 (d4 (d5 x0 x3) x0)) x1 x2) = x3))
  intro ua ub
  exact (e382 ua ua ua ua).symm.trans (e382 ua ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 : M), x0 = (op (op x1 (op (op x1 (op x1 x2)) (op x0 (op x1 x0)))) x1)) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
