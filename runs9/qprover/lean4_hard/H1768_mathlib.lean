import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fincollapse (M : Type) (op : M → M → M)
    (hfin : ∀ f : M → M, (∀ b, ∃ a, f a = b) → ∀ a1 a2, f a1 = f a2 → a1 = a2)
    (hinj : ∀ f : M → M, (∀ a1 a2, f a1 = f a2 → a1 = a2) → ∀ b, ∃ a, f a = b)
    (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x3) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub := by
  have e1 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x3) x1) (op x0 x0)) x1))) := e0
  have j2 : ∀ (c900 c901 : M), (op c900 c900) = (op c901 c901) → c900 = c901 := by
    intro c900 c901 hyp
    have s2_3 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 x2) x0) (op x3 x3)) x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op x0 (op (op (op (op x1 x2) x0) (op x3 x3)) x0))) = x3)
    have s2_4 : (op c900 c900) = (op c901 c901) := (hyp : (op c900 c900) = (op c901 c901))
    have s2_5 : c900 = c901 := ((((s2_3 c900 c900 c900 c900).symm : c900 = (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c900 c900)) c900)))).trans ((congrArg (fun (h : M) => (op c900 (op c900 (op (op (op (op c900 c900) c900) h) c900)))) s2_4) : (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c900 c900)) c900))) = (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c901 c901)) c900))))).trans ((s2_3 c900 c900 c900 c901) : (op c900 (op c900 (op (op (op (op c900 c900) c900) (op c901 c901)) c900))) = c901))
    exact (s2_5 : c900 = c901)
  obtain ⟨i1, e2⟩ : ∃ i1 : M → M, ∀ (x1 : M), (op (i1 x1) (i1 x1)) = x1 :=
    ⟨fun x1 => Classical.choose (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1), fun x1 => Classical.choose_spec (hinj (fun (x0 : M) => (op x0 x0)) (fun a b h => j2 a b h) x1)⟩
  have e6 : ∀ (x0 x1 x2 x3 : M), (op x0 (op x0 (op (op (op (op x1 x2) x0) (op x3 x3)) x0))) = x3 := fun x0 x1 x2 x3 => ((e1 x3 x0 x1 x2).symm : (op x0 (op x0 (op (op (op (op x1 x2) x0) (op x3 x3)) x0))) = x3)
  have e7 : ∀ (x0 : M), (op (i1 x0) (i1 x0)) = x0 := fun x0 => ((e2 x0) : (op (i1 x0) (i1 x0)) = x0)
  have e15 : ∀ (x0 x1 x2 x4 : M), (op x0 (op (op (op (op x1 x2) x0) (op (op x0 x4) (op x0 x4))) x0)) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op x0 h)) (fun (h : M) => ⟨(op x0 (op (op (op (op x1 x2) x0) (op h h)) x0)), (e6 x0 x1 x2 h)⟩) (op x0 (op (op (op (op x1 x2) x0) (op (op x0 x4) (op x0 x4))) x0)) x4 (e6 x0 x1 x2 (op x0 x4))
  obtain ⟨d1, e16⟩ : ∃ d1 : M → M → M, ∀ (x0 x1 : M), (d1 x0 x1) = (op x1 (op (op (op (op x0 x0) x1) (op x0 x0)) x1)) := ⟨fun x0 x1 => (op x1 (op (op (op (op x0 x0) x1) (op x0 x0)) x1)), fun x0 x1 => rfl⟩
  have e18 : ∀ (x0 x1 : M), (op x0 (d1 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 h)) (e16 x1 x0)) : (op x0 (d1 x1 x0)) = (op x0 (op x0 (op (op (op (op x1 x1) x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op (op x1 x1) x0) (op x1 x1)) x0))) = x1))
  have e19 : ∀ (x0 x1 : M), (d1 (op x0 x1) x0) = x1 := fun x0 x1 => (((e16 (op x0 x1) x0) : (d1 (op x0 x1) x0) = (op x0 (op (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op x0 x1) (op x0 x1))) x0))).trans ((e15 x0 (op x0 x1) (op x0 x1) x1) : (op x0 (op (op (op (op (op x0 x1) (op x0 x1)) x0) (op (op x0 x1) (op x0 x1))) x0)) = x1))
  have e27 : ∀ (x0 x1 x2 x4 : M), (op (op (op x1 x2) x0) (op (op x0 (op x0 (op x4 x0))) (op x0 (op x0 (op x4 x0))))) = x4 := by
    intro x0 x1 x2 x4
    exact hfin (fun (h : M) => (op x0 (op x0 (op h x0)))) (fun (h : M) => ⟨(op (op (op x1 x2) x0) (op h h)), (e6 x0 x1 x2 h)⟩) (op (op (op x1 x2) x0) (op (op x0 (op x0 (op x4 x0))) (op x0 (op x0 (op x4 x0))))) x4 (e6 x0 x1 x2 (op x0 (op x0 (op x4 x0))))
  obtain ⟨d3, e28⟩ : ∃ d3 : M → M → M, ∀ (x0 x1 : M), (d3 x0 x1) = (op (op (op x0 x0) x1) (op x0 x0)) := ⟨fun x0 x1 => (op (op (op x0 x0) x1) (op x0 x0)), fun x0 x1 => rfl⟩
  have e30 : ∀ (x0 x1 : M), (op x0 (op x0 (op (d3 x1 x0) x0))) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op x0 (op x0 (op h x0)))) (e28 x1 x0)) : (op x0 (op x0 (op (d3 x1 x0) x0))) = (op x0 (op x0 (op (op (op (op x1 x1) x0) (op x1 x1)) x0)))).trans ((e6 x0 x1 x1 x1) : (op x0 (op x0 (op (op (op (op x1 x1) x0) (op x1 x1)) x0))) = x1))
  have e31 : ∀ (x0 x1 : M), (d3 (op x0 (op x0 (op x1 x0))) x0) = x1 := fun x0 x1 => (((e28 (op x0 (op x0 (op x1 x0))) x0) : (d3 (op x0 (op x0 (op x1 x0))) x0) = (op (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))))).trans ((e27 x0 (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))) x1) : (op (op (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0)))) x0) (op (op x0 (op x0 (op x1 x0))) (op x0 (op x0 (op x1 x0))))) = x1))
  have e60 : ∀ (x0 x2 : M), (op (d3 (op x0 (op x0 x2)) x0) x0) = x2 := by
    intro x0 x2
    exact hfin (fun (h : M) => (op x0 (op x0 h))) (fun (h : M) => ⟨(op (d3 h x0) x0), (e30 x0 h)⟩) (op (d3 (op x0 (op x0 x2)) x0) x0) x2 (e30 x0 (op x0 (op x0 x2)))
  have e61 : ∀ (x0 x1 : M), (op (d3 (op x0 (op x0 x1)) x0) x0) = x1 := fun x0 x1 => ((e60 x0 x1) : (op (d3 (op x0 (op x0 x1)) x0) x0) = x1)
  have e74 : ∀ (x0 x1 x2 x3 : M), (op (op (op x0 x1) x2) (op x3 x3)) = (d3 x3 x2) := fun x0 x1 x2 x3 => (((e31 x2 (op (op (op x0 x1) x2) (op x3 x3))).symm : (op (op (op x0 x1) x2) (op x3 x3)) = (d3 (op x2 (op x2 (op (op (op (op x0 x1) x2) (op x3 x3)) x2))) x2)).trans ((congrArg (fun (h : M) => (d3 h x2)) (e6 x2 x0 x1 x3)) : (d3 (op x2 (op x2 (op (op (op (op x0 x1) x2) (op x3 x3)) x2))) x2) = (d3 x3 x2)))
  have e117 : ∀ (x0 x1 : M), (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 h (d3 (op x1 (op x1 x0)) x1))) (e61 x1 x0).symm) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1))).trans ((e19 (d3 (op x1 (op x1 x0)) x1) x1) : (d1 (op (d3 (op x1 (op x1 x0)) x1) x1) (d3 (op x1 (op x1 x0)) x1)) = x1))
  obtain ⟨d5, e176⟩ : ∃ d5 : M → M → M, ∀ (x0 x1 : M), (d5 x0 x1) = (d3 (op x0 (op x0 x1)) x0) := ⟨fun x0 x1 => (d3 (op x0 (op x0 x1)) x0), fun x0 x1 => rfl⟩
  have e178 : ∀ (x0 x1 : M), (d1 x0 (d5 x1 x0)) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (d1 x0 h)) (e176 x1 x0)) : (d1 x0 (d5 x1 x0)) = (d1 x0 (d3 (op x1 (op x1 x0)) x1))).trans ((e117 x0 x1) : (d1 x0 (d3 (op x1 (op x1 x0)) x1)) = x1))
  have e187 : ∀ (x0 x1 : M), (op (d5 x0 x1) x0) = x1 := fun x0 x1 => (((congrArg (fun (h : M) => (op (d5 x0 x1) h)) (e178 x1 x0).symm) : (op (d5 x0 x1) x0) = (op (d5 x0 x1) (d1 x1 (d5 x0 x1)))).trans ((e18 (d5 x0 x1) x1) : (op (d5 x0 x1) (d1 x1 (d5 x0 x1))) = x1))
  have e357 : ∀ (x0 x1 x2 : M), (op (op x0 x1) (op x2 x2)) = (d3 x2 x1) := fun x0 x1 x2 => (((congrArg (fun (h : M) => (op (op h x1) (op x2 x2))) (e7 x0).symm) : (op (op x0 x1) (op x2 x2)) = (op (op (op (i1 x0) (i1 x0)) x1) (op x2 x2))).trans ((e74 (i1 x0) (i1 x0) x1 x2) : (op (op (op (i1 x0) (i1 x0)) x1) (op x2 x2)) = (d3 x2 x1)))
  have e402 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = (op x2 (op x0 x0)) := fun x0 x1 x2 => (((e357 (d5 x1 x2) x1 x0).symm : (d3 x0 x1) = (op (op (d5 x1 x2) x1) (op x0 x0))).trans ((congrArg (fun (h : M) => (op h (op x0 x0))) (e187 x1 x2)) : (op (op (d5 x1 x2) x1) (op x0 x0)) = (op x2 (op x0 x0))))
  have e439 : ∀ (x0 x1 x2 : M), (d3 x0 x1) = x2 := fun x0 x1 x2 => (((e402 x0 x1 (d5 (op x0 x0) x2)) : (d3 x0 x1) = (op (d5 (op x0 x0) x2) (op x0 x0))).trans ((e187 (op x0 x0) x2) : (op (d5 (op x0 x0) x2) (op x0 x0)) = x2))
  intro ua ub
  exact (e439 ua ua ua).symm.trans (e439 ua ua ub)
#print axioms fincollapse

theorem fincollapse_finite (M : Type) [Finite M] (op : M → M → M) (e0 : ∀ (x0 x1 x2 x3 : M), x0 = (op x1 (op x1 (op (op (op (op x2 x3) x1) (op x0 x0)) x1)))) :
    ∀ ua ub : M, ua = ub :=
  fincollapse M op (fun f hs a1 a2 h => Finite.injective_iff_surjective.mpr hs h) (fun f hi => Finite.injective_iff_surjective.mp hi) e0
#print axioms fincollapse_finite
